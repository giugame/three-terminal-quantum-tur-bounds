"""Check release integrity and replay the exact Python certificates offline.

This checks a recorded Lean run. To elaborate the proofs use Lake as in README.md.
Only maintainers preparing a new release should pass --write-manifest.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PAPER = ("main.pdf", "main.tex", "body.tex", "macros.tex", "refs.bib",
         "main.bbl", "fig_tur_phase_boundary.pdf")
MODS = ("Bridge", "Channel", "Contrast", "Coordinates", "Endpoint", "Floor", "Kernel",
        "Padding", "Projection", "Thermal", "Cycles", "Scaled", "Separation", "Paths")
LEAN = ("Audit.lean", "Tur.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json") + tuple(
    "Tur/"+name+".lean" for name in MODS)
FILES = tuple(sorted((
    ".gitignore", "LICENSE", "README.md", "VERIFICATION_BOUNDARY.md",
    "proof_summary.md", "certificate_notes.md", "verify.py", "check_release.py",
    "verification_report.json", "lake_build_and_audit.log",
) + tuple("paper/"+p for p in PAPER) + tuple("lean/"+p for p in LEAN)))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def sums(base, names):
    return "".join(digest((base/n).read_bytes())+"  "+n+"\n" for n in sorted(names)).encode("utf8")


def axset(raw):
    names = set(raw.split(", ")) if raw else set()
    check(names <= ALLOWED, ("unapproved dependency", names))
    return names


def lean_audit():
    base = ROOT/"lean"
    log = (ROOT/"lake_build_and_audit.log").read_text("utf8")
    data = log.split("$ lean --version\n")
    check(len(data) == 2, "version command")
    actual = data[0].splitlines()
    expected = ["INPUT "+x for x in sums(base, LEAN).decode().splitlines()]
    check(sorted(actual) == sorted(expected), "transcript header differs from Lean inputs")
    check("Lean (version 4.37.1," in log and "Build completed successfully" in log, "build")
    check("commit 6be762c4573d467cf3159beda61a8e74cc269a36" in log, "Lean commit")
    check((base/"lean-toolchain").read_text("utf8").strip() == "leanprover/lean4:v4.37.1",
          "toolchain version")
    packages = json.loads((base/"lake-manifest.json").read_bytes())["packages"]
    pins = {p["name"]: p["rev"] for p in packages}
    check(len(pins) == len(packages) == 9 and
          all(re.fullmatch(r"[a-f0-9]{40}", rev) for rev in pins.values()), "dependency pins")
    check(pins["mathlib"] == "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf", "mathlib revision")
    check(re.findall(r"^\$ (.*)$", log, re.M) ==
          ["lean --version", "lake --no-ansi build", "lake env lean Audit.lean"], "commands")
    check(re.findall(r"^EXIT (.*)$", log, re.M) == ["0"]*3, "Lean exits")
    check(not re.search(r"(?i)\b(?:error|warning|sorryAx|native_decide|admit|sorry)\b", log),
          "diagnostic or forbidden dependency")
    check({p.name for p in base.glob("*.lean")} == {"Audit.lean","Tur.lean"}, "unlisted root modules")
    tree = {p.relative_to(base).as_posix() for p in (base/"Tur").rglob("*.lean")}
    check(tree == {n for n in LEAN if n.startswith("Tur/")}, "unlisted modules")
    decl = {}
    counts = Counter()
    modules = {}
    prints = {}
    transcript = log.split("$ lake env lean Audit.lean\n")[1]
    for line in transcript.splitlines():
        if not line or line == "EXIT 0" or line == "SIGNATURES_OK authored=105":
            continue
        if line.startswith("MODULE "):
            _,mod,size = line.split()
            check(mod not in modules, "duplicate module")
            modules[mod] = int(size)
        elif line.startswith("CHECKED "):
            mod,n,ax = re.fullmatch(r"CHECKED (\S+) (\S+) \[(.*)\]",line).groups()
            check(n not in decl and mod in modules, "invalid audited declaration")
            decl[n] = axset(ax)
            counts[mod] += 1
        elif line.startswith("'"):
            if line.endswith("' does not depend on any axioms"):
                line = line.removesuffix(" does not depend on any axioms") + " depends on axioms: []"
            n,ax = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",line).groups()
            check(n not in prints, "duplicate print")
            prints[n] = axset(ax)
        else:
            check(line == "AUDIT_OK declarations=258 public_theorems=138", ("audit line",line))
    check(set(modules) == {"Tur"} | {"Tur."+n for n in MODS}, "module inventory")
    check(all(counts[k] == v for k,v in modules.items()), "module counts")
    check(len(decl) == 258 and len(prints) == 138 and transcript.count("AUDIT_OK") == 1,
          "audit totals")
    check(all(decl[k] == v for k,v in prints.items()), "collectAxioms and print disagree")
    script = (base/"Audit.lean").read_text("utf8")
    targets = re.findall(r"^#print axioms (\S+)$",script,re.M)
    check(len(targets) == len(prints) and set(targets) == set(prints), "print list")
    check("Lean.collectAxioms" in script and ".axiomInfo" in script, "environment inspection")
    sources = "\n".join((base/n).read_text("utf8") for n in LEAN if n.endswith(".lean"))
    # The audit reports "Project axiom" as an error message. Ignore quoted strings.
    code = re.sub(r'"(?:[^"\\]|\\.)*"', '""', sources)
    check(not re.search(r"\b(?:sorry|admit|native_decide|axiom|unsafe)\b", code), "forbidden source")
    authored = {"Tur."+n for n in re.findall(r"^theorem (\w+)", sources, re.M)}
    check(len(authored) == 105 and authored == {n for n in prints if not n.endswith(".eq_1")},
          "explicit theorem inventory")
    pins = re.findall(r":= @(Tur\.\w+)$",script,re.M)
    check(len(pins) == 105 and set(pins) == authored, "typed signature pins")
    check(transcript.startswith("SIGNATURES_OK authored=105\n") and
          transcript.count("SIGNATURES_OK") == 1, "signature check summary")
    for name in ("path_floor", "path_expected_log", "path_separation", "fair_permutation_floor",
                 "scaled_thermal_equality", "scaled_thermal_floor", "scaled_sorted_kernel",
                 "floor_parameter", "sharp_thermal_floor", "weighted_cs"):
        check("Tur."+name in pins, ("missing required statement", name))
    check(transcript.endswith("\nEXIT 0\n"), "incomplete log")
    print("PASS. Lean transcript matches 19 inputs, 258 declarations, 105+33 public theorems.")


def run(folder, script):
    cmd = [sys.executable, "-I", "-S", script]
    p = subprocess.run(cmd, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode or re.search(rb"(?i)\b(?:[A-Za-z]*Warning|error):",p.stdout):
        raise RuntimeError(p.stdout.decode("utf8",errors="replace"))
    return p.stdout


def replay():
    expected = (ROOT/"verification_report.json").read_bytes()
    outputs = []
    for _ in range(2):
        with TemporaryDirectory(prefix="tur-replay-", dir=ROOT) as folder:
            path = Path(folder)
            (path/"verify.py").write_bytes((ROOT/"verify.py").read_bytes())
            outputs.append(run(path,"verify.py"))
            check(expected == (path/"verification_report.json").read_bytes(), "report drift")
    check(outputs[0] == outputs[1], "verifier output drift")
    print("PASS. Two isolated exact replays match the shipped report",digest(expected))


def inventory(writing):
    """Require exactly the published tree, except for local checkout data."""
    expected = set(FILES)
    manifest = ROOT/"SHA256SUMS"
    if not writing or manifest.exists():
        expected.add("SHA256SUMS")
    for dirname in ("", "lean", "lean/Tur", "paper"):
        folder = ROOT/dirname
        check(folder.is_dir() and folder.resolve() == folder, f"invalid folder {dirname}")
        names = {p.relative_to(ROOT).as_posix() for p in folder.iterdir()}
        if not dirname:
            names.discard(".git")
        if not writing and dirname == "lean":
            names.discard("lean/.lake")
        desired = {n for n in expected | {"lean", "lean/Tur", "paper"}
                   if n.rpartition("/")[0] == dirname}
        check(names == desired, ("unexpected or missing entries", sorted(names ^ desired)))
    for name in expected:
        p = ROOT/name
        check(p.is_file() and p.resolve() == p, f"invalid file {name}")


def main():
    check(sys.argv[1:] in ([], ["--write-manifest"]),
          "usage: check_release.py [--write-manifest]")
    writing = len(sys.argv) == 2
    inventory(writing)
    manifest = ROOT/"SHA256SUMS"
    expected = sums(ROOT, FILES)
    if not writing:
        check(manifest.read_bytes() == expected,
              "SHA256SUMS mismatch. Check for edits or LF to CRLF conversion.")
    lean_audit()
    replay()
    check(sums(ROOT, FILES) == expected, "payload changed during verification")
    if writing:
        manifest.write_bytes(expected)
    check(manifest.read_bytes() == expected, "manifest mismatch")
    print(f"PASS. {len(FILES)} files plus SHA256SUMS.")
    print("Manifest SHA-256", digest(expected))


if __name__ == "__main__":
    main()
