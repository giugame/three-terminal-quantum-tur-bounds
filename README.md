# Sharp entropy bounds for site currents in a three-qubit thermal machine

**Max Ma** · University of Toronto Mississauga

[Paper](paper/main.pdf) · [Proof](proof_summary.md) · [Certificates](certificate_notes.md) · [Verification boundary](VERIFICATION_BOUNDARY.md) · [Exact data](verification_report.json)

Can a third terminal lower the two-terminal infimum of relative work variance at fixed entropy production? For the equal mixture of a cyclic shift and its inverse, the answer is **no**. Every site current $J$ with nonzero mean obeys

$$
\frac{\operatorname{Var}(J)}{\mathbb E[J]^2}>
\mathcal B(S)=2\coth^2 g(S)-1,\qquad
g(S)\tanh g(S)=S>0,\quad g(S)>0.
$$

This is the exact work infimum at fixed mean entropy production $S$. The key estimate compares entropy with the squared norm of the thermal bias projected onto the plane of site differences. It also gives a lower bound on the excess over $\mathcal B(S)$.

The hypotheses matter. Every unequal mixture permits violations at each prescribed $S>0$. Independent edge currents can violate the curve even for a fair mixture. For a fair cycle of length $N$, the sharp work infimum **over all finite positive entropies** is $1/\lfloor N/2\rfloor$. A four-site example already has relative variance $125990391/149401729<1$.

The original question appears in [Sammartino et al., Appendix B.6, after (B26)](https://arxiv.org/pdf/2612.04346v1#page=14).

## Reproduce the exact results

Use Python 3.10 or newer with its standard library. No downloads or installed packages are needed for either command. From a clean checkout run

```sh
python -I -S check_release.py
python -I -S verify.py
```

- `check_release.py` verifies [SHA256SUMS](SHA256SUMS), checks the recorded Lean run against its 19 inputs, and reruns the verifier twice in empty directories. Both reports must match the published bytes.
- `verify.py` also runs on its own. It regenerates [verification_report.json](verification_report.json) with integer and rational arithmetic. Keep Python assertions enabled.

Checksums cover the exact file bytes. For an initial clone that preserves line endings on Windows use `git clone -c core.autocrlf=false https://github.com/giugame/three-terminal-quantum-tur-bounds.git`, then `cd three-terminal-quantum-tur-bounds`. Run the checks before editing or rebuilding the paper.

## Check the Lean proofs

Install Lean via elan and make Git available. The project pins Lean 4.37.1 and nine dependency revisions in [lake-manifest.json](lean/lake-manifest.json). The first build needs network access to obtain missing dependencies. Run from the repository root

```sh
cd lean
lake --no-ansi build
lake env lean Audit.lean
```

Start with [`Tur.path_floor`](lean/Tur/Paths.lean), [`Tur.path_separation`](lean/Tur/Separation.lean) and [`Tur.fair_permutation_floor`](lean/Tur/Cycles.lean). The [signature checks](lean/Audit.lean) bind 105 theorem statements and inspect the axiom dependencies of 258 declarations. A successful run includes `SIGNATURES_OK authored=105` and `AUDIT_OK declarations=258 public_theorems=138`. The [recorded output](lake_build_and_audit.log) is provided for comparison.

## Read the figure data

The field `R` records relative work variance. Entropy is the dot product of `S_coefficients` with the natural logarithms of `q`. When available, `S_log2_factor` gives $S/\log 2$.

| Data in the [report](verification_report.json) | Meaning |
|---|---|
| `figure.fair` and `figure.surplus` | Eight equal-mixture work samples and the common additive lower bound $1/12$ |
| `contrasts.biases` | Effect of changing the probability of the forward stroke |
| `contrasts.n4` | Four-site work values, histogram, entropy coefficients and moments |
| `figure.lengths` and `figure.staircase` | Fair-cycle infima for $N=2,\ldots,8$ |

## Build the paper

From a **copy** of the repository root, run the following with pdfLaTeX and BibTeX. TeX output and timestamps can differ between installations.

```sh
cd paper
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

## License

[MIT](LICENSE) · Copyright 2026 Max Ma
