module
public import Tur.Thermal

/-! The 16 labeled trajectories of the fair single-trial protocol.
The inputs a, b, c are Boolean occupations. The label d = true denotes
the forward permutation and d = false denotes its inverse. -/

public section
noncomputable section
open Real
namespace Tur

@[expose] def bitValue (a : Bool) : ℝ := if a then 1 else 0

@[expose] def gibbsBit (x : ℝ) (a : Bool) : ℝ :=
  if a then occ (exp x) else 1 - occ (exp x)

/-- Each of the two labels has half the mass of the input string. -/
@[expose] def pathMass (x y z : ℝ) (a b c : Bool) : ℝ :=
  gibbsBit x a * gibbsBit y b * gibbsBit z c / 2

@[expose] def pathShift (d a b c : Bool) : Bool × Bool × Bool :=
  if d then (c,a,b) else (b,c,a)

@[expose] def pathCurrent (i j k : ℝ) (d a b c : Bool) : ℝ :=
  let m := pathShift d a b c
  i*(bitValue m.1 - bitValue a) + j*(bitValue m.2.1 - bitValue b) +
    k*(bitValue m.2.2 - bitValue c)

@[expose] def pathPair (x y z : ℝ) (F : Bool → Bool → Bool → Bool → ℝ)
    (a b c : Bool) : ℝ :=
  pathMass x y z a b c * (F true a b c + F false a b c)

/-- Literal enumeration of each input string and both directions. -/
@[expose] def pathExpectation (x y z : ℝ) (F : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  let P := pathPair x y z F
  P false false false + P false false true + P false true false + P false true true +
    P true false false + P true false true + P true true false + P true true true

@[expose] def pathMean (x y z i j k : ℝ) : ℝ :=
  pathExpectation x y z (pathCurrent i j k)

@[expose] def pathSecond (x y z i j k : ℝ) : ℝ :=
  pathExpectation x y z (fun d a b c => (pathCurrent i j k d a b c)^2)

@[expose] def pathEntropy (x y z : ℝ) : ℝ :=
  pathExpectation x y z (pathCurrent x y z)

theorem gibbs_bit_pos (x : ℝ) (a : Bool) : 0 < gibbsBit x a := by
  have hp := exp_pos x
  cases a
  · change 0 < 1 - 1 / (1 + exp x)
    exact sub_pos.mpr ((div_lt_one (by positivity : 0 < 1 + exp x)).mpr (by linarith))
  · change 0 < 1 / (1 + exp x)
    positivity

theorem path_mass_pos (x y z : ℝ) (a b c : Bool) : 0 < pathMass x y z a b c :=
  div_pos (mul_pos (mul_pos (gibbs_bit_pos x a) (gibbs_bit_pos y b))
    (gibbs_bit_pos z c)) (by norm_num)

theorem path_normalized (x y z : ℝ) :
    pathExpectation x y z (fun _ _ _ _ => 1) = 1 := by
  simp only [pathExpectation, pathPair, pathMass, gibbsBit, Bool.false_eq_true,
    ite_false, ite_true]
  ring

theorem path_inverse (d a b c : Bool) :
    let m := pathShift d a b c
    pathShift (!d) m.1 m.2.1 m.2.2 = (a,b,c) := by
  cases d <;> rfl

theorem path_excitation (d a b c : Bool) : pathCurrent 1 1 1 d a b c = 0 := by
  cases d <;> simp only [pathCurrent, pathShift, Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- With energy gaps i,j,k the current is input work. The three added
terms are the negative local changes of energy during this stroke. -/
theorem path_first_law (i j k : ℝ) (d a b c : Bool) :
    let m := pathShift d a b c
    pathCurrent i j k d a b c + (i*(bitValue a - bitValue m.1) +
      j*(bitValue b - bitValue m.2.1) + k*(bitValue c - bitValue m.2.2)) = 0 := by
  simp only [pathCurrent]
  ring

theorem gibbs_bit_log (x : ℝ) (a : Bool) :
    log (gibbsBit x a) = (1 - bitValue a)*x - log (1 + exp x) := by
  have hp : 0 < 1 + exp x := by positivity
  cases a
  · change log (1 - 1/(1 + exp x)) = (1 - 0)*x - log (1 + exp x)
    have h : 1 - 1/(1 + exp x) = exp x / (1 + exp x) := by
      field_simp
      ring
    rw [h, log_div (exp_pos x).ne' hp.ne', log_exp]
    ring
  · change log (1/(1 + exp x)) = (1 - 1)*x - log (1 + exp x)
    rw [log_div one_ne_zero hp.ne', log_one]
    ring

theorem path_mass_log (x y z : ℝ) (a b c : Bool) :
    log (pathMass x y z a b c) =
      (1-bitValue a)*x + (1-bitValue b)*y + (1-bitValue c)*z -
      (log (1+exp x) + log (1+exp y) + log (1+exp z) + log 2) := by
  have ha := (gibbs_bit_pos x a).ne'
  have hb := (gibbs_bit_pos y b).ne'
  have hc := (gibbs_bit_pos z c).ne'
  unfold pathMass
  rw [log_div (mul_ne_zero (mul_ne_zero ha hb) hc) (by norm_num),
      log_mul (mul_ne_zero ha hb) hc, log_mul ha hb,
      gibbs_bit_log, gibbs_bit_log, gibbs_bit_log]
  ring

/-- The fair label factors cancel upon reversing the labeled path. -/
theorem path_log_ratio (x y z : ℝ) (d a b c : Bool) :
    let m := pathShift d a b c
    log (pathMass x y z a b c / pathMass x y z m.1 m.2.1 m.2.2) =
      pathCurrent x y z d a b c := by
  intro m
  rw [log_div (path_mass_pos x y z a b c).ne'
      (path_mass_pos x y z m.1 m.2.1 m.2.2).ne', path_mass_log, path_mass_log]
  unfold pathCurrent
  dsimp only [m]
  ring

set_option maxHeartbeats 1000000 in
theorem path_mean_eq (x y z i j k : ℝ) :
    pathMean x y z i j k = thermalMean (exp x) (exp y) (exp z) i j k := by
  simp only [pathMean, pathExpectation, pathPair, pathMass, pathCurrent, pathShift,
    gibbsBit, bitValue, Bool.false_eq_true, ite_false, ite_true, thermalMean]
  ring

set_option maxHeartbeats 2000000 in
theorem path_second_eq (x y z i j k : ℝ) :
    pathSecond x y z i j k = thermalSecond (exp x) (exp y) (exp z) i j k := by
  simp only [pathSecond, pathExpectation, pathPair, pathMass, pathCurrent, pathShift,
    gibbsBit, bitValue, Bool.false_eq_true, ite_false, ite_true, thermalSecond]
  unfold jumpWeight
  ring

theorem path_entropy_eq (x y z : ℝ) :
    pathEntropy x y z = thermalEntropy (exp x) (exp y) (exp z) := by
  change pathMean x y z x y z = _
  rw [path_mean_eq]
  simp only [thermalEntropy, thermalMean, log_exp]

/-- The mean hypothesis and all conclusions refer directly to the path sums.
Uniqueness concerns the scalar root by itself. The strict bound holds for every root. -/
theorem path_floor (x y z i j k : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hm : pathMean x y z i j k ≠ 0) :
    0 < pathEntropy x y z ∧
    (∃! g : ℝ, 0 < g ∧ pathEntropy x y z = g*tanh g) ∧
    (∀ g : ℝ, 0 < g → pathEntropy x y z = g*tanh g →
      2/(tanh g)^2-1 < (pathSecond x y z i j k-(pathMean x y z i j k)^2) /
        (pathMean x y z i j k)^2) := by
  have hq := Real.one_lt_exp_iff.mpr hx
  have hr := Real.one_lt_exp_iff.mpr hy
  have hs := Real.one_lt_exp_iff.mpr hz
  rw [path_mean_eq] at hm
  rw [path_entropy_eq, path_second_eq, path_mean_eq]
  have hp := thermal_entropy_pos _ _ _ _ _ _ hq hr hs hm
  exact ⟨hp, floor_parameter _ hp,
    fun g hg he => thermal_floor _ _ _ _ _ _ g hq hr hs hg hm he⟩

/-- Average log likelihood of the fair trial and its reversed labeled trial. -/
theorem path_expected_log (x y z : ℝ) :
    pathExpectation x y z (fun d a b c =>
      let m := pathShift d a b c
      log (pathMass x y z a b c / pathMass x y z m.1 m.2.1 m.2.2)) =
      pathEntropy x y z := by
  unfold pathEntropy
  congr 1
  funext d a b c
  exact path_log_ratio x y z d a b c

end Tur
