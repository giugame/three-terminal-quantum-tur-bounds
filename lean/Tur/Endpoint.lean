module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic

/-! A two-endpoint certificate for the scalar TUR kernel. -/

public section

namespace Tur

/-- Cleared numerator with the common positive factor 2(1+2h). -/
def endpointPoly (h Z y : ℝ) : ℝ :=
  ((2-Z)*(h^2-y) + Z*h*(Z^2-y)) * (2*(1+2*h)*Z - (5+h)*y)
    - 2*(5+h)*(Z^2-y)*(h^2-y)

/-- The residual cubic at the lower endpoint is nonnegative by two
    polynomial identities and strict monotonicity of cubing. -/
theorem endpointCubic (h Z : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hz : 0 < Z) :
    0 ≤ (1+2*h)*(Z^3+2*h) - 3*h*(2+h)*Z := by
  let A := (1+2*h)*(Z^3+2*h)
  let B := 3*h*(2+h)*Z
  have eq : A^3 - B^3 =
      (1+2*h)^3 * (Z^3-h)^2 * (Z^3+8*h)
      + 27*Z^3*h^2*(1-h)^3*(1+h) := by
    dsimp [A, B]
    ring
  have hb : 0 ≤ 1-h := sub_nonneg.mpr hh1
  have cube : 0 ≤ A^3 - B^3 := by rw [eq]; positivity
  have ha : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have fac : 0 < A^2+A*B+B^2 := by positivity
  change 0 ≤ A-B
  by_contra! hneg
  have hprod := mul_neg_of_neg_of_pos hneg fac
  linarith only [hprod, cube]

theorem endpointLeft (h Z : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hz : 0 < Z) :
    0 ≤ endpointPoly h Z 0 := by
  have eq : endpointPoly h Z 0 =
      2*Z*h*((1+2*h)*(Z^3+2*h)-3*h*(2+h)*Z) := by
    unfold endpointPoly
    ring
  rw [eq]
  exact mul_nonneg (by positivity) (endpointCubic h Z hh hh1 hz)

theorem endpointRight (h u : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ endpointPoly h (1-u*(1-h)) (u*h^2) := by
  have eq : endpointPoly h (1-u*(1-h)) (u*h^2) =
      (1-u*(1-h))*(1-u)*h*(1-h) *
      (2*(1-h)*(1-u)^2 + u*(1-u)*h*(2+5*h-h^2)
       + u^2*h*(1+h)*(2-h)*(2+h)) := by
    unfold endpointPoly
    ring
  have hu' : 0 ≤ 1-u := sub_nonneg.mpr hu1
  have hh' : 0 ≤ 1-h := sub_nonneg.mpr hh1
  have hz : 0 < 1-u*(1-h) := by nlinarith [mul_nonneg hu' hh']
  have h2 : 0 < 2-h := by linarith
  have h3 : 0 < 2+5*h-h^2 := by nlinarith
  rw [eq]
  positivity

/-- Interpolation has a nonnegative remainder because the numerator
    is concave in y. The case u=0 is covered separately. -/
theorem endpointNonneg (h u y : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hy : 0 ≤ y) (hyl : y ≤ u*h^2) :
    0 ≤ endpointPoly h (1-u*(1-h)) y := by
  let Z := 1-u*(1-h)
  let M := u*h^2
  have hz : 0 < Z := by
    dsimp [Z]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hh1)]
  have hM : 0 ≤ M := hy.trans hyl
  have h0 := endpointLeft h Z hh hh1 hz
  have h1 : 0 ≤ endpointPoly h Z M := endpointRight h u hh hh1 hu hu1
  rcases hM.eq_or_lt with heq | hpos
  · have hy0 : y = 0 := le_antisymm (hyl.trans heq.ge) hy
    rw [hy0]
    exact h0
  have eq : M * endpointPoly h Z y =
      (M-y)*endpointPoly h Z 0 + y*endpointPoly h Z M
      + (5+h)*Z*(1-h)*y*M*(M-y) := by
    unfold endpointPoly
    ring
  have hmy : 0 ≤ M-y := sub_nonneg.mpr hyl
  have hh' : 0 ≤ 1-h := sub_nonneg.mpr hh1
  have hpoly : 0 ≤ M * endpointPoly h Z y := by
    rw [eq]
    positivity
  exact nonneg_of_mul_nonneg_right hpoly hpos

/-- The three denominators in the scalar comparison are strictly positive. -/
theorem endpointDenomsClosed (h u y : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (_hu : 0 ≤ u) (hu1 : u ≤ 1) (_hy : 0 ≤ y) (_hyl : y ≤ u*h^2)
    (hy2 : y < h^2) :
    let Z := 1-u*(1-h)
    let α := (5+h)/(2*(1+2*h))
    0 < Z-α*y ∧ 0 < Z^2-y ∧ 0 < h^2-y := by
  let Z := 1-u*(1-h)
  let α := (5+h)/(2*(1+2*h))
  have hz : h ≤ Z := by dsimp [Z]; nlinarith
  have hal : α*h ≤ 1 := by
    dsimp [α]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hy3 : α*y < h := calc
    α*y < α*h^2 := mul_lt_mul_of_pos_left hy2 (by dsimp [α]; positivity)
    _ = α*h*h := by ring
    _ ≤ h := by simpa using mul_le_mul_of_nonneg_right hal hh.le
  exact ⟨sub_pos.mpr (hy3.trans_le hz),
         sub_pos.mpr (hy2.trans_le (by nlinarith)), sub_pos.mpr hy2⟩

theorem endpointClosed (h u y : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hu : 0 ≤ u)
    (hu1 : u ≤ 1) (hy : 0 ≤ y) (hyl : y ≤ u*h^2) (hy2 : y < h^2) :
    let Z := 1-u*(1-h)
    let α := (5+h)/(2*(1+2*h))
    2*α/(Z-α*y) ≤ (2-Z)/(Z^2-y)+Z*h/(h^2-y) := by
  let Z := 1-u*(1-h)
  let α := (5+h)/(2*(1+2*h))
  have hd : 0 < Z-α*y ∧ 0 < Z^2-y ∧ 0 < h^2-y :=
    endpointDenomsClosed h u y hh hh1 hu hu1 hy hyl hy2
  have hpoly : 0 ≤ endpointPoly h Z y :=
    endpointNonneg h u y hh hh1 hu hu1 hy hyl
  change 2*α/(Z-α*y) ≤ (2-Z)/(Z^2-y)+Z*h/(h^2-y)
  rw [div_add_div _ _ hd.2.1.ne' hd.2.2.ne',
      div_le_div_iff₀ hd.1 (mul_pos hd.2.1 hd.2.2)]
  have ht : 0 < 2*(1+2*h) := by positivity
  apply (mul_le_mul_iff_right₀ ht).mp
  have htα : 2*(1+2*h)*α = 5+h := by
    dsimp [α]
    field_simp
  unfold endpointPoly at hpoly
  linarith only [hpoly, congrArg (fun t : ℝ =>
    t*(2*(Z^2-y)*(h^2-y)+((2-Z)*(h^2-y)+Z*h*(Z^2-y))*y)) htα]

theorem endpointDenoms (h u y : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hu : 0 ≤ u) (hu1 : u < 1) (hy : 0 ≤ y) (hyl : y ≤ u*h^2) :
    let Z := 1-u*(1-h)
    let α := (5+h)/(2*(1+2*h))
    0 < Z-α*y ∧ 0 < Z^2-y ∧ 0 < h^2-y :=
  endpointDenomsClosed h u y hh hh1 hu hu1.le hy hyl
    (hyl.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hu1) (sq_pos_of_pos hh)]))

theorem endpoint (h u y : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hu : 0 ≤ u)
    (hu1 : u < 1) (hy : 0 ≤ y) (hyl : y ≤ u*h^2) :
    let Z := 1-u*(1-h)
    let α := (5+h)/(2*(1+2*h))
    2*α/(Z-α*y) ≤ (2-Z)/(Z^2-y)+Z*h/(h^2-y) :=
  endpointClosed h u y hh hh1 hu hu1.le hy hyl
    (hyl.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hu1) (sq_pos_of_pos hh)]))

end Tur
