module

public import Tur.Endpoint

/-! Relative affinities and exact rational identities for the three edges. -/

public section

namespace Tur

/-- Squared weighted projection onto the plane with zero coordinate sum. -/
@[expose] noncomputable def Q (s t v x y z : ℝ) : ℝ :=
  s*x^2+t*y^2+v*z^2-(x+y+z)^2/(1/s+1/t+1/v)

/-- Entropy kernel, with u equal to the square of the integration parameter. -/
@[expose] noncomputable def K (s t v x y z u : ℝ) : ℝ :=
  s*(x^2/(1-u*x^2))+t*(y^2/(1-u*y^2))+v*(z^2/(1-u*z^2))

theorem coordinates (a x z : ℝ) (ha : 0 ≤ a) (hax : a ≤ x) (hxz : x ≤ z)
    (hz : z < 1) :
    ∃ b c : ℝ, 0 ≤ b ∧ b ≤ c ∧ c < 1 ∧ x = (a+b)/(1+a*b) ∧ z = (a+c)/(1+a*c) := by
  have ha1 : a < 1 := lt_of_le_of_lt (hax.trans hxz) hz
  have hx : 0 < 1-a*x := by nlinarith
  have hv : 0 < 1-a*z := by nlinarith
  let b := (x-a)/(1-a*x)
  let c := (z-a)/(1-a*z)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hax) hx.le
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr (hax.trans hxz)) hv.le
  refine ⟨b, c, hb, ?_, ?_, ?_, ?_⟩
  · dsimp [b,c]
    apply (div_le_div_iff₀ hx hv).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxz)
      (show 0 ≤ 1-a^2 by nlinarith)]
  · apply (div_lt_iff₀ hv).mpr
    nlinarith
  · rw [eq_div_iff (by positivity : 1+a*b ≠ 0)]
    linarith only [(div_eq_iff hx.ne').mp (show (x-a)/(1-a*x) = b from rfl)]
  · rw [eq_div_iff (by positivity : 1+a*c ≠ 0)]
    linarith only [(div_eq_iff hv.ne').mp (show (z-a)/(1-a*z) = c from rfl)]

/-- Edge order (23,31,12), after removal of the common smallest affinity. -/
theorem coordEdges (a b c : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hbc : b ≤ c) (hc : c < 1) :
    let x := (a+b)/(1+a*b)
    let z := (a+c)/(1+a*c)
    let h := 1-b*c
    let g := (1-a^2)/(2*((1+a*b)*(1+a*c)))
    (x-z)/(1-x*z)=(b-c)/h ∧ (z-a)/(1-z*a)=c ∧ (a-x)/(1-a*x) = -b ∧
    (1-x*z)/2=g*h ∧ (1-z*a)/2=g*(1+a*b) ∧ (1-a*x)/2=g*(1+a*c) := by
  let x := (a+b)/(1+a*b)
  let z := (a+c)/(1+a*c)
  have hc0 := hb.trans hbc
  have hh : 0 < 1-b*c := by nlinarith
  have hx : x < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 1+a*b)).mpr
    nlinarith [mul_pos (sub_pos.mpr ha1) (sub_pos.mpr (hbc.trans_lt hc))]
  have hz : z < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 1+a*c)).mpr
    nlinarith [mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hc)]
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have h1 : 0 < 1-x*z := by nlinarith
  have h2 : 0 < 1-z*a := by nlinarith
  have h3 : 0 < 1-a*x := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (div_eq_div_iff h1.ne' hh.ne').mpr
    dsimp [x, z]
    field_simp
    ring
  · apply (div_eq_iff h2.ne').mpr
    dsimp [z]
    field_simp
    ring
  · apply (div_eq_iff h3.ne').mpr
    dsimp [x]
    field_simp
    ring
  all_goals field_simp; ring

theorem coordQ (a b c g : ℝ) (hg : 0 < g) (hm : 0 < 1+a*b) (hn : 0 < 1+a*c)
    (hh : 0 < 1-b*c) :
    let h := 1-b*c
    let m := 1+a*b
    let n := 1+a*c
    let R := m+n
    let L := m*n
    Q (g*h) (g*m) (g*n) ((b-c)/h) c (-b) =
      g*(R*(b*c)+(c-b)^2*(((3-h)*L+(1+h)*R)/(L+h*R))) := by
  let h := 1-b*c
  let m := 1+a*b
  let n := 1+a*c
  have pos : 0 < m*n+h*(m+n) := by dsimp [m,n,h]; positivity
  have hm' : 0 < 1+b*a := by rwa [mul_comm b]
  have hn' : 0 < 1+c*a := by rwa [mul_comm c]
  have inv : 1/(g*h)+1/(g*m)+1/(g*n) = (m*n+h*(m+n))/(g*h*m*n) := by
    dsimp [m,n,h]
    field_simp [hm'.ne', hn'.ne']
    ring
  have pos' : 0 < (1+b*a)*(1+c*a)+(1-b*c)*((1+b*a)+(1+c*a)) := by positivity
  dsimp only [Q]
  rw [inv]
  dsimp [m,n,h] at pos ⊢
  field_simp [pos'.ne']
  ring

theorem coordK (a b c g u : ℝ) (_hg : 0 < g) (_hm : 0 < 1+a*b) (_hn : 0 < 1+a*c)
    (hh : 0 < 1-b*c) (_hu : 0 ≤ u) (hu1 : u ≤ 1) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hc : c < 1) :
    let h := 1-b*c
    let m := 1+a*b
    let n := 1+a*c
    let R := m+n
    let Z := 1-u*(b*c)
    let y := u*(c-b)^2
    K (g*h) (g*m) (g*n) ((b-c)/h) c (-b) u =
      g*(R*(b*c)/Z + (c-b)^2*((1+(R-1)*(u*(b*c)))/(Z*(Z^2-y)) + h/(h^2-y))) := by
  let h := 1-b*c
  let Z := 1-u*(b*c)
  let y := u*(c-b)^2
  have hc0 := hb.trans hbc
  have hz : 0 < Z := by dsimp [Z]; nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (mul_nonneg hb hc0)]
  have hx : 0 < 1-u*b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sq_nonneg b)]
  have hv : 0 < 1-u*c^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sq_nonneg c)]
  have hw : Z^2-y = (1-u*b^2)*(1-u*c^2) := by dsimp [Z,y]; ring
  have hs : 0 < Z^2-y := by rw [hw]; exact mul_pos hx hv
  have hD : (c-b)^2 < h^2 := by
    have hr : c-b < h := by dsimp [h]; nlinarith
    nlinarith
  have hy : 0 < h^2-y := by
    dsimp [y]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sq_nonneg (c-b))]
  have he : ((b-c)/h)^2/(1-u*((b-c)/h)^2) = (c-b)^2/(h^2-y) := by
    rw [div_pow, show 1-u*((b-c)^2/h^2) = (h^2-y)/h^2 from by
      dsimp [h,y]; field_simp; ring]
    have hp : 0 < h := hh
    field_simp
    ring
  have hf : (1+a*b)*(c^2/(1-u*c^2)) + (1+a*c)*(b^2/(1-u*b^2)) =
      (1+a*b+(1+a*c))*(b*c)/Z + (c-b)^2*((1+(1+a*b+(1+a*c)-1)*(u*(b*c)))/(Z*(Z^2-y))) := by
    rw [hw]
    have hx' : 0 < 1-b^2*u := by rwa [mul_comm (b^2)]
    have hv' : 0 < 1-c^2*u := by rwa [mul_comm (c^2)]
    field_simp [hx'.ne', hv'.ne']
    dsimp [Z]
    ring
  dsimp only [K]
  rw [he, neg_sq]
  dsimp [h,Z,y] at hf ⊢
  rw [add_assoc, mul_assoc g (1+a*b), mul_assoc g (1+a*c), ← mul_add, hf]
  ring

end Tur
