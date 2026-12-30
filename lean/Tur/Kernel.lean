module
public import Tur.Endpoint
public section
namespace Tur

theorem beta_bound (h R L : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hR : 2 ≤ R) (hL : R ≤ 2*L) :
    let β := ((3-h)*L+(1+h)*R)/(L+h*R)
    0 < β ∧ β ≤ 2*((5+h)/(2*(1+2*h))) := by
  have hl : 0 < L := by linarith
  have hr : 0 < R := by linarith
  constructor
  · have ht : 0 < 3-h := by linarith
    positivity
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sq_nonneg (1-h)) (sub_nonneg.mpr hL)]

/-- Strict comparison at every nonzero integration point. -/
theorem reduced_kernel (p D R L g u : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (hD : 0 ≤ D) (hD1 : D < (1-p)^2) (hR : 2 ≤ R) (hL : R ≤ 2*L)
    (hg : 0 < g) (hgR : g*R < 1) (hu : 0 < u) (hu1 : u ≤ 1)
    (hne : 0 < p+D) :
    let h := 1-p
    let Z := 1-u*p
    let y := u*D
    let β := ((3-h)*L+(1+h)*R)/(L+h*R)
    let q := g*(R*p+D*β)
    0 < q ∧ q < 1 ∧ q/(1-u*q) <
      g*(R*p/Z + D*((1+(R-1)*(u*p))/(Z*(Z^2-y)) + h/(h^2-y))) := by
  let h := 1-p
  let Z := 1-u*p
  let y := u*D
  let α := (5+h)/(2*(1+2*h))
  let β := ((3-h)*L+(1+h)*R)/(L+h*R)
  let q := g*(R*p+D*β)
  let W := p+β/R*D
  have hh : 0 < h := sub_pos.mpr hp1
  have hh1 : h ≤ 1 := by unfold h; linarith
  have hZ : 0 < Z := by unfold Z; nlinarith
  have hy : 0 ≤ y := by unfold y; positivity
  have hyl : y ≤ u*h^2 := mul_le_mul_of_nonneg_left hD1.le hu.le
  have hys : y < h^2 := lt_of_le_of_lt (mul_le_of_le_one_left hD hu1) hD1
  have hr : 0 < R := by linarith
  have ha : 0 < α := by unfold α; positivity
  have hb : 0 < β ∧ β ≤ 2*α := beta_bound h R L hh hh1 hR hL
  have hb' : β/R ≤ α := by
    apply (div_le_iff₀ hr).mpr
    nlinarith [hb.2]
  have hW : 0 < W := by
    unfold W
    rcases hp.eq_or_lt with he|he
    · have hd : 0 < D := by linarith
      exact add_pos_of_nonneg_of_pos hp (mul_pos (div_pos hb.1 hr) hd)
    · exact add_pos_of_pos_of_nonneg he (mul_nonneg (div_pos hb.1 hr).le hD)
  have hW1 : W < 1 := calc
    W ≤ p+α*D := by unfold W; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb' hD)
    _ < p+α*h^2 := by exact add_lt_add_right (mul_lt_mul_of_pos_left hD1 ha) p
    _ ≤ 1 := by
      have hm : α*h ≤ 1 := by
        unfold α
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      have he : p+h = 1 := by unfold h; ring
      nlinarith [mul_le_mul_of_nonneg_right hm hh.le]
  have eq : q = g*R*W := by unfold q W; field_simp
  have hq : 0 < q := by rw [eq]; positivity
  have hqW : q < W := by rw [eq]; exact mul_lt_of_lt_one_left hW hgR
  have he : 1-(1-p) = p := by ring
  have den := endpointDenomsClosed h u y hh hh1 hu.le hu1 hy hyl hys
  have endp := endpointClosed h u y hh hh1 hu.le hu1 hy hyl hys
  have hph : 1-h = p := he
  dsimp only at den endp
  rw [hph] at den endp
  have dd : 0 < Z-α*y ∧ 0 < Z^2-y ∧ 0 < h^2-y := den
  have dw : Z-α*y ≤ 1-u*W := by
    unfold Z W y
    linarith only [mul_le_mul_of_nonneg_right hb' (mul_nonneg hu.le hD)]
  have hw : 0 < 1-u*W := lt_of_lt_of_le dd.1 dw
  have lower : β/(1-u*W) ≤ 2*α/(Z-α*y) :=
    (div_le_div_of_nonneg_left hb.1.le dd.1 dw).trans
      (div_le_div_of_nonneg_right hb.2 dd.1.le)
  have extra : (2-Z)/(Z^2-y) ≤ (1+(R-1)*(u*p))/(Z^2-y) := by
    apply div_le_div_of_nonneg_right _ dd.2.1.le
    unfold Z
    linarith only [mul_nonneg (sub_nonneg.mpr hR) (mul_nonneg hu.le hp)]
  have cmp : β/(1-u*W) ≤ (1+(R-1)*(u*p))/(Z^2-y)+Z*h/(h^2-y) :=
    lower.trans (endp.trans (add_le_add extra le_rfl))
  refine ⟨hq,hqW.trans hW1,?_⟩
  change q/(1-u*q) < g*(R*p/Z + D*((1+(R-1)*(u*p))/(Z*(Z^2-y)) + h/(h^2-y)))
  calc
    q/(1-u*q) < q/(1-u*W) :=
      div_lt_div_of_pos_left hq hw (by nlinarith)
    _ = g*(R*p/Z+D/Z*(β/(1-u*W))) := by
      unfold q
      field_simp
      unfold Z W
      field_simp
      ring
    _ ≤ g*(R*p/Z+D/Z*((1+(R-1)*(u*p))/(Z^2-y)+Z*h/(h^2-y))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left cmp (div_nonneg hD hZ.le))) hg.le
    _ = _ := by
      have d1 := dd.2.1
      have d2 := dd.2.2
      field_simp

end Tur
