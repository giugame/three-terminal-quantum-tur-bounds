module

public import Tur.Bridge

/-! Exact comparisons for a biased three-cycle and a symmetric four-cycle. -/
public section
open MeasureTheory Set
noncomputable section

namespace Tur

/-- A rational upper bound proved without decimal approximations. -/
theorem log_two_upper : Real.log 2 < 7/10 := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 2)
    (by norm_num : (2:ℝ) < (1007/1000:ℝ)^100)
  rw [Real.log_pow] at h
  have j := Real.log_lt_sub_one_of_pos
    (by norm_num : (0:ℝ) < 1007/1000) (by norm_num)
  norm_num at h
  linarith

/-- Lower bound by the constant integrand, evaluated at the floor parameter. -/
theorem tanh_sq_le_entropy (g : ℝ) : Real.tanh g ^ 2 ≤ g * Real.tanh g := by
  let t := Real.tanh g
  have ht : t^2 < 1 := Real.tanh_sq_lt_one g
  have h : IntervalIntegrable (integrand t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuous_kernel ht
  have hc : IntervalIntegrable (fun _ : ℝ => t^2) volume 0 1 :=
    intervalIntegrable_const
  have he : (∫ _ in (0:ℝ)..1, t^2) ≤ ∫ r in (0:ℝ)..1, integrand t r := by
    apply intervalIntegral.integral_mono_on zero_le_one hc h
    intro r hr
    unfold integrand
    rw [le_div_iff₀ (kernel_den t r ht hr)]
    nlinarith only [sq_nonneg (r*t^2)]
  rw [intervalIntegral.integral_const, integral_kernel _ ht] at he
  simpa [t, Real.artanh_tanh, mul_comm] using he

theorem contrast_of_entropy (g v : ℝ) (hg : 0 < g) (hv : 0 < v+1)
    (h : g * Real.tanh g * (v+1) < 2) :
    v < 2 / Real.tanh g ^ 2 - 1 := by
  have ht : 0 < Real.tanh g := by
    by_contra! hn
    have hc := Real.artanh_nonpos hn
    rw [Real.artanh_tanh] at hc
    exact hg.not_ge hc
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (sq_pos_of_pos ht), mul_comm]
  exact (mul_le_mul_of_nonneg_right (tanh_sq_le_entropy g) hv.le).trans_lt h

/-- Signed work coefficients for a directed cyclic stroke at three sites. -/
@[expose] def contrastMean3 (a b c d e h : ℝ) : ℝ := a*d + b*e + c*h

@[expose] def contrastSecond3 (a b c d e h : ℝ) : ℝ :=
  (contrastMean3 a b c d e h)^2 + a*(1-a)*d^2 + b*(1-b)*e^2 + c*(1-c)*h^2

/-- Occupations 1/3,1/5,1/17 correspond to q=(2,4,16).
Gaps 3,2,1 give coefficients (-1,-1,2) and (-2,1,1). -/
@[expose] def biasedMean (p : ℝ) : ℝ :=
  p * contrastMean3 (1/3) (1/5) (1/17) (-1) (-1) 2 +
    (1-p) * contrastMean3 (1/3) (1/5) (1/17) (-2) 1 1

@[expose] def biasedSecond (p : ℝ) : ℝ :=
  p * contrastSecond3 (1/3) (1/5) (1/17) (-1) (-1) 2 +
    (1-p) * contrastSecond3 (1/3) (1/5) (1/17) (-2) 1 1

@[expose] def biasedEntropy (p : ℝ) : ℝ :=
  p * contrastMean3 (1/3) (1/5) (1/17) (Real.log 4 - Real.log 2)
    (Real.log 16 - Real.log 4) (Real.log 2 - Real.log 16) +
  (1-p) * contrastMean3 (1/3) (1/5) (1/17) (Real.log 16 - Real.log 2)
    (Real.log 2 - Real.log 4) (Real.log 4 - Real.log 16)

theorem biased_temperature_order :
    0 < Real.log 2 / 3 ∧ Real.log 2 / 3 < Real.log 4 / 2 ∧
      Real.log 4 / 2 < Real.log 16 := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h4 := Real.log_pow (2:ℝ) 2
  have h16 := Real.log_pow (2:ℝ) 4
  norm_num at h4 h16
  constructor
  · positivity
  constructor <;> linarith

theorem biased_entropy_formula (p : ℝ) :
    biasedEntropy p = (174-32*p)/255 * Real.log 2 := by
  have h4 := Real.log_pow (2:ℝ) 2
  have h16 := Real.log_pow (2:ℝ) 4
  norm_num at h4 h16
  unfold biasedEntropy contrastMean3
  rw [h4, h16]
  ring

theorem forward_moments :
    biasedMean 1 = -106/255 ∧ biasedSecond 1 = 66/85 ∧
      biasedEntropy 1 = 142/255 * Real.log 2 := by
  rw [biased_entropy_formula]
  norm_num [biasedMean, biasedSecond, contrastSecond3, contrastMean3]

theorem biased_moments :
    biasedMean (9/10) = -529/1275 ∧ biasedSecond (9/10) = 351/425 ∧
      biasedEntropy (9/10) = 242/425 * Real.log 2 := by
  rw [biased_entropy_formula]
  norm_num [biasedMean, biasedSecond, contrastSecond3, contrastMean3]

theorem forward_violation (g : ℝ) (hg : 0 < g)
    (hs : g*Real.tanh g = biasedEntropy 1) :
    biasedSecond 1 / biasedMean 1 ^ 2 - 1 < 2 / Real.tanh g ^ 2 - 1 := by
  obtain ⟨hm, he, hEnt⟩ := forward_moments
  rw [hm, he]
  apply contrast_of_entropy g _ hg (by norm_num)
  rw [hs, hEnt]
  linarith only [log_two_upper]

theorem biased_violation (g : ℝ) (hg : 0 < g)
    (hs : g*Real.tanh g = biasedEntropy (9/10)) :
    biasedSecond (9/10) / biasedMean (9/10) ^ 2 - 1 < 2 / Real.tanh g ^ 2 - 1 := by
  obtain ⟨hm, he, hEnt⟩ := biased_moments
  rw [hm, he]
  apply contrast_of_entropy g _ hg (by norm_num)
  rw [hs, hEnt]
  linarith only [log_two_upper]

/-- Integrate the first two terms of the geometric expansion. -/
theorem tanh_fourth_le_entropy (g : ℝ) :
    Real.tanh g ^ 2 + (Real.tanh g ^ 2)^2/3 ≤ g * Real.tanh g := by
  let t := Real.tanh g
  let P (r : ℝ) := t^2 + (t^2)^2*r^2
  let F (r : ℝ) := t^2*r + ((t^2)^2/3)*r^3
  have ht : t^2 < 1 := Real.tanh_sq_lt_one g
  have h : IntervalIntegrable (integrand t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuous_kernel ht
  have hc : IntervalIntegrable P volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))
  have hd : ∀ r ∈ uIcc (0:ℝ) 1, HasDerivAt F (P r) r := by
    intro r _
    have hder := ((hasDerivAt_id' r).const_mul (t^2)).add
      ((hasDerivAt_pow 3 r).const_mul ((t^2)^2/3))
    norm_num at hder
    convert hder using 1
    unfold P
    ring
  have he : (∫ r in (0:ℝ)..1, P r) ≤ ∫ r in (0:ℝ)..1, integrand t r := by
    apply intervalIntegral.integral_mono_on zero_le_one hc h
    intro r hr
    unfold integrand P
    rw [le_div_iff₀ (kernel_den t r ht hr)]
    nlinarith only [sq_nonneg (r^2*t^3)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc, integral_kernel _ ht] at he
  simpa [F, t, Real.artanh_tanh, mul_comm] using he

theorem three_quarter_moments :
    biasedMean (3/4) = -211/510 ∧ biasedSecond (3/4) = 9/10 ∧
      biasedEntropy (3/4) = 10/17 * Real.log 2 := by
  rw [biased_entropy_formula]
  norm_num [biasedMean, biasedSecond, contrastSecond3, contrastMean3]

theorem three_quarter_violation (g : ℝ) (hg : 0 < g)
    (hs : g*Real.tanh g = biasedEntropy (3/4)) :
    biasedSecond (3/4) / biasedMean (3/4) ^ 2 - 1 < 2 / Real.tanh g ^ 2 - 1 := by
  obtain ⟨hm, he, hEnt⟩ := three_quarter_moments
  have ht : 0 < Real.tanh g := by
    by_contra! hn
    have hc := Real.artanh_nonpos hn
    rw [Real.artanh_tanh] at hc
    exact hg.not_ge hc
  have hu : Real.tanh g ^ 2 < 44521/117045 := by
    by_contra! hn
    have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 44521/117045) hn 2
    linarith only [hn,hq,hs,hEnt,log_two_upper,tanh_fourth_le_entropy g]
  rw [hm, he, sub_lt_sub_iff_right, lt_div_iff₀ (sq_pos_of_pos ht)]
  linarith only [hu]

/-- q=(5/4,31,3/2,63) and gaps (2,9,1,10). -/
theorem four_temperature_order :
    0 < Real.log (5/4) / 2 ∧ Real.log (5/4) / 2 < Real.log 31 / 9 ∧
    Real.log 31 / 9 < Real.log (3/2) ∧ Real.log (3/2) < Real.log 63 / 10 := by
  have ha := Real.log_lt_log (by norm_num : (0:ℝ) < (5/4:ℝ)^9)
    (by norm_num : (5/4:ℝ)^9 < 31^2)
  have hb := Real.log_lt_log (by norm_num : (0:ℝ) < 31)
    (by norm_num : (31:ℝ) < (3/2)^9)
  have hc := Real.log_lt_log (by norm_num : (0:ℝ) < (3/2:ℝ)^10)
    (by norm_num : (3/2:ℝ)^10 < 63)
  rw [Real.log_pow, Real.log_pow] at ha
  rw [Real.log_pow] at hb hc
  norm_num at ha hb hc
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 5/4)
  exact ⟨by positivity, by linarith, by linarith, by linarith⟩

@[expose] def ringFourMean (a b c d : ℝ) : ℝ :=
  (4/9)*a + (1/32)*b + (2/5)*c + (1/64)*d

@[expose] def ringFourSecond (a b c d : ℝ) : ℝ :=
  (ringFourMean a b c d)^2 + (4/9)*(5/9)*a^2 + (1/32)*(31/32)*b^2 +
    (2/5)*(3/5)*c^2 + (1/64)*(63/64)*d^2

@[expose] def fourMean : ℝ :=
  (ringFourMean 7 (-8) 9 (-8) + ringFourMean 8 (-7) 8 (-9))/2

@[expose] def fourSecond : ℝ :=
  (ringFourSecond 7 (-8) 9 (-8) + ringFourSecond 8 (-7) 8 (-9))/2

theorem four_moments :
    fourMean = 12223/1920 ∧ fourSecond = 6884803/92160 ∧
    fourSecond / fourMean^2 - 1 = 125990391/149401729 := by
  norm_num [fourMean, fourSecond, ringFourMean, ringFourSecond]

/-- The four-cycle ratio is below one and hence below the proposed curve
at every positive parameter, in particular the one corresponding to its entropy. -/
theorem four_violation (g : ℝ) (hg : 0 < g) :
    fourSecond / fourMean^2 - 1 < 2 / Real.tanh g ^ 2 - 1 := by
  have ht : 0 < Real.tanh g := by
    by_contra! hn
    have hc := Real.artanh_nonpos hn
    rw [Real.artanh_tanh] at hc
    exact hg.not_ge hc
  rw [four_moments.2.2, lt_sub_iff_add_lt, lt_div_iff₀ (sq_pos_of_pos ht)]
  linarith only [Real.tanh_sq_lt_one g]

/-- For gaps (3-s,3-t,3) and occupations (1/2,1/2,(1-z)/2),
both directions have the same second moment even when their means differ. -/
theorem biased_boundary_strokes (s t z : ℝ) :
    contrastMean3 (1/2) (1/2) ((1-z)/2) (s-t) t (-s) = z*s/2 ∧
    contrastMean3 (1/2) (1/2) ((1-z)/2) s (t-s) (-t) = z*t/2 ∧
    contrastSecond3 (1/2) (1/2) ((1-z)/2) (s-t) t (-s) =
      (s^2+t^2+(s-t)^2)/4 ∧
    contrastSecond3 (1/2) (1/2) ((1-z)/2) s (t-s) (-t) =
      (s^2+t^2+(s-t)^2)/4 := by
  unfold contrastSecond3 contrastMean3
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- The residual square determines the exact optimal direction on this face. -/
theorem biased_boundary_square (p s t z : ℝ) :
    let d := (2*p-1)/3
    (1+3*d^2)*z^2*((s^2+t^2+(s-t)^2)/4) -
      2*(p*(z*s/2)+(1-p)*(z*t/2))^2 =
      3*z^2/8*((s-t)-d*(s+t))^2 := by
  dsimp
  ring

/-- At the optimal direction the normalized second moment is reduced
by the factor 1+(2p-1)^2/3 relative to equal mixing. -/
theorem biased_boundary_value (p z w : ℝ) (hz : 0 < z) (hw : w ≠ 0) :
    let d := (2*p-1)/3
    let s := w*(1+d)
    let t := w*(1-d)
    ((s^2+t^2+(s-t)^2)/4)/(p*(z*s/2)+(1-p)*(z*t/2))^2 =
      2/(z^2*(1+(2*p-1)^2/3)) := by
  have hp : 0 < 1+(2*p-1)^2/3 := by positivity
  have h : p*(z*(w*(1+(2*p-1)/3))/2)+(1-p)*(z*(w*(1-(2*p-1)/3))/2)
      = (z*w/2)*(1+(2*p-1)^2/3) := by ring
  dsimp
  rw [h]
  field_simp
  ring

theorem biased_boundary_strict (p z w : ℝ) (hz : 0 < z) (hw : w ≠ 0)
    (hp : p ≠ 1/2) :
    let d := (2*p-1)/3
    let s := w*(1+d)
    let t := w*(1-d)
    ((s^2+t^2+(s-t)^2)/4)/(p*(z*s/2)+(1-p)*(z*t/2))^2 - 1 < 2/z^2 - 1 := by
  dsimp
  rw [biased_boundary_value p z w hz hw]
  apply sub_lt_sub_right
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  have h := sq_pos_of_ne_zero (show 2*p-1 ≠ 0 by intro hc; apply hp; linarith)
  nlinarith [mul_pos (sq_pos_of_pos hz) h]

end Tur
