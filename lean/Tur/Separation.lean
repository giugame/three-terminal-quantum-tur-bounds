module
public import Tur.Scaled
public import Tur.Paths

/-! Quantitative separation via an integral of a square. -/
public section
open Real Set MeasureTheory
noncomputable section
namespace Tur

@[expose] def gapIntegrand (t d r : ℝ) : ℝ :=
  (1-d*t^2)*(r^2-d)/(1-r^2*t^2)

@[expose] def gapOffset (t : ℝ) : ℝ := 1/t^2-1/(t*artanh t)

theorem gap_cont {t : ℝ} (d : ℝ) (ht : t^2 < 1) :
    ContinuousOn (gapIntegrand t d) (Icc 0 1) := by
  unfold gapIntegrand
  exact (continuousOn_const.mul ((continuousOn_id.pow 2).sub continuousOn_const)).div
    (continuousOn_const.sub ((continuousOn_id.pow 2).mul continuousOn_const))
    (fun r hr => (kernel_den t r ht hr).ne')

theorem gap_mono_integral (s t d : ℝ) (h : s^2 ≤ t^2) (ht : t^2 < 1) :
    (∫ r in (0:ℝ)..1, gapIntegrand s d r) ≤ ∫ r in (0:ℝ)..1, gapIntegrand t d r := by
  have hs := lt_of_le_of_lt h ht
  apply intervalIntegral.integral_mono_on zero_le_one
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact gap_cont d hs))
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact gap_cont d ht))
  intro r hr
  unfold gapIntegrand
  apply (div_le_div_iff₀ (kernel_den s r hs hr) (kernel_den t r ht hr)).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (r^2-d))]

theorem gap_integral (t d : ℝ) (ht : 0 < t) (ht1 : t^2 < 1) (hp : 0 < t*artanh t) :
    (∫ r in (0:ℝ)..1, gapIntegrand t d r) =
      (1-d*t^2)*(gapOffset t-d)*(t*artanh t)/t^2 := by
  have form : ∀ r ∈ uIcc (0:ℝ) 1, gapIntegrand t d r =
      (1-d*t^2)*((1-d*t^2)/t^4*integrand t r - 1/t^2) := by
    rw [uIcc_of_le zero_le_one]
    intro r hr
    have hn := kernel_den t r ht1 hr
    unfold gapIntegrand integrand
    set w := 1-r^2*t^2 with hw
    field_simp
    rw [hw]
    ring
  have hi : IntervalIntegrable (fun r => (1-d*t^2)/t^4*integrand t r) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (continuous_kernel ht1)
  rw [intervalIntegral.integral_congr (g := fun r => (1-d*t^2)*((1-d*t^2)/t^4*integrand t r-1/t^2))
      (show EqOn _ _ _ from fun r hr => form r hr),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_kernel t ht1, intervalIntegral.integral_const]
  rw [sub_zero, one_smul]
  unfold gapOffset
  have ha : 0 < artanh t := pos_of_mul_pos_right hp ht.le
  field_simp
  ring

theorem gap_zero_integral (d : ℝ) :
    (∫ r in (0:ℝ)..1, gapIntegrand 0 d r) = 1/3-d := by
  have der : ∀ r ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x => x^3/3-d*x) (gapIntegrand 0 d r) r := by
    intro r _
    have h := (((hasDerivAt_id' r).pow 3).div_const 3).sub ((hasDerivAt_id' r).const_mul d)
    convert h using 1
    simp [gapIntegrand]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact gap_cont d (by norm_num)))]
  norm_num

theorem gap_offset_compare (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht : t^2 < 1)
    (hsa : 0 < s*artanh s) (hta : 0 < t*artanh t) :
    1/3 ≤ gapOffset t ∧ gapOffset s ≤ gapOffset t := by
  have hp := hs.trans_le hst
  have h2 : s^2 ≤ t^2 := by nlinarith
  have hv : (∫ r in (0:ℝ)..1, gapIntegrand t (gapOffset t) r) = 0 := by
    rw [gap_integral t _ hp ht hta,sub_self,mul_zero,zero_mul,zero_div]
  constructor
  · have h := gap_mono_integral 0 t (gapOffset t) (by nlinarith) ht
    rw [gap_zero_integral,hv] at h
    exact sub_nonpos.mp h
  have h := gap_mono_integral s t (gapOffset t) h2 ht
  rw [gap_integral s _ hs (lt_of_le_of_lt h2 ht) hsa,hv] at h
  have hd : gapOffset t < 1/t^2 := sub_lt_self _ (by positivity)
  have hx : 0 < 1-gapOffset t*s^2 := sub_pos.mpr
    ((lt_div_iff₀ (sq_pos_of_pos hs)).mp
      (hd.trans_le (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hs) h2)))
  by_contra! hbad
  have hm := sub_pos.mpr hbad
  exact (not_lt_of_ge h) (by positivity)

theorem gap_tanh_pos (g : ℝ) (hg : 0 < g) : 0 < tanh g := by
  by_contra! hn
  have h := artanh_nonpos hn
  rw [artanh_tanh] at h
  exact hg.not_ge h

theorem gap_curve (S L g h : ℝ) (hs : 0 < S) (hl : 0 < L) (hl1 : L ≤ 1)
    (hg : 0 < g) (hh : 0 < h) (he : S = g*tanh g) (he' : S/L = h*tanh h) :
    2/3*(1/L-1) ≤ (2/(L*(tanh h)^2)-1) - (2/(tanh g)^2-1) := by
  have hd : S ≤ S/L := (le_div_iff₀ hl).mpr (by nlinarith)
  have hgh : g ≤ h := by
    by_contra! hbad
    have hlt : h*tanh h < g*tanh g := monotone_g_tanh hh hg hbad
    linarith only [hd,he,he',hlt]
  have hs0 := gap_tanh_pos g hg
  have ht0 := gap_tanh_pos h hh
  have hst : tanh g ≤ tanh h := by
    by_contra! hn
    have h' := artanh_le_artanh (neg_one_lt_tanh h) (tanh_lt_one g) hn.le
    rw [artanh_tanh,artanh_tanh] at h'
    exact hn.ne (congrArg tanh (le_antisymm h' hgh))
  have hsa : 0 < tanh g*artanh (tanh g) := by rw [artanh_tanh]; positivity
  have hta : 0 < tanh h*artanh (tanh h) := by rw [artanh_tanh]; positivity
  obtain ⟨ho,hm⟩ := gap_offset_compare _ _ hs0 hst (tanh_sq_lt_one h) hsa hta
  have hid : (2/(L*(tanh h)^2)-1) - (2/(tanh g)^2-1) =
      2*((1/L-1)*gapOffset (tanh h) + (gapOffset (tanh h)-gapOffset (tanh g))) := by
    unfold gapOffset
    rw [artanh_tanh,artanh_tanh,mul_comm (tanh h) h,mul_comm (tanh g) g,← he,← he']
    field_simp
    ring
  rw [hid]
  have hnn : 0 ≤ 1/L-1 := sub_nonneg.mpr ((le_div_iff₀ hl).mpr (by simpa using hl1))
  linarith only [hm,mul_le_mul_of_nonneg_left ho hnn]

theorem gap_sinh (x L : ℝ) (hl : 0 < L) (ha : L ≤ 1-(tanh (x/2))^2) :
    2/3*(sinh (x/2))^2 ≤ 2/3*(1/L-1) := by
  have hc := cosh_pos (x/2)
  have hd : 1-(tanh (x/2))^2=1/(cosh (x/2))^2 := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    linarith only [cosh_sq_sub_sinh_sq (x/2)]
  rw [hd] at ha
  have h := div_le_div_of_nonneg_left zero_le_one hl ha
  rw [one_div_one_div] at h
  linarith only [h,cosh_sq_sub_sinh_sq (x/2)]

/-- Quantitative penalty stated on the literal sixteen-path distribution.
The least dimensionless gap is x. -/
theorem path_separation (x y z i j k g : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hm : pathMean x y z i j k ≠ 0) (hg : 0 < g) (he : pathEntropy x y z = g*tanh g) :
    let L := wt (pol (exp z)) (pol (exp x)) + wt (pol (exp x)) (pol (exp y))
    2/3*(sinh (x/2))^2 ≤ 2/3*(1/L-1) ∧
      2/3*(1/L-1) ≤ (pathSecond x y z i j k - (pathMean x y z i j k)^2) /
        (pathMean x y z i j k)^2 - (2/(tanh g)^2-1) := by
  intro L
  have hs := (path_floor x y z i j k hx (hx.trans_le hxy) (hx.trans_le (hxy.trans hyz)) hm).1
  have hq := one_lt_exp_iff.mpr hx
  have hr := exp_le_exp.mpr hxy
  have hz := exp_le_exp.mpr hyz
  obtain ⟨hl,hu⟩ := thermal_lambda_bounds _ _ _ hq hr hz
  change 0 < L at hl
  change L ≤ 1 - (pol (exp x))^2 at hu
  rw [pol_eq_tanh_log _ hq,log_exp] at hu
  obtain ⟨h,⟨hp,heh⟩,_⟩ := floor_parameter _ (div_pos hs hl)
  have hcurve := gap_curve _ _ g h hs hl (by nlinarith [sq_nonneg (tanh (x/2))]) hg hp he heh
  refine ⟨gap_sinh x L hl hu, hcurve.trans (sub_le_sub ?_ le_rfl)⟩
  rw [path_entropy_eq] at heh
  rw [path_mean_eq] at hm
  rw [path_second_eq,path_mean_eq]
  exact scaled_thermal_floor _ _ _ _ _ _ _ hq hr hz hm hp heh

end Tur
