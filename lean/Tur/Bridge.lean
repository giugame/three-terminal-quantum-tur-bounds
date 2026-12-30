module
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section
open Set MeasureTheory
noncomputable section
namespace Tur

@[expose] def integrand (t r : ℝ) := t^2/(1-r^2*t^2)

theorem kernel_den (t r : ℝ) (ht : t^2 < 1) (hr : r ∈ Icc (0:ℝ) 1) :
    0 < 1-r^2*t^2 := by
  have h : r^2 ≤ 1 := by nlinarith [hr.1,hr.2]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg t)]

theorem continuous_kernel {t : ℝ} (ht : t^2 < 1) :
    ContinuousOn (integrand t) (Icc 0 1) := by
  unfold integrand
  exact continuousOn_const.div
    (continuousOn_const.sub ((continuousOn_id.pow 2).mul continuousOn_const))
    (fun r hr => (kernel_den t r ht hr).ne')

theorem integral_kernel (t : ℝ) (ht : t^2 < 1) :
    (∫ r in (0:ℝ)..1, integrand t r) = t * Real.artanh t := by
  let F (r : ℝ) := (t/2)*(Real.log (1+t*r)-Real.log (1-t*r))
  have hd : ∀ r ∈ uIcc (0:ℝ) 1, HasDerivAt F (integrand t r) r := by
    rw [uIcc_of_le zero_le_one]
    intro r hr
    have hn := kernel_den t r ht hr
    have hp : 0 < 1+t*r := by nlinarith [sq_nonneg (1+t*r)]
    have hm : 0 < 1-t*r := by nlinarith [sq_nonneg (1-t*r)]
    have h := (hasDerivAt_id' r).const_mul t
    have j := (((h.const_add 1).log hp.ne').sub ((h.const_sub 1).log hm.ne')).const_mul (t/2)
    have he : integrand t r = t/2 * (t*1/(1+t*r) - -(t*1)/(1-t*r)) := by
      unfold integrand
      rw [show 1-r^2*t^2 = (1+t*r)*(1-t*r) by ring]
      field_simp
      ring
    rw [he]
    exact j
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact continuous_kernel ht))]
  have h1 : 0 < 1+t := by nlinarith [sq_nonneg (1+t)]
  have h2 : 0 < 1-t := by nlinarith [sq_nonneg (1-t)]
  rw [Real.artanh_eq_half_log (show t ∈ Icc (-1:ℝ) 1 from ⟨by linarith, by linarith⟩),
      Real.log_div h1.ne' h2.ne']
  simp [F]
  ring

theorem weighted_integral (s t v x y z : ℝ)
    (hx : x^2 < 1) (hy : y^2 < 1) (hz : z^2 < 1) :
    (∫ r in (0:ℝ)..1, s*integrand x r+t*integrand y r+v*integrand z r) =
       s*(x*Real.artanh x)+t*(y*Real.artanh y)+v*(z*Real.artanh z) := by
  have h (a b : ℝ) (hb : b^2 < 1) :
      IntervalIntegrable (fun r => a * integrand b r) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (continuous_kernel hb)
  rw [intervalIntegral.integral_add ((h s x hx).add (h t y hy)) (h v z hz),
    intervalIntegral.integral_add (h s x hx) (h t y hy)]
  simp only [intervalIntegral.integral_const_mul,integral_kernel x hx,integral_kernel y hy,
    integral_kernel z hz]

theorem entropy_of_kernel (s t v x y z q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hx : x^2 < 1) (hy : y^2 < 1) (hz : z^2 < 1)
    (hk : ∀ u : ℝ, 0 < u → u ≤ 1 → q/(1-u*q) <
      s*(x^2/(1-u*x^2))+t*(y^2/(1-u*y^2))+v*(z^2/(1-u*z^2))) :
    Real.sqrt q * Real.artanh (Real.sqrt q) <
      s*(x*Real.artanh x)+t*(y*Real.artanh y)+v*(z*Real.artanh z) := by
  have hq2 : (Real.sqrt q)^2 < 1 := by rwa [Real.sq_sqrt hq.le]
  rw [← integral_kernel _ hq2, ← weighted_integral s t v x y z hx hy hz]
  have h (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) :
      integrand (Real.sqrt q) r < s*integrand x r + t*integrand y r + v*integrand z r := by
    simp only [integrand,Real.sq_sqrt hq.le]
    exact hk _ (sq_pos_of_pos hr.1) (by nlinarith [hr.1,hr.2])
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuous_kernel hq2)
    (((continuousOn_const.mul (continuous_kernel hx)).add
      (continuousOn_const.mul (continuous_kernel hy))).add
      (continuousOn_const.mul (continuous_kernel hz)))
  · exact fun r hr => (h r hr).le
  · exact ⟨1,⟨zero_le_one, le_rfl⟩,h 1 ⟨zero_lt_one,le_rfl⟩⟩

theorem inverse_comparison (q g : ℝ) (hq : 0 < q) (hq1 : q < 1) (hg : 0 < g)
    (hs : Real.sqrt q * Real.artanh (Real.sqrt q) < g * Real.tanh g) :
    q < (Real.tanh g)^2 := by
  have hgt : 0 < Real.tanh g := by
    by_contra! hn
    have h := Real.artanh_nonpos hn
    rw [Real.artanh_tanh] at h
    exact hg.not_ge h
  have ht := Real.tanh_lt_one g
  have hq2 := Real.sq_sqrt hq.le
  have hp := Real.sqrt_pos.mpr hq
  have hlt : Real.sqrt q < 1 := by nlinarith
  by_contra! hf
  have hle : Real.tanh g ≤ Real.sqrt q := by nlinarith
  have hle' := Real.artanh_le_artanh (by linarith : -1 < Real.tanh g) hlt hle
  rw [Real.artanh_tanh] at hle'
  have hmul := mul_le_mul hle hle' hg.le hp.le
  nlinarith

end Tur
