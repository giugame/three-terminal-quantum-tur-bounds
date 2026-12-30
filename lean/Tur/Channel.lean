module

public import Tur.Thermal
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A relaxation to independent channel coefficients can cross the floor. -/

public section
noncomputable section
open Real
namespace Tur

@[expose] def channelTerm (q r : ℝ) : ℝ :=
  (occ r-occ q)^2 / jumpWeight q r

@[expose] def channelPi : ℝ :=
  channelTerm 8 14 + channelTerm 14 (1001/1000) + channelTerm (1001/1000) 8

theorem channel_pi_value :
    channelPi = 487979352646/707622210955 ∧ (519/625:ℝ)^2 < channelPi := by
  norm_num [channelPi,channelTerm,jumpWeight,occ]

theorem channel_temperature_order :
    0 < log (1001/1000) ∧ log (1001/1000) < log 8/10 ∧ log 8/10 < log 14/11 := by
  have h := log_lt_log (by norm_num : (0:ℝ) < (1001/1000)^10)
    (by norm_num : (1001/1000:ℝ)^10 < 8)
  have h' := log_lt_log (by norm_num : (0:ℝ) < 8^11) (by norm_num : (8:ℝ)^11 < 14^10)
  rw [log_pow] at h
  rw [log_pow,log_pow] at h'
  norm_num at h h'
  exact ⟨log_pos (by norm_num), by linarith, by linarith⟩

/-- The ratio 14^5/2^19 is close enough to one for the tangent bound. -/
theorem channel_entropy_lt : thermalEntropy (1001/1000) 8 14 < 2469/2500 := by
  have h14 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 14^5/2^19)
  rw [log_div (by norm_num) (by norm_num), log_pow, log_pow] at h14
  have h8 := log_pow (2:ℝ) 3
  have h0 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1001/1000)⁻¹)
  rw [log_inv] at h0
  norm_num at h14 h8 h0
  unfold thermalEntropy occ
  norm_num
  linarith only [h14,h8,h0,log_two_lt_d9]

/-- Use the reciprocal tangent estimate on 2^24 / (572/53)^7. -/
theorem channel_pivot_gt : (2469/2500:ℝ) < (519/625)*artanh (519/625) := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2^24/(572/53)^7)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  norm_num at h
  rw [artanh_eq_half_log (by constructor <;> norm_num : (519/625:ℝ) ∈ Set.Icc (-1) 1)]
  norm_num
  linarith only [h,log_two_gt_d9]

theorem channel_violation (g : ℝ) (hg : 0 < g)
    (hs : thermalEntropy (1001/1000) 8 14 = g*tanh g) :
    2/channelPi-1 < 2/(tanh g)^2-1 := by
  have ht : 0 < tanh g := by
    by_contra! hn
    have hc := artanh_nonpos hn
    rw [artanh_tanh] at hc
    exact hg.not_ge hc
  have hp : tanh g < 519/625 := by
    by_contra! hn
    have ha := artanh_le_artanh (by norm_num : (-1:ℝ) < 519/625) (tanh_lt_one g) hn
    rw [artanh_tanh] at ha
    have hc := mul_le_mul hn ha (artanh_nonneg (by norm_num)) ht.le
    linarith only [hs, hc, channel_entropy_lt, channel_pivot_gt]
  apply sub_lt_sub_right
  apply div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos ht)
  exact lt_trans (by nlinarith : tanh g ^ 2 < (519/625:ℝ)^2) channel_pi_value.2

end Tur
