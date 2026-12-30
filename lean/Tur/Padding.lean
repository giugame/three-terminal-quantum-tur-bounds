module

public import Tur.Contrast

/-! Five-site representative of the longer-cycle construction.
The passage to arbitrary length uses the zero coefficients on edges
internal to the constant-gap block. -/
public section
noncomputable section

namespace Tur

/-- The fifth inverse temperature strictly exceeds the fourth. -/
theorem five_temperature_order :
    0 < Real.log (5/4) / 2 ∧ Real.log (5/4) / 2 < Real.log 31 / 9 ∧
    Real.log 31 / 9 < Real.log (3/2) ∧ Real.log (3/2) < Real.log 63 / 10 ∧
    Real.log 63 / 10 < Real.log 64 / 10 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := four_temperature_order
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 63) (by norm_num : (63:ℝ) < 64)
  exact ⟨h₁,h₂,h₃,h₄,by linarith⟩

/-- Bernoulli means for q=(5/4,31,3/2,63,64). -/
@[expose] def ringFiveMean (a b c d e : ℝ) : ℝ :=
  (4/9)*a + (1/32)*b + (2/5)*c + (1/64)*d + (1/65)*e

@[expose] def ringFiveSecond (a b c d e : ℝ) : ℝ :=
  (ringFiveMean a b c d e)^2 + (4/9)*(5/9)*a^2 + (1/32)*(31/32)*b^2 +
    (2/5)*(3/5)*c^2 + (1/64)*(63/64)*d^2 + (1/65)*(64/65)*e^2

/-- Work coefficients of the two cyclic shifts of gaps (2,9,1,10,10). -/
@[expose] def fiveMean : ℝ :=
  (ringFiveMean 7 (-8) 9 0 (-8) + ringFiveMean 8 (-7) 8 (-9) 0)/2

@[expose] def fiveSecond : ℝ :=
  (ringFiveSecond 7 (-8) 9 0 (-8) + ringFiveSecond 8 (-7) 8 (-9) 0)/2

theorem five_moments :
    fiveMean = 158923/24960 ∧ fiveSecond = 447540547/5990400 ∧
    fiveSecond - fiveMean^2 = 21287696959/623001600 ∧
    fiveSecond / fiveMean^2 - 1 = 21287696959/25256519929 := by
  norm_num [fiveMean, fiveSecond, ringFiveMean, ringFiveSecond]

theorem five_violation (g : ℝ) (hg : 0 < g) :
    fiveSecond / fiveMean^2 - 1 < 2 / Real.tanh g ^ 2 - 1 := by
  have ht : 0 < Real.tanh g := by
    by_contra! hn
    have hc := Real.artanh_nonpos hn
    rw [Real.artanh_tanh] at hc
    exact hg.not_ge hc
  rw [five_moments.2.2.2, lt_sub_iff_add_lt, lt_div_iff₀ (sq_pos_of_pos ht)]
  linarith only [Real.tanh_sq_lt_one g]

end Tur
