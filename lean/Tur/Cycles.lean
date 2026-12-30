module
public import Tur.Bridge
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Work fluctuations for a fair mixture of a permutation and its inverse.
The estimate is uniform in entropy and applies to every cycle length. -/

public section
open Finset
noncomputable section
namespace Tur

/-- If at most k increments are positive and the increments sum to zero,
their total absolute variation is below k. -/
theorem variation_one_side {n k : ℕ} (v : Fin n → ℝ) (hk : 0 < k)
    (hzero : ∑ i, v i = 0) (hhalf : ∀ i, v i < 1/2)
    (hcount : (univ.filter fun i => 0 < v i).card ≤ k) :
    ∑ i, |v i| < (k : ℝ) := by
  let s := univ.filter fun i => 0 < v i
  have hs : ∑ i, |v i| = ∑ i ∈ s, 2 * v i := by
    calc
      _ = ∑ i, (|v i| + v i) := by rw [sum_add_distrib, hzero, add_zero]
      _ = _ := by
        unfold s
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases h : 0 < v i
        · rw [ite_eq_left h, abs_of_pos h, two_mul]
        · rw [ite_eq_right h, abs_of_nonpos (le_of_not_gt h), neg_add_cancel]
  rw [hs]
  by_cases h : s.Nonempty
  · have ht : (∑ i ∈ s, 2 * v i) < ∑ _i ∈ s, (1 : ℝ) :=
      sum_lt_sum_of_nonempty h (fun i _ => by linarith only [hhalf i])
    rw [sum_const, nsmul_eq_mul, mul_one] at ht
    exact ht.trans_le (Nat.cast_le.mpr hcount)
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    exact Nat.cast_pos.mpr hk

/-- The total rises equal the total falls. Counting the smaller collection
gives the floor of half the site count, also for odd n. -/
theorem permutation_variation {n : ℕ} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ i, 0 < f i ∧ f i < 1/2) :
    ∑ i, |f i - f (π i)| < ((n/2 : ℕ) : ℝ) := by
  let v : Fin n → ℝ := fun i => f i - f (π i)
  let a := univ.filter fun i => 0 < v i
  let b := univ.filter fun i => 0 < -v i
  have hd : Disjoint a b := by
    apply disjoint_left.mpr
    intro i ha hb
    exact (not_lt_of_ge (neg_nonpos.mpr (mem_filter.mp ha).2.le)) (mem_filter.mp hb).2
  have hcard : a.card + b.card ≤ n := by
    rw [← card_union_of_disjoint hd]
    exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hz : ∑ i, v i = 0 := by
    unfold v
    rw [sum_sub_distrib, Equiv.sum_comp π f, sub_self]
  have hk : 0 < n / 2 := Nat.div_pos hn (by decide)
  by_cases ha : a.card ≤ n/2
  · apply variation_one_side v hk hz _ ha
    intro i
    unfold v
    linarith only [(hf i).2, (hf (π i)).1]
  · have hb : b.card ≤ n/2 := by omega
    have hnz : ∑ i, -v i = 0 := by rw [sum_neg_distrib, hz, neg_zero]
    have hneg : ∀ i, -v i < 1/2 := by
      intro i
      unfold v
      linarith only [(hf i).1, (hf (π i)).2]
    have h := variation_one_side (fun i => -v i) hk hnz hneg hb
    simpa only [abs_neg] using h

/-- The edgewise Bernoulli estimate in the Cauchy--Schwarz bound. -/
theorem bernoulli_edge_ratio (x y : ℝ)
    (hx : 0 < x ∧ x < 1/2) (hy : 0 < y ∧ y < 1/2) :
    (x-y)^2 / (x*(1-x)+y*(1-y)) ≤ 2*|x-y| := by
  have hvx : x/2 < x*(1-x) := by nlinarith [hx.1, hx.2]
  have hvy : y/2 < y*(1-y) := by nlinarith [hy.1, hy.2]
  have hv : 0 < x*(1-x)+y*(1-y) := by linarith only [hvx,hvy,hx.1,hy.1]
  have h : |x-y| ≤ 2*(x*(1-x)+y*(1-y)) := by
    apply abs_le.mpr
    constructor <;> linarith only [hvx,hvy,hx.1,hy.1]
  rw [div_le_iff₀ hv, ← sq_abs (x-y), pow_two]
  calc
    _ ≤ |x-y| * (2*(x*(1-x)+y*(1-y))) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

/-- Weighted Cauchy--Schwarz without dividing by a potential difference. -/
theorem cycle_signal_bound {n : ℕ} (d v a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) :
    (∑ i, d i * v i)^2 ≤ (∑ i, (d i)^2 * a i) * ∑ i, (v i)^2 / a i := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => d i * Real.sqrt (a i))
    (fun i => v i / Real.sqrt (a i))
  have hprod (i : Fin n) :
      d i * Real.sqrt (a i) * (v i / Real.sqrt (a i)) = d i * v i := by
    rw [mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (ha i)).ne']
  have hs (i : Fin n) : (Real.sqrt (a i))^2 = a i := Real.sq_sqrt (ha i).le
  simpa only [hprod, mul_pow, div_pow, hs] using h

/-- The conditional mean of work under an occupation permutation. -/
@[expose] def permMean {n : ℕ} (π : Equiv.Perm (Fin n)) (f E : Fin n → ℝ) : ℝ :=
  ∑ i, (E (π i)-E i)*f i

/-- The raw conditional second moment from independent Bernoulli occupations. -/
@[expose] def permSecond {n : ℕ} (π : Equiv.Perm (Fin n)) (f E : Fin n → ℝ) : ℝ :=
  (permMean π f E)^2 + ∑ i, (E (π i)-E i)^2 * (f i*(1-f i))

/-- Reindex the inverse direction. Both raw moments retain the same edge
labels, with an additional contribution to the mixture variance. -/
theorem permutation_moments {n : ℕ} (π : Equiv.Perm (Fin n)) (f E : Fin n → ℝ) :
    let M := (permMean π f E + permMean π.symm f E)/2
    let M₂ := (permSecond π f E + permSecond π.symm f E)/2
    let d := fun i => E (π i)-E i
    let V := fun i => f i*(1-f i)
    (∑ i, d i*(f i-f (π i))) = 2*M ∧
    (∑ i, (d i)^2*(V i+V (π i))) + (permMean π f E - permMean π.symm f E)^2/2 =
      2*(M₂-M^2) := by
  intro M M₂ d V
  have hB : permMean π.symm f E = -∑ i, d i * f (π i) := by
    unfold permMean
    rw [← Equiv.sum_comp π (fun i => (E (π.symm i)-E i)*f i), ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [Equiv.symm_apply_apply]
    unfold d
    ring
  have hBV : (∑ i, (E (π.symm i)-E i)^2*(f i*(1-f i))) =
      ∑ i, (d i)^2*V (π i) := by
    rw [← Equiv.sum_comp π (fun i => (E (π.symm i)-E i)^2*(f i*(1-f i)))]
    apply sum_congr rfl
    intro i _
    rw [Equiv.symm_apply_apply]
    unfold d V
    ring
  constructor
  · simp only [mul_sub, sum_sub_distrib]
    unfold M
    rw [hB]
    change (∑ i, d i * f i) - (∑ i, d i * f (π i)) =
      2 * (((∑ i, d i * f i) + -∑ i, d i * f (π i))/2)
    ring
  · simp only [mul_add, sum_add_distrib]
    unfold M M₂ permSecond
    rw [hBV]
    unfold d V
    ring

/-- For an arbitrary permutation of n sites, including each cyclic shift,
the reciprocal of floor(n/2) is a strict lower bound on the relative
variance of the fair mixture. No entropy restriction is imposed. -/
theorem fair_permutation_floor {n : ℕ} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin n)) (f E : Fin n → ℝ)
    (hf : ∀ i, 0 < f i ∧ f i < 1/2)
    (hm : (permMean π f E + permMean π.symm f E)/2 ≠ 0) :
    let M := (permMean π f E + permMean π.symm f E)/2
    let M₂ := (permSecond π f E + permSecond π.symm f E)/2
    1 / ((n/2 : ℕ) : ℝ) < (M₂ - M^2) / M^2 := by
  intro M M₂
  let k : ℝ := ((n/2 : ℕ) : ℝ)
  let d := fun i => E (π i)-E i
  let v := fun i => f i-f (π i)
  let V := fun i => f i*(1-f i)
  let a := fun i => V i+V (π i)
  have hv (i) : 0 < V i :=
    mul_pos (hf i).1 (by linarith only [(hf i).2])
  have ha (i) : 0 < a i := add_pos (hv i) (hv (π i))
  have hk : 0 < k := Nat.cast_pos.mpr (Nat.div_pos hn (by decide))
  have hm2 : 0 < M^2 := sq_pos_of_ne_zero hm
  have htv : ∑ i, (v i)^2 / a i < 2*k := by
    calc
      _ ≤ ∑ i, 2*|v i| := sum_le_sum (fun i _ =>
        bernoulli_edge_ratio _ _ (hf i) (hf (π i)))
      _ = 2 * ∑ i, |v i| := (mul_sum _ _ _).symm
      _ < 2*k := mul_lt_mul_of_pos_left (permutation_variation hn π f hf) (by norm_num)
  have hcs := cycle_signal_bound d v a ha
  have hmean : (∑ i, d i * v i) = 2*M := (permutation_moments π f E).1
  rw [hmean] at hcs
  let t := ∑ i, (d i)^2 * a i
  have ht : 0 < t := by
    have htn : 0 ≤ t := sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (ha i).le)
    by_contra! hu
    have hz := htn.antisymm' hu
    change (2*M)^2 ≤ t * _ at hcs
    rw [hz, zero_mul] at hcs
    linarith only [hcs, hm2]
  have hV : t ≤ 2*(M₂-M^2) := by
    have h : t + (permMean π f E - permMean π.symm f E)^2/2 = 2*(M₂-M^2) :=
      (permutation_moments π f E).2
    linarith only [h, sq_nonneg (permMean π f E - permMean π.symm f E)]
  have hfin : (2*M)^2 < 2*(M₂-M^2)*(2*k) :=
    (hcs.trans_lt (mul_lt_mul_of_pos_left htv ht)).trans_le
      (mul_le_mul_of_nonneg_right hV (by positivity))
  rw [div_lt_div_iff₀ hk hm2]
  linarith only [hfin]

end Tur