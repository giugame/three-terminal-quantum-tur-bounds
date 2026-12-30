module
public import Tur.Floor

/-! The raw two-level thermal moments and the unique positive floor parameter. -/

public section
noncomputable section
open Real Set
namespace Tur

@[expose] def occ (q : ℝ) : ℝ := 1/(1+q)
@[expose] def pol (q : ℝ) : ℝ := (q-1)/(q+1)

@[expose] def thermalMean (q r s i j k : ℝ) : ℝ :=
  ((occ s-occ r)*(j-k)+(occ q-occ s)*(k-i)+(occ r-occ q)*(i-j))/2

@[expose] def jumpWeight (q r : ℝ) : ℝ := occ q+occ r-2*occ q*occ r

@[expose] def thermalSecond (q r s i j k : ℝ) : ℝ :=
  (jumpWeight r s*(j-k)^2+jumpWeight s q*(k-i)^2+jumpWeight q r*(i-j)^2)/2

@[expose] def thermalEntropy (q r s : ℝ) : ℝ :=
  ((occ s-occ r)*(log r-log s)+(occ q-occ s)*(log s-log q)+
   (occ r-occ q)*(log q-log r))/2

theorem pol_bounds (q : ℝ) (hq : 1 < q) : 0 < pol q ∧ pol q < 1 := by
  have hq0 : 0 < q := by linarith
  unfold pol
  exact ⟨div_pos (sub_pos.mpr hq) (by positivity),
    (div_lt_iff₀ (by positivity : 0 < q+1)).mpr (by linarith)⟩

/-- Three identities with no division by an affinity difference. -/
theorem thermal_edge (q r : ℝ) (hq : 1 < q) (hr : 1 < r) :
    let w := wt (pol q) (pol r)
    let d := bias (pol q) (pol r)
    w = jumpWeight q r ∧ w*d = occ r-occ q ∧
    w*(d*artanh d) = (occ r-occ q)*(log q-log r)/2 := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨ha,ha1⟩ := pol_bounds q hq
  obtain ⟨hb,hb1⟩ := pol_bounds r hr
  have hd : 0 < 1-pol q*pol r := by nlinarith
  have h1 : wt (pol q) (pol r) = jumpWeight q r := by
    unfold wt pol jumpWeight occ
    field_simp
    ring
  have h2 : wt (pol q) (pol r)*bias (pol q) (pol r) = occ r-occ q := by
    unfold wt bias
    rw [div_mul_div_comm, mul_comm (1-pol q*pol r),
      mul_div_mul_right _ _ hd.ne']
    unfold pol occ
    field_simp
    ring
  have h3 : bias (pol q) (pol r) = (q/r-1)/(q/r+1) := by
    unfold bias
    apply (div_eq_div_iff hd.ne' (by positivity : q/r+1 ≠ 0)).mpr
    unfold pol
    field_simp
    ring
  refine ⟨h1,h2,?_⟩
  rw [← mul_assoc, h2, h3, ← Real.log_div hq0.ne' hr0.ne',
      Real.log_eq_two_mul_artanh (div_nonneg hq0.le hr0.le)]
  ring

theorem thermal_floor (q r s i j k g : ℝ) (hq : 1 < q) (hr : 1 < r) (hs : 1 < s)
    (hg : 0 < g) (hm : thermalMean q r s i j k ≠ 0)
    (he : thermalEntropy q r s = g*tanh g) :
    2/(tanh g)^2-1 < (thermalSecond q r s i j k-(thermalMean q r s i j k)^2) /
      (thermalMean q r s i j k)^2 := by
  obtain ⟨ha,ha1⟩ := pol_bounds q hq
  obtain ⟨hb,hb1⟩ := pol_bounds r hr
  obtain ⟨hc,hc1⟩ := pol_bounds s hs
  obtain ⟨w1,m1,s1⟩ := thermal_edge r s hr hs
  obtain ⟨w2,m2,s2⟩ := thermal_edge s q hs hq
  obtain ⟨w3,m3,s3⟩ := thermal_edge q r hq hr
  have h := three_terminal_floor (pol q) (pol r) (pol s) (j-k) (k-i) (i-j) g
    ha hb hc ha1 hb1 hc1 (by ring) hg
  dsimp only at h
  rw [s1,s2,s3,m1,m2,m3,w1,w2,w3] at h
  apply h hm
  unfold thermalEntropy at he
  linarith only [he]

theorem monotone_g_tanh : StrictMonoOn (fun v : ℝ => v*tanh v) (Ioi 0) := by
  intro a ha b _ hab
  have ha0 : 0 < a := ha
  have hb : 0 < b := ha0.trans hab
  have ht : 0 < tanh a := by
    by_contra! hn
    have h := artanh_nonpos hn
    rw [artanh_tanh] at h
    exact ha0.not_ge h
  have htb : tanh a < tanh b := by
    by_contra! hn
    have h := artanh_le_artanh (neg_one_lt_tanh b) (tanh_lt_one a) hn
    rw [artanh_tanh,artanh_tanh] at h
    exact hab.not_ge h
  exact (mul_lt_mul_of_pos_right hab ht).trans (mul_lt_mul_of_pos_left htb hb)

/-- Existence follows on the finite interval [0,1+S/tanh(1)]. -/
theorem floor_parameter (S : ℝ) (hS : 0 < S) : ∃! g : ℝ, 0 < g ∧ S = g*tanh g := by
  have ht : 0 < tanh 1 := by
    by_contra! hn
    have h := artanh_nonpos hn
    rw [artanh_tanh] at h
    norm_num at h
  let b := 1+S/tanh 1
  have h1 : 1 < b := lt_add_of_pos_right _ (div_pos hS ht)
  have hb : 0 < b := zero_lt_one.trans h1
  have ht1 : tanh 1 ≤ tanh b := by
    by_contra! hn
    have h := artanh_le_artanh (neg_one_lt_tanh b) (tanh_lt_one 1) hn.le
    rw [artanh_tanh,artanh_tanh] at h
    exact h1.not_ge h
  have hu : S ≤ b*tanh b := calc
    S ≤ b*tanh 1 := by unfold b; rw [add_mul, div_mul_cancel₀ _ ht.ne']; linarith
    _ ≤ b*tanh b := mul_le_mul_of_nonneg_left ht1 hb.le
  have hc : Continuous (fun x : ℝ => x*tanh x) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact continuous_id.mul
      (Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne'))
  obtain ⟨g,hg,hgt⟩ := intermediate_value_Icc hb.le hc.continuousOn
    (show S ∈ Icc ((0:ℝ)*tanh 0) (b*tanh b) from ⟨by simpa using hS.le,hu⟩)
  change g*tanh g = S at hgt
  have hp : 0 < g := by
    rcases hg.1.eq_or_lt with e | h
    · rw [← e,zero_mul] at hgt
      exact False.elim (hS.ne hgt)
    exact h
  refine ⟨g,⟨hp,hgt.symm⟩,?_⟩
  rintro w ⟨hw,he⟩
  exact monotone_g_tanh.injOn hw hp (he.symm.trans hgt.symm)

theorem edge_entropy (q r : ℝ) (hq : 1 < q) (hr : 1 < r) :
    0 ≤ (occ r-occ q)*(log q-log r) ∧
    ((occ r-occ q)*(log q-log r) = 0 → occ r = occ q) := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  rcases lt_trichotomy q r with h|h|h
  · have hn : occ r < occ q := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hp := mul_pos_of_neg_of_neg (sub_neg.mpr hn) (sub_neg.mpr (log_lt_log hq0 h))
    exact ⟨hp.le,fun h0 => (hp.ne' h0).elim⟩
  · simp [h]
  · have hn : occ q < occ r := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hp := mul_pos (sub_pos.mpr hn) (sub_pos.mpr (log_lt_log hr0 h))
    exact ⟨hp.le,fun h0 => (hp.ne' h0).elim⟩

theorem thermal_entropy_pos (q r s i j k : ℝ) (hq : 1 < q) (hr : 1 < r) (hs : 1 < s)
    (hm : thermalMean q r s i j k ≠ 0) : 0 < thermalEntropy q r s := by
  obtain ⟨h1,e1⟩ := edge_entropy r s hr hs
  obtain ⟨h2,e2⟩ := edge_entropy s q hs hq
  obtain ⟨h3,e3⟩ := edge_entropy q r hq hr
  unfold thermalEntropy
  by_contra! hn
  have hsr := e1 (by linarith)
  have hqs := e2 (by linarith)
  apply hm
  simp [thermalMean,hqs,hsr]

/-- Only the three physical inequalities q_i>1 and nonzero mean work are
    needed. The gaps can be any real numbers, allowing all positive gaps. -/
theorem sharp_thermal_floor (q r s i j k : ℝ) (hq : 1 < q) (hr : 1 < r) (hs : 1 < s)
    (hm : thermalMean q r s i j k ≠ 0) :
    ∃! g : ℝ, 0 < g ∧ thermalEntropy q r s = g*tanh g ∧
      2/(tanh g)^2-1 < (thermalSecond q r s i j k-(thermalMean q r s i j k)^2) /
        (thermalMean q r s i j k)^2 := by
  obtain ⟨g,⟨hg,he⟩,hu⟩ := floor_parameter _ (thermal_entropy_pos q r s i j k hq hr hs hm)
  exact ⟨g,⟨hg,he,thermal_floor q r s i j k g hq hr hs hg hm he⟩,
    fun t h => hu t ⟨h.1,h.2.1⟩⟩

end Tur

