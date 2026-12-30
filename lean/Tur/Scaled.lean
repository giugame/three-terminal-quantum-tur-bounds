module
public import Tur.Thermal

/-!
The sharp projected comparison with the sum of the two weights incident to
the least polarized site retained. The endpoint argument is already proved
in reduced_kernel, which is uniform in the common scale of the weights.
-/

public section
noncomputable section
open Set Filter Topology MeasureTheory Real
namespace Tur

/-- Clear the positive denominator before taking the common scale to its supremum.
The value at u=1 establishes strict separation of the projected norm from the
scale bound, including the case where the two larger polarizations coincide. -/
theorem scaled_limit (P T : ℝ) (F : ℝ → ℝ) (hT : 0 < T)
    (hk : ∀ A : ℝ, 0 < A → A*T < 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
       0 < A*P ∧ A*P < 1 ∧ A*P/(1-u*(A*P)) < A*F u) :
    0 < P ∧ P < T ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → P/(1-u*(P/T)) ≤ F u := by
  have hT' : 0 < 1/T := by positivity
  obtain ⟨k, hk0, hk1⟩ := exists_between hT'
  have h := hk k hk0 ((lt_div_iff₀ hT).mp hk1) 1 zero_lt_one le_rfl
  have hp : 0 < P := pos_of_mul_pos_right h.1 hk0.le
  have hf : 0 < F 1 := by
    have hden : 0 < 1-1*(k*P) := by linarith [h.2.1]
    exact pos_of_mul_pos_right ((div_pos h.1 hden).trans h.2.2) hk0.le
  have lim (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) : P ≤ F u*(1-u*(P/T)) := by
    have hc : Continuous (fun A : ℝ => F u*(1-u*(A*P))) :=
      continuous_const.mul (continuous_const.sub
        (continuous_const.mul (continuous_id.mul continuous_const)))
    rw [show P/T = 1/T*P by ring]
    apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Iio (1/T)) (hc.tendsto (1/T)))
    apply eventually_of_mem (Ioo_mem_nhdsLT hT')
    intro A hA
    obtain ⟨hA0,hA1⟩ := hA
    obtain ⟨hP,hP1,hK⟩ := hk A hA0 ((lt_div_iff₀ hT).mp hA1) u hu hu1
    have hd : 0 < 1-u*(A*P) :=
      sub_pos.mpr ((mul_le_of_le_one_left hP.le hu1).trans_lt hP1)
    have hi := (div_lt_iff₀ hd).mp hK
    rw [mul_assoc] at hi
    exact (lt_of_mul_lt_mul_left hi hA0.le).le
  have hpt : P < T := by
    have h1 : 0 < 1-1*(P/T) := pos_of_mul_pos_right
      (hp.trans_le (lim 1 zero_lt_one le_rfl)) hf.le
    exact (div_lt_one hT).mp (by linarith)
  refine ⟨hp,hpt,?_⟩
  intro u hu hu1
  have hd : 0 < 1-u*(P/T) := sub_pos.mpr
    ((mul_le_of_le_one_left (div_pos hp hT).le hu1).trans_lt ((div_lt_one hT).mpr hpt))
  exact (div_le_iff₀ hd).mpr (lim u hu hu1)

/-- Sorted polarizations. Lambda equals the combined weight of edges 31 and 12. -/
theorem scaled_sorted_kernel (a x z : ℝ) (ha : 0 < a) (hax : a ≤ x) (hxz : x ≤ z)
    (hz : z < 1) (haz : a < z) :
    let Λ := wt z a + wt a x
    let q := Q (wt x z) (wt z a) (wt a x) (bias x z) (bias z a) (bias a x)
    0 < q ∧ q < Λ ∧ Λ ≤ 1-a^2 ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      q/(1-u*(q/Λ)) ≤ K (wt x z) (wt z a) (wt a x) (bias x z) (bias z a) (bias a x) u := by
  have hΛ : wt z a + wt a x ≤ 1-a^2 := by
    unfold wt
    nlinarith [hax.trans hxz]
  intro Λ q
  suffices g : 0 < q ∧ q < Λ ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
      q/(1-u*(q/Λ)) ≤ K (wt x z) (wt z a) (wt a x) (bias x z) (bias z a) (bias a x) u by
    refine ⟨g.1,g.2.1,hΛ,?_⟩
    intro u hu hu1
    rcases hu.eq_or_lt with e | e
    · have hs := (bias_range x z (ha.trans_le hax) (ha.trans haz) (hxz.trans_lt hz) hz).1
      have ht := (bias_range z a (ha.trans haz) ha hz (haz.trans hz)).1
      have hv := (bias_range a x ha (ha.trans_le hax) (haz.trans hz) (hxz.trans_lt hz)).1
      rw [← e]
      simp only [q,Q,K,zero_mul,sub_zero,div_one]
      exact sub_le_self _ (by positivity)
    · exact g.2.2 u e hu1
  unfold q Λ
  obtain ⟨b,c,hb,hbc,hc,rfl,rfl⟩ := coordinates a x z ha.le hax hxz hz
  have ha1 : a < 1 := haz.trans hz
  have hc0 : 0 < c := by
    by_contra! hn
    have he : c = 0 := le_antisymm hn (hb.trans hbc)
    simp [he] at haz
  have hh : 0 < 1-b*c := by nlinarith
  have hD : (c-b)^2 < (1-b*c)^2 := by
    have h : c-b < 1-b*c := by nlinarith
    nlinarith
  let m := 1+a*b
  let n := 1+a*c
  let A := (1-a^2)/(2*(m*n))
  have hm : 0 < m := by unfold m; positivity
  have hn : 0 < n := by unfold n; positivity
  have hA : 0 < A := div_pos (by nlinarith) (by positivity)
  have hm1 : 1 ≤ m := by unfold m; nlinarith
  have hn1 : 1 ≤ n := by unfold n; nlinarith
  have hL : m+n ≤ 2*(m*n) := by nlinarith
  have hpD : 0 < b*c+(c-b)^2 := by nlinarith [sq_nonneg b]
  let h := 1-b*c
  let P := (m+n)*(b*c)+(c-b)^2*(((3-h)*(m*n)+(1+h)*(m+n))/(m*n+h*(m+n)))
  let F := fun (u : ℝ) =>
    let Z := 1-u*(b*c)
    let y := u*(c-b)^2
    (m+n)*(b*c)/Z + (c-b)^2*((1+(m+n-1)*(u*(b*c)))/(Z*(Z^2-y)) + h/(h^2-y))
  have hs := scaled_limit P (m+n) F (add_pos hm hn) (fun g hg hgT u hu hu1 =>
    reduced_kernel (b*c) ((c-b)^2) (m+n) (m*n) g u (by positivity) (by linarith)
      (sq_nonneg _) hD (by linarith) hL hg hgT hu hu1 hpD)
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := coordEdges a b c ha.le ha1 hb hbc hc
  unfold wt bias
  rw [e1,e2,e3,e4,e5,e6,coordQ a b c A hA hm hn hh,← mul_add]
  refine ⟨mul_pos hA hs.1,mul_lt_mul_of_pos_left hs.2.1 hA,?_⟩
  intro u hu hu1
  rw [coordK a b c A u hA hm hn hh hu.le hu1 hb hbc hc]
  change A*P/(1-u*(A*P/(A*(m+n)))) ≤ A*F u
  rw [mul_div_mul_left _ _ hA.ne', mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hs.2.2 u hu hu1) hA.le

/-- The comparison integrates on the closed unit interval with no singular endpoint.
The left hand side is Lambda times H(q/Lambda). -/
theorem scaled_entropy_of_kernel (s t v x y z q Λ : ℝ) (hq : 0 < q) (hqΛ : q < Λ)
    (hx : x^2 < 1) (hy : y^2 < 1) (hz : z^2 < 1)
    (hk : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → q/(1-u*(q/Λ)) ≤ K s t v x y z u) :
    Λ * (√(q/Λ) * artanh (√(q/Λ))) ≤
      s*(x*artanh x)+t*(y*artanh y)+v*(z*artanh z) := by
  have hΛ := hq.trans hqΛ
  have hq' := div_pos hq hΛ
  have hq2 : (√(q/Λ))^2 < 1 := by
    rw [sq_sqrt hq'.le]
    exact (div_lt_one hΛ).mpr hqΛ
  rw [← integral_kernel _ hq2, ← intervalIntegral.integral_const_mul,
    ← weighted_integral s t v x y z hx hy hz]
  have lhs := continuousOn_const (c := Λ) |>.mul (continuous_kernel hq2)
  have rhs : ContinuousOn (fun r => s*integrand x r+t*integrand y r+v*integrand z r) (Icc 0 1) :=
    ((continuousOn_const.mul (continuous_kernel hx)).add
      (continuousOn_const.mul (continuous_kernel hy))).add
      (continuousOn_const.mul (continuous_kernel hz))
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact lhs)
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact rhs)
  intro r hr
  simp only [integrand, sq_sqrt hq'.le]
  rw [← mul_div_assoc Λ, mul_div_cancel₀ q hΛ.ne']
  exact hk (r^2) (sq_nonneg r) (by nlinarith [hr.1,hr.2])

/-- The weak inverse comparison also covers equality on two-value families. -/
theorem scaled_inverse_comparison (q Λ g : ℝ) (hq : 0 < q) (hqΛ : q < Λ) (hg : 0 < g)
    (hs : Λ*(√(q/Λ)*artanh (√(q/Λ))) ≤ Λ*(g*tanh g)) :
    q ≤ Λ*(tanh g)^2 := by
  have hΛ := hq.trans hqΛ
  have hgt : 0 < tanh g := by
    by_contra! hn
    have hw := artanh_nonpos hn
    rw [artanh_tanh] at hw
    exact hg.not_ge hw
  have hp := sqrt_pos.mpr (div_pos hq hΛ)
  have hlt : √(q/Λ) < 1 := by
    have hj : (√(q/Λ))^2 < 1 := by
      rw [sq_sqrt (div_pos hq hΛ).le]
      exact (div_lt_one hΛ).mpr hqΛ
    nlinarith
  have key : √(q/Λ) ≤ tanh g := by
    by_contra! hn
    have hle := artanh_le_artanh (neg_one_lt_tanh g) hlt hn.le
    rw [artanh_tanh] at hle
    have h := (mul_lt_mul_of_pos_right hn hg).trans_le (mul_le_mul_of_nonneg_left hle hp.le)
    exact hs.not_gt (mul_lt_mul_of_pos_left ((mul_comm g _).trans_lt h) hΛ)
  have hb := (sq_le_sq₀ hp.le hgt.le).mpr key
  rw [sq_sqrt (div_pos hq hΛ).le,div_le_iff₀ hΛ,mul_comm] at hb
  exact hb

/-- Zero-sum edge currents, with the polarizations in ascending order. -/
theorem scaled_site_floor (a x z i j k g : ℝ) (ha : 0 < a) (hax : a ≤ x) (hxz : x ≤ z)
    (hz : z < 1) (hcycle : i+j+k=0) (hg : 0 < g) :
    let s := wt x z
    let t := wt z a
    let v := wt a x
    let d := bias x z
    let e := bias z a
    let f := bias a x
    let M := (s*d*i+t*e*j+v*f*k)/2
    let E := (s*i^2+t*j^2+v*k^2)/2
    let Λ := t+v
    M ≠ 0 →
    (s*(d*artanh d)+t*(e*artanh e)+v*(f*artanh f))/Λ = g*tanh g →
    2/(Λ*(tanh g)^2)-1 ≤ (E-M^2)/M^2 := by
  intro s t v d e f M E Λ hm he
  have haz : a < z := by
    by_contra! hn
    have h1 := le_antisymm hax (hxz.trans hn)
    have h2 := le_antisymm hxz (hn.trans hax)
    apply hm
    simp [M,d,e,f,bias,h1,h2]
  obtain ⟨hs,hd⟩ := bias_range x z (ha.trans_le hax) (ha.trans haz) (hxz.trans_lt hz) hz
  obtain ⟨ht,hej⟩ := bias_range z a (ha.trans haz) ha hz (haz.trans hz)
  obtain ⟨hv,hf⟩ := bias_range a x ha (ha.trans_le hax) (haz.trans hz) (hxz.trans_lt hz)
  obtain ⟨hq,hqΛ,_,hk⟩ := scaled_sorted_kernel a x z ha hax hxz hz haz
  let q := Q s t v d e f
  have hΛ : 0 < Λ := add_pos ht hv
  have hS := scaled_entropy_of_kernel s t v d e f q Λ hq hqΛ hd hej hf hk
  rw [(div_eq_iff hΛ.ne').mp he, mul_comm (g*tanh g)] at hS
  have hT := scaled_inverse_comparison q Λ g hq hqΛ hg hS
  have hcs : (2*M)^2 ≤ (2*E)*q := by
    unfold M E
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact weighted_cs s t v d e f i j k hs ht hv hcycle
  have hm2 := sq_pos_of_ne_zero hm
  have h : 2/q ≤ E/M^2 := by
    rw [div_le_div_iff₀ hq hm2]
    linarith only [hcs]
  rw [sub_div,div_self hm2.ne']
  exact sub_le_sub ((div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    hq hT).trans h) le_rfl

theorem ordered_pol (q r : ℝ) (hq : 1 < q) (hqr : q ≤ r) : pol q ≤ pol r := by
  unfold pol
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem pol_eq_tanh_log (q : ℝ) (hq : 1 < q) : pol q = tanh (log q / 2) := by
  obtain ⟨hp,hp1⟩ := pol_bounds q hq
  have h : log q = 2 * artanh (pol q) := log_eq_two_mul_artanh (by linarith)
  rw [h, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    tanh_artanh (show pol q ∈ Ioo (-1:ℝ) 1 from ⟨by linarith, hp1⟩)]

theorem thermal_lambda_bounds (q r s : ℝ) (hq : 1 < q) (hqr : q ≤ r) (hrs : r ≤ s) :
    let Λ := wt (pol s) (pol q) + wt (pol q) (pol r)
    0 < Λ ∧ Λ ≤ 1-(pol q)^2 := by
  have hr := hq.trans_le hqr
  have hs := hr.trans_le hrs
  obtain ⟨ha,ha1⟩ := pol_bounds q hq
  obtain ⟨hx,hx1⟩ := pol_bounds r hr
  obtain ⟨hz,hz1⟩ := pol_bounds s hs
  constructor
  · exact add_pos (bias_range _ _ hz ha hz1 ha1).1 (bias_range _ _ ha hx ha1 hx1).1
  · dsimp only [wt]
    nlinarith only [mul_le_mul_of_nonneg_left (ordered_pol q r hq hqr) ha.le,
      mul_le_mul_of_nonneg_left (ordered_pol q s hq (hqr.trans hrs)) ha.le]

/-- Ordered thermal parameters, arbitrary real site potentials. Existence and
uniqueness of g follow from floor_parameter evaluated at S/Lambda. -/
theorem scaled_thermal_floor (q r s i j k g : ℝ) (hq : 1 < q) (hqr : q ≤ r) (hrs : r ≤ s)
    (hm : thermalMean q r s i j k ≠ 0) (hg : 0 < g) :
    let Λ := wt (pol s) (pol q) + wt (pol q) (pol r)
    thermalEntropy q r s / Λ = g * tanh g →
    2/(Λ*(tanh g)^2)-1 ≤ (thermalSecond q r s i j k - (thermalMean q r s i j k)^2)/
      (thermalMean q r s i j k)^2 := by
  intro Λ he
  have hr := hq.trans_le hqr
  have hs := hr.trans_le hrs
  obtain ⟨w1,m1,s1⟩ := thermal_edge r s hr hs
  obtain ⟨w2,m2,s2⟩ := thermal_edge s q hs hq
  obtain ⟨w3,m3,s3⟩ := thermal_edge q r hq hr
  have h := scaled_site_floor (pol q) (pol r) (pol s) (j-k) (k-i) (i-j) g
    (pol_bounds q hq).1 (ordered_pol q r hq hqr) (ordered_pol r s hr hrs) (pol_bounds s hs).2 (by ring) hg
  dsimp only at h
  unfold Λ at he ⊢
  rw [s1,s2,s3,m1,m2,m3,w1,w2,w3] at h
  rw [w2,w3] at he ⊢
  apply h hm
  rw [← he]
  unfold thermalEntropy
  ring

/-- Two equal larger thermal parameters and aligned site potentials attain the
scaled comparison. The two potential values are distinct. This is an equality for
site currents, with no assumption that the coefficients are work gaps. -/
theorem scaled_thermal_equality (q r i j : ℝ) (hq : 1 < q) (hqr : q < r) (hij : i ≠ j) :
    let Λ := wt (pol r) (pol q) + wt (pol q) (pol r)
    let g := (log r - log q) / 2
    thermalMean q r r i j j ≠ 0 ∧ 0 < g ∧ thermalEntropy q r r / Λ = g * tanh g ∧
      2/(Λ*(tanh g)^2)-1 = (thermalSecond q r r i j j - (thermalMean q r r i j j)^2)/
        (thermalMean q r r i j j)^2 := by
  intro Λ g
  have hr := hq.trans hqr
  have hq0 : 0 < q := by linarith
  have hg : 0 < g := half_pos (sub_pos.mpr (log_lt_log hq0 hqr))
  have hd : 0 < occ q-occ r := sub_pos.mpr
    (one_div_lt_one_div_of_lt (by linarith) (by linarith))
  let w := wt (pol r) (pol q)
  let d := bias (pol r) (pol q)
  obtain ⟨hw,hd2⟩ := bias_range (pol r) (pol q) (pol_bounds r hr).1 (pol_bounds q hq).1
    (pol_bounds r hr).2 (pol_bounds q hq).2
  have hw' : 0 < w := hw
  obtain ⟨hwj,hwδ,hws⟩ := thermal_edge r q hr hq
  change w*d = occ q-occ r at hwδ
  change w*(d*artanh d) = _ at hws
  rw [← mul_assoc,hwδ] at hws
  have he : artanh d = g := by
    apply mul_left_cancel₀ hd.ne'
    rw [hws]
    unfold g
    ring
  have ht : tanh g = d := by
    have hd1 : d^2 < 1 := hd2
    rw [← he,tanh_artanh (show d ∈ Ioo (-1:ℝ) 1 from ⟨by nlinarith, by nlinarith⟩)]
  have hd0 : 0 < d := pos_of_mul_pos_right (hd.trans_eq hwδ.symm) hw'.le
  have hΛ : Λ = 2*w := by unfold Λ w wt; ring
  have m : thermalMean q r r i j j = (occ q-occ r)*(j-i) := by unfold thermalMean; ring
  have E : thermalSecond q r r i j j = w*(j-i)^2 := by
    have hwj' : w = jumpWeight r q := hwj
    rw [hwj']
    unfold thermalSecond jumpWeight
    ring
  have S : thermalEntropy q r r = (occ q-occ r)*(log r-log q) := by
    unfold thermalEntropy
    ring
  have hji : j-i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
  rw [m,E,S,hΛ,ht,← hwδ]
  refine ⟨mul_ne_zero (mul_pos hw' hd0).ne' hji, hg, ?_, ?_⟩
  · unfold g
    field_simp
  · field_simp

end Tur
