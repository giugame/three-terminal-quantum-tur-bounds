module
public import Tur.Bridge
public import Tur.Coordinates
public import Tur.Kernel
public import Tur.Projection

public section
noncomputable section
namespace Tur

@[expose] def wt (x y : ℝ) := (1-x*y)/2
@[expose] def bias (x y : ℝ) := (x-y)/(1-x*y)

@[expose] def bound (s t v x y z : ℝ) : Prop :=
  let q := Q s t v x y z
  0 < q ∧ q < 1 ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → q/(1-u*q) < K s t v x y z u

@[expose] def siteBound (a x z : ℝ) : Prop :=
  bound (wt x z) (wt z a) (wt a x) (bias x z) (bias z a) (bias a x)

theorem sorted_kernel (a x z : ℝ) (ha : 0 < a) (hax : a ≤ x) (hxz : x ≤ z)
    (hz : z < 1) (haz : a < z) : siteBound a x z := by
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
  let g := (1-a^2)/(2*(m*n))
  have hm : 0 < m := by unfold m; positivity
  have hn : 0 < n := by unfold n; positivity
  have hg : 0 < g := div_pos (by nlinarith) (by positivity)
  have hm1 : 1 ≤ m := by unfold m; nlinarith
  have hn1 : 1 ≤ n := by unfold n; nlinarith
  have hL : m+n ≤ 2*(m*n) := by nlinarith
  have hgR : g*(m+n) < 1 := by
    unfold g
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith only [hL,mul_pos (sq_pos_of_pos ha) (add_pos hm hn)]
  have hpD : 0 < b*c+(c-b)^2 := by nlinarith [sq_nonneg b]
  have aux := fun (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) =>
    reduced_kernel (b*c) ((c-b)^2) (m+n) (m*n) g u (by positivity) (by linarith)
      (sq_nonneg _) hD (by linarith) hL hg hgR hu hu1 hpD
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := coordEdges a b c ha.le ha1 hb hbc hc
  unfold siteBound wt bias bound
  rw [e1,e2,e3,e4,e5,e6,coordQ a b c g hg hm hn hh]
  have ref := aux 1 zero_lt_one le_rfl
  refine ⟨ref.1,ref.2.1,?_⟩
  intro u hu hu1
  rw [coordK a b c g u hg hm hn hh hu.le hu1 hb hbc hc]
  exact (aux u hu hu1).2.2

theorem rotate_bound (a x z : ℝ) : siteBound a x z → siteBound z a x := by
  unfold siteBound bound
  have eq (s t v d e f : ℝ) : Q v s t f d e = Q s t v d e f := by unfold Q; ring
  have ek (s t v d e f u : ℝ) : K v s t f d e u = K s t v d e f u := by unfold K; ring
  intro h
  rw [eq]
  exact ⟨h.1,h.2.1,fun u hu hu1 => by rw [ek]; exact h.2.2 u hu hu1⟩

theorem swap_bound (a x z : ℝ) : siteBound a x z → siteBound a z x := by
  have sym (i j : ℝ) : wt i j = wt j i := by unfold wt; ring
  have neg (i j : ℝ) : bias i j = -bias j i := by unfold bias; ring
  have eq (s t v d e f : ℝ) : Q s v t (-d) (-f) (-e) = Q s t v d e f := by unfold Q; ring
  have ek (s t v d e f u : ℝ) : K s v t (-d) (-f) (-e) u = K s t v d e f u := by unfold K; ring
  unfold siteBound bound
  intro h
  rw [sym z x,sym x a,sym a z,neg z x,neg x a,neg a z,eq]
  exact ⟨h.1,h.2.1,fun u hu hu1 => by rw [ek]; exact h.2.2 u hu hu1⟩

theorem all_kernel (a x z : ℝ) (ha : 0 < a) (hx : 0 < x) (hz : 0 < z)
    (ha1 : a < 1) (hx1 : x < 1) (hz1 : z < 1)
    (hne : ¬ (a=x ∧ x=z)) : siteBound a x z := by
  rcases le_total a x with ax | xa
  · rcases le_total x z with xz | zx
    · exact sorted_kernel a x z ha ax xz hz1 (by by_contra! he; exact hne ⟨by linarith,by linarith⟩)
    rcases le_total a z with az | za
    · exact swap_bound _ _ _ (sorted_kernel a z x ha az zx hx1
        (by by_contra! he; exact hne ⟨by linarith,by linarith⟩))
    exact rotate_bound _ _ _ (rotate_bound _ _ _ (sorted_kernel z a x hz za ax hx1
      (by by_contra! he; exact hne ⟨by linarith,by linarith⟩)))
  rcases le_total a z with az | za
  · exact rotate_bound _ _ _ (swap_bound _ _ _ (sorted_kernel x a z hx xa az hz1
      (by by_contra! he; exact hne ⟨by linarith,by linarith⟩)))
  rcases le_total x z with xz | zx
  · exact rotate_bound _ _ _ (sorted_kernel x z a hx xz za ha1
      (by by_contra! he; exact hne ⟨by linarith,by linarith⟩))
  exact swap_bound _ _ _ (rotate_bound _ _ _ (sorted_kernel z x a hz zx xa ha1
     (by by_contra! he; exact hne ⟨by linarith,by linarith⟩)))

theorem bias_range (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hx1 : x < 1) (hy1 : y < 1) :
    0 < wt x y ∧ (bias x y)^2 < 1 := by
  have hd : 0 < 1-x*y := by nlinarith
  have h1 : x-y < 1-x*y := by nlinarith
  have h2 : y-x < 1-x*y := by nlinarith
  refine ⟨div_pos hd (by norm_num),?_⟩
  unfold bias
  rw [div_pow,div_lt_iff₀ (sq_pos_of_pos hd)]
  nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]

theorem three_terminal_floor (a x z i j k g : ℝ)
    (ha : 0 < a) (hx : 0 < x) (hz : 0 < z)
    (ha1 : a < 1) (hx1 : x < 1) (hz1 : z < 1)
    (hcycle : i+j+k=0) (hg : 0 < g) :
    let s := wt x z
    let t := wt z a
    let v := wt a x
    let d := bias x z
    let e := bias z a
    let f := bias a x
    let M := (s*d*i+t*e*j+v*f*k)/2
    let E := (s*i^2+t*j^2+v*k^2)/2
    M ≠ 0 →
    s*(d*Real.artanh d)+t*(e*Real.artanh e)+v*(f*Real.artanh f) = g*Real.tanh g →
    2/(Real.tanh g)^2-1 < (E-M^2)/M^2 := by
  intro s t v d e f M E hm he
  have hne : ¬ (a=x ∧ x=z) := by
    rintro ⟨h1,h2⟩
    apply hm
    simp [M,d,e,f,bias,h1,h2]
  obtain ⟨hs,hd⟩ := bias_range x z hx hz hx1 hz1
  obtain ⟨ht,hej⟩ := bias_range z a hz ha hz1 ha1
  obtain ⟨hv,hf⟩ := bias_range a x ha hx ha1 hx1
  have H := all_kernel a x z ha hx hz ha1 hx1 hz1 hne
  have hq : 0 < Q s t v d e f := H.1
  have hq1 : Q s t v d e f < 1 := H.2.1
  have hS := entropy_of_kernel s t v d e f _ hq hq1 hd hej hf H.2.2
  rw [he] at hS
  apply floor_from_moments M E _ _ hm hq _ (inverse_comparison _ g hq hq1 hg hS)
  unfold M E
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact weighted_cs s t v d e f i j k hs ht hv hcycle

end Tur
