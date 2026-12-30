module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

public section
namespace Tur

theorem site_cycle (a b c : ℝ) : (b-c)+(c-a)+(a-b) = 0 := by ring

theorem direction_pair (f g h a b c : ℝ) :
    let F := (b-a)*f+(c-b)*g+(a-c)*h
    let B := (c-a)*f+(a-b)*g+(b-c)*h
    let V := f*(1-f)*((b-a)^2+(c-a)^2)+g*(1-g)*((c-b)^2+(a-b)^2)
           + h*(1-h)*((a-c)^2+(b-c)^2)
    F+B = (h-g)*(b-c)+(f-h)*(c-a)+(g-f)*(a-b) ∧
    V+F^2+B^2 = (g+h-2*g*h)*(b-c)^2+(h+f-2*h*f)*(c-a)^2+(f+g-2*f*g)*(a-b)^2 := by
  constructor <;> ring

theorem projection_sq (s t v x y z : ℝ) (hs : 0 < s) (ht : 0 < t) (hv : 0 < v) :
    let l := (x+y+z)/(1/s+1/t+1/v)
    s*(x-l/s)^2+t*(y-l/t)^2+v*(z-l/v)^2 =
      s*x^2+t*y^2+v*z^2-(x+y+z)^2/(1/s+1/t+1/v) := by
  let w := 1/s+1/t+1/v
  have hw : 0 < w := by unfold w; positivity
  let l := (x+y+z)/w
  have key (d k : ℝ) (hd : 0 < d) :
      d*(k-l/d)^2 = d*k^2-2*l*k+l^2*(1/d) := by
    field_simp
    ring
  change s*(x-l/s)^2+t*(y-l/t)^2+v*(z-l/v)^2 =
      s*x^2+t*y^2+v*z^2-(x+y+z)^2/w
  rw [key s x hs,key t y ht,key v z hv]
  have he : l^2*w-2*l*(x+y+z) = -(x+y+z)^2/w := by
    unfold l
    field_simp
    ring
  unfold w at he ⊢
  rw [neg_div] at he
  rw [sub_eq_add_neg (s*x^2+t*y^2+v*z^2), ← he]
  ring

theorem weighted_cs (s t v x y z a b c : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hv : 0 < v) (habc : a+b+c = 0) :
    (s*x*a+t*y*b+v*z*c)^2 ≤
    (s*a^2+t*b^2+v*c^2)*(s*x^2+t*y^2+v*z^2-(x+y+z)^2/(1/s+1/t+1/v)) := by
  let l := (x+y+z)/(1/s+1/t+1/v)
  have h (A B C : ℝ) :
      (s*A*a+t*B*b+v*C*c)^2 ≤ (s*a^2+t*b^2+v*c^2)*(s*A^2+t*B^2+v*C^2) := by
    have h1 : 0 ≤ s*t*(A*b-B*a)^2+t*v*(B*c-C*b)^2+v*s*(C*a-A*c)^2 := by positivity
    linarith only [h1]
  have id (d k j : ℝ) (hd : 0 < d) : d*(k-l/d)*j = d*k*j-l*j := by
    field_simp
  have hp := h (x-l/s) (y-l/t) (z-l/v)
  have hsum : s*(x-l/s)*a+t*(y-l/t)*b+v*(z-l/v)*c = s*x*a+t*y*b+v*z*c := by
    rw [id s x a hs,id t y b ht,id v z c hv]
    linarith only [congrArg (fun u : ℝ => l*u) habc]
  rw [hsum] at hp
  rw [← projection_sq s t v x y z hs ht hv]
  exact hp

theorem floor_from_moments (M E q T : ℝ) (hm : M ≠ 0) (hq : 0 < q)
    (hcs : (2*M)^2 ≤ (2*E)*q) (hT : q < T^2) :
    2/T^2-1 < (E-M^2)/M^2 := by
  have hm2 := sq_pos_of_ne_zero hm
  have h : 2/q ≤ E/M^2 := by
    rw [div_le_div_iff₀ hq hm2]
    linarith
  rw [sub_div,div_self hm2.ne']
  have key : 2/T^2 < 2/q := div_lt_div_of_pos_left (by norm_num) hq hT
  linarith

end Tur
