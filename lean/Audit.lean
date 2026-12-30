import Lean
import Tur

set_option autoImplicit false

-- Fixed statements checked by Lean elaboration. These declarations are
-- independent of the theorem inventory walk and are never built at runtime.
namespace Tur

section
-- Bridge.lean
open Set MeasureTheory
example : ∀ (t r : ℝ) (_ht : t^2 < 1) (_hr : r ∈ Icc (0:ℝ) 1),
    0 < 1-r^2*t^2 := @Tur.kernel_den

example : ∀ {t : ℝ} (_ht : t^2 < 1),
    ContinuousOn (integrand t) (Icc 0 1) := @Tur.continuous_kernel

example : ∀ (t : ℝ) (_ht : t^2 < 1),
    (∫ r in (0:ℝ)..1, integrand t r) = t * Real.artanh t := @Tur.integral_kernel

example : ∀ (s t v x y z : ℝ)
    (_hx : x^2 < 1) (_hy : y^2 < 1) (_hz : z^2 < 1),
    (∫ r in (0:ℝ)..1, s*integrand x r+t*integrand y r+v*integrand z r) =
       s*(x*Real.artanh x)+t*(y*Real.artanh y)+v*(z*Real.artanh z) := @Tur.weighted_integral

example : ∀ (s t v x y z q : ℝ) (_hq : 0 < q) (_hq1 : q < 1)
    (_hx : x^2 < 1) (_hy : y^2 < 1) (_hz : z^2 < 1)
    (_hk : ∀ u : ℝ, 0 < u → u ≤ 1 → q/(1-u*q) <
      s*(x^2/(1-u*x^2))+t*(y^2/(1-u*y^2))+v*(z^2/(1-u*z^2))),
    Real.sqrt q * Real.artanh (Real.sqrt q) <
      s*(x*Real.artanh x)+t*(y*Real.artanh y)+v*(z*Real.artanh z) := @Tur.entropy_of_kernel

example : ∀ (q g : ℝ) (_hq : 0 < q) (_hq1 : q < 1) (_hg : 0 < g)
    (_hs : Real.sqrt q * Real.artanh (Real.sqrt q) < g * Real.tanh g),
    q < (Real.tanh g)^2 := @Tur.inverse_comparison

end

section
-- Channel.lean
open Real
example : channelPi = 487979352646/707622210955 ∧ (519/625:ℝ)^2 < channelPi := @Tur.channel_pi_value

example : 0 < log (1001/1000) ∧ log (1001/1000) < log 8/10 ∧ log 8/10 < log 14/11 := @Tur.channel_temperature_order

example : thermalEntropy (1001/1000) 8 14 < 2469/2500 := @Tur.channel_entropy_lt

example : (2469/2500:ℝ) < (519/625)*artanh (519/625) := @Tur.channel_pivot_gt

example : ∀ (g : ℝ) (_hg : 0 < g)
    (_hs : thermalEntropy (1001/1000) 8 14 = g*tanh g),
    2/channelPi-1 < 2/(tanh g)^2-1 := @Tur.channel_violation

end

section
-- Contrast.lean
open MeasureTheory Set
example : Real.log 2 < 7/10 := @Tur.log_two_upper

example : ∀ (g : ℝ),
    Real.tanh g ^ 2 ≤ g * Real.tanh g := @Tur.tanh_sq_le_entropy

example : ∀ (g v : ℝ) (_hg : 0 < g) (_hv : 0 < v+1)
    (_h : g * Real.tanh g * (v+1) < 2),
    v < 2 / Real.tanh g ^ 2 - 1 := @Tur.contrast_of_entropy

example : 0 < Real.log 2 / 3 ∧ Real.log 2 / 3 < Real.log 4 / 2 ∧
      Real.log 4 / 2 < Real.log 16 := @Tur.biased_temperature_order

example : ∀ (p : ℝ),
    biasedEntropy p = (174-32*p)/255 * Real.log 2 := @Tur.biased_entropy_formula

example : biasedMean 1 = -106/255 ∧ biasedSecond 1 = 66/85 ∧
      biasedEntropy 1 = 142/255 * Real.log 2 := @Tur.forward_moments

example : biasedMean (9/10) = -529/1275 ∧ biasedSecond (9/10) = 351/425 ∧
      biasedEntropy (9/10) = 242/425 * Real.log 2 := @Tur.biased_moments

example : ∀ (g : ℝ) (_hg : 0 < g)
    (_hs : g*Real.tanh g = biasedEntropy 1),
    biasedSecond 1 / biasedMean 1 ^ 2 - 1 < 2 / Real.tanh g ^ 2 - 1 := @Tur.forward_violation

example : ∀ (g : ℝ) (_hg : 0 < g)
    (_hs : g*Real.tanh g = biasedEntropy (9/10)),
    biasedSecond (9/10) / biasedMean (9/10) ^ 2 - 1 < 2 / Real.tanh g ^ 2 - 1 := @Tur.biased_violation

example : ∀ (g : ℝ),
    Real.tanh g ^ 2 + (Real.tanh g ^ 2)^2/3 ≤ g * Real.tanh g := @Tur.tanh_fourth_le_entropy

example : biasedMean (3/4) = -211/510 ∧ biasedSecond (3/4) = 9/10 ∧
      biasedEntropy (3/4) = 10/17 * Real.log 2 := @Tur.three_quarter_moments

example : ∀ (g : ℝ) (_hg : 0 < g)
    (_hs : g*Real.tanh g = biasedEntropy (3/4)),
    biasedSecond (3/4) / biasedMean (3/4) ^ 2 - 1 < 2 / Real.tanh g ^ 2 - 1 := @Tur.three_quarter_violation

example : 0 < Real.log (5/4) / 2 ∧ Real.log (5/4) / 2 < Real.log 31 / 9 ∧
    Real.log 31 / 9 < Real.log (3/2) ∧ Real.log (3/2) < Real.log 63 / 10 := @Tur.four_temperature_order

example : fourMean = 12223/1920 ∧ fourSecond = 6884803/92160 ∧
    fourSecond / fourMean^2 - 1 = 125990391/149401729 := @Tur.four_moments

example : ∀ (g : ℝ) (_hg : 0 < g),
    fourSecond / fourMean^2 - 1 < 2 / Real.tanh g ^ 2 - 1 := @Tur.four_violation

example : ∀ (s t z : ℝ),
    contrastMean3 (1/2) (1/2) ((1-z)/2) (s-t) t (-s) = z*s/2 ∧
    contrastMean3 (1/2) (1/2) ((1-z)/2) s (t-s) (-t) = z*t/2 ∧
    contrastSecond3 (1/2) (1/2) ((1-z)/2) (s-t) t (-s) =
      (s^2+t^2+(s-t)^2)/4 ∧
    contrastSecond3 (1/2) (1/2) ((1-z)/2) s (t-s) (-t) =
      (s^2+t^2+(s-t)^2)/4 := @Tur.biased_boundary_strokes

example : ∀ (p s t z : ℝ),
    let d := (2*p-1)/3
    (1+3*d^2)*z^2*((s^2+t^2+(s-t)^2)/4) -
      2*(p*(z*s/2)+(1-p)*(z*t/2))^2 =
      3*z^2/8*((s-t)-d*(s+t))^2 := @Tur.biased_boundary_square

example : ∀ (p z w : ℝ) (_hz : 0 < z) (_hw : w ≠ 0),
    let d := (2*p-1)/3
    let s := w*(1+d)
    let t := w*(1-d)
    ((s^2+t^2+(s-t)^2)/4)/(p*(z*s/2)+(1-p)*(z*t/2))^2 =
      2/(z^2*(1+(2*p-1)^2/3)) := @Tur.biased_boundary_value

example : ∀ (p z w : ℝ) (_hz : 0 < z) (_hw : w ≠ 0)
    (_hp : p ≠ 1/2),
    let d := (2*p-1)/3
    let s := w*(1+d)
    let t := w*(1-d)
    ((s^2+t^2+(s-t)^2)/4)/(p*(z*s/2)+(1-p)*(z*t/2))^2 - 1 < 2/z^2 - 1 := @Tur.biased_boundary_strict

end

section
-- Coordinates.lean
example : ∀ (a x z : ℝ) (_ha : 0 ≤ a) (_hax : a ≤ x) (_hxz : x ≤ z)
    (_hz : z < 1),
    ∃ b c : ℝ, 0 ≤ b ∧ b ≤ c ∧ c < 1 ∧ x = (a+b)/(1+a*b) ∧ z = (a+c)/(1+a*c) := @Tur.coordinates

example : ∀ (a b c : ℝ) (_ha : 0 ≤ a) (_ha1 : a < 1) (_hb : 0 ≤ b)
    (_hbc : b ≤ c) (_hc : c < 1),
    let x := (a+b)/(1+a*b)
    let z := (a+c)/(1+a*c)
    let h := 1-b*c
    let g := (1-a^2)/(2*((1+a*b)*(1+a*c)))
    (x-z)/(1-x*z)=(b-c)/h ∧ (z-a)/(1-z*a)=c ∧ (a-x)/(1-a*x) = -b ∧
    (1-x*z)/2=g*h ∧ (1-z*a)/2=g*(1+a*b) ∧ (1-a*x)/2=g*(1+a*c) := @Tur.coordEdges

example : ∀ (a b c g : ℝ) (_hg : 0 < g) (_hm : 0 < 1+a*b) (_hn : 0 < 1+a*c)
    (_hh : 0 < 1-b*c),
    let h := 1-b*c
    let m := 1+a*b
    let n := 1+a*c
    let R := m+n
    let L := m*n
    Q (g*h) (g*m) (g*n) ((b-c)/h) c (-b) =
      g*(R*(b*c)+(c-b)^2*(((3-h)*L+(1+h)*R)/(L+h*R))) := @Tur.coordQ

example : ∀ (a b c g u : ℝ) (_hg : 0 < g) (_hm : 0 < 1+a*b) (_hn : 0 < 1+a*c)
    (_hh : 0 < 1-b*c) (_hu : 0 ≤ u) (_hu1 : u ≤ 1) (_hb : 0 ≤ b) (_hbc : b ≤ c)
    (_hc : c < 1),
    let h := 1-b*c
    let m := 1+a*b
    let n := 1+a*c
    let R := m+n
    let Z := 1-u*(b*c)
    let y := u*(c-b)^2
    K (g*h) (g*m) (g*n) ((b-c)/h) c (-b) u =
      g*(R*(b*c)/Z + (c-b)^2*((1+(R-1)*(u*(b*c)))/(Z*(Z^2-y)) + h/(h^2-y))) := @Tur.coordK

end

section
-- Cycles.lean
open Finset
example : ∀ {n k : ℕ} (v : Fin n → ℝ) (_hk : 0 < k)
    (_hzero : ∑ i, v i = 0) (_hhalf : ∀ i, v i < 1/2)
    (_hcount : (univ.filter fun i => 0 < v i).card ≤ k),
    ∑ i, |v i| < (k : ℝ) := @Tur.variation_one_side

example : ∀ {n : ℕ} (_hn : 2 ≤ n)
    (π : Equiv.Perm (Fin n)) (f : Fin n → ℝ)
    (_hf : ∀ i, 0 < f i ∧ f i < 1/2),
    ∑ i, |f i - f (π i)| < ((n/2 : ℕ) : ℝ) := @Tur.permutation_variation

example : ∀ (x y : ℝ)
    (_hx : 0 < x ∧ x < 1/2) (_hy : 0 < y ∧ y < 1/2),
    (x-y)^2 / (x*(1-x)+y*(1-y)) ≤ 2*|x-y| := @Tur.bernoulli_edge_ratio

example : ∀ {n : ℕ} (d v a : Fin n → ℝ)
    (_ha : ∀ i, 0 < a i),
    (∑ i, d i * v i)^2 ≤ (∑ i, (d i)^2 * a i) * ∑ i, (v i)^2 / a i := @Tur.cycle_signal_bound

example : ∀ {n : ℕ} (π : Equiv.Perm (Fin n)) (f E : Fin n → ℝ),
    let M := (permMean π f E + permMean π.symm f E)/2
    let M₂ := (permSecond π f E + permSecond π.symm f E)/2
    let d := fun i => E (π i)-E i
    let V := fun i => f i*(1-f i)
    (∑ i, d i*(f i-f (π i))) = 2*M ∧
    (∑ i, (d i)^2*(V i+V (π i))) + (permMean π f E - permMean π.symm f E)^2/2 =
      2*(M₂-M^2) := @Tur.permutation_moments

example : ∀ {n : ℕ} (_hn : 2 ≤ n)
    (π : Equiv.Perm (Fin n)) (f E : Fin n → ℝ)
    (_hf : ∀ i, 0 < f i ∧ f i < 1/2)
    (_hm : (permMean π f E + permMean π.symm f E)/2 ≠ 0),
    let M := (permMean π f E + permMean π.symm f E)/2
    let M₂ := (permSecond π f E + permSecond π.symm f E)/2
    1 / ((n/2 : ℕ) : ℝ) < (M₂ - M^2) / M^2 := @Tur.fair_permutation_floor

end

section
-- Endpoint.lean
example : ∀ (h Z : ℝ) (_hh : 0 < h) (_hh1 : h ≤ 1) (_hz : 0 < Z),
    0 ≤ (1+2*h)*(Z^3+2*h) - 3*h*(2+h)*Z := @Tur.endpointCubic

example : ∀ (h Z : ℝ) (_hh : 0 < h) (_hh1 : h ≤ 1) (_hz : 0 < Z),
    0 ≤ endpointPoly h Z 0 := @Tur.endpointLeft

example : ∀ (h u : ℝ) (_hh : 0 < h) (_hh1 : h ≤ 1)
    (_hu : 0 ≤ u) (_hu1 : u ≤ 1),
    0 ≤ endpointPoly h (1-u*(1-h)) (u*h^2) := @Tur.endpointRight

example : ∀ (h u y : ℝ) (_hh : 0 < h) (_hh1 : h ≤ 1)
    (_hu : 0 ≤ u) (_hu1 : u ≤ 1) (_hy : 0 ≤ y) (_hyl : y ≤ u*h^2),
    0 ≤ endpointPoly h (1-u*(1-h)) y := @Tur.endpointNonneg

example : ∀ (h u y : ℝ) (_hh : 0 < h) (_hh1 : h ≤ 1)
    (_hu : 0 ≤ u) (_hu1 : u ≤ 1) (_hy : 0 ≤ y) (_hyl : y ≤ u*h^2)
    (_hy2 : y < h^2),
    let Z := 1-u*(1-h)
    let α := (5+h)/(2*(1+2*h))
    0 < Z-α*y ∧ 0 < Z^2-y ∧ 0 < h^2-y := @Tur.endpointDenomsClosed

example : ∀ (h u y : ℝ) (_hh : 0 < h) (_hh1 : h ≤ 1) (_hu : 0 ≤ u)
    (_hu1 : u ≤ 1) (_hy : 0 ≤ y) (_hyl : y ≤ u*h^2) (_hy2 : y < h^2),
    let Z := 1-u*(1-h)
    let α := (5+h)/(2*(1+2*h))
    2*α/(Z-α*y) ≤ (2-Z)/(Z^2-y)+Z*h/(h^2-y) := @Tur.endpointClosed

example : ∀ (h u y : ℝ) (_hh : 0 < h) (_hh1 : h ≤ 1)
    (_hu : 0 ≤ u) (_hu1 : u < 1) (_hy : 0 ≤ y) (_hyl : y ≤ u*h^2),
    let Z := 1-u*(1-h)
    let α := (5+h)/(2*(1+2*h))
    0 < Z-α*y ∧ 0 < Z^2-y ∧ 0 < h^2-y := @Tur.endpointDenoms

example : ∀ (h u y : ℝ) (_hh : 0 < h) (_hh1 : h ≤ 1) (_hu : 0 ≤ u)
    (_hu1 : u < 1) (_hy : 0 ≤ y) (_hyl : y ≤ u*h^2),
    let Z := 1-u*(1-h)
    let α := (5+h)/(2*(1+2*h))
    2*α/(Z-α*y) ≤ (2-Z)/(Z^2-y)+Z*h/(h^2-y) := @Tur.endpoint

end

section
-- Floor.lean
example : ∀ (a x z : ℝ) (_ha : 0 < a) (_hax : a ≤ x) (_hxz : x ≤ z)
    (_hz : z < 1) (_haz : a < z),
    siteBound a x z := @Tur.sorted_kernel

example : ∀ (a x z : ℝ),
    siteBound a x z → siteBound z a x := @Tur.rotate_bound

example : ∀ (a x z : ℝ),
    siteBound a x z → siteBound a z x := @Tur.swap_bound

example : ∀ (a x z : ℝ) (_ha : 0 < a) (_hx : 0 < x) (_hz : 0 < z)
    (_ha1 : a < 1) (_hx1 : x < 1) (_hz1 : z < 1)
    (_hne : ¬ (a=x ∧ x=z)),
    siteBound a x z := @Tur.all_kernel

example : ∀ (x y : ℝ) (_hx : 0 < x) (_hy : 0 < y) (_hx1 : x < 1) (_hy1 : y < 1),
    0 < wt x y ∧ (bias x y)^2 < 1 := @Tur.bias_range

example : ∀ (a x z i j k g : ℝ)
    (_ha : 0 < a) (_hx : 0 < x) (_hz : 0 < z)
    (_ha1 : a < 1) (_hx1 : x < 1) (_hz1 : z < 1)
    (_hcycle : i+j+k=0) (_hg : 0 < g),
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
    2/(Real.tanh g)^2-1 < (E-M^2)/M^2 := @Tur.three_terminal_floor

end

section
-- Kernel.lean
example : ∀ (h R L : ℝ) (_hh : 0 < h) (_hh1 : h ≤ 1)
    (_hR : 2 ≤ R) (_hL : R ≤ 2*L),
    let β := ((3-h)*L+(1+h)*R)/(L+h*R)
    0 < β ∧ β ≤ 2*((5+h)/(2*(1+2*h))) := @Tur.beta_bound

example : ∀ (p D R L g u : ℝ) (_hp : 0 ≤ p) (_hp1 : p < 1)
    (_hD : 0 ≤ D) (_hD1 : D < (1-p)^2) (_hR : 2 ≤ R) (_hL : R ≤ 2*L)
    (_hg : 0 < g) (_hgR : g*R < 1) (_hu : 0 < u) (_hu1 : u ≤ 1)
    (_hne : 0 < p+D),
    let h := 1-p
    let Z := 1-u*p
    let y := u*D
    let β := ((3-h)*L+(1+h)*R)/(L+h*R)
    let q := g*(R*p+D*β)
    0 < q ∧ q < 1 ∧ q/(1-u*q) <
      g*(R*p/Z + D*((1+(R-1)*(u*p))/(Z*(Z^2-y)) + h/(h^2-y))) := @Tur.reduced_kernel

end

section
-- Padding.lean
example : 0 < Real.log (5/4) / 2 ∧ Real.log (5/4) / 2 < Real.log 31 / 9 ∧
    Real.log 31 / 9 < Real.log (3/2) ∧ Real.log (3/2) < Real.log 63 / 10 ∧
    Real.log 63 / 10 < Real.log 64 / 10 := @Tur.five_temperature_order

example : fiveMean = 158923/24960 ∧ fiveSecond = 447540547/5990400 ∧
    fiveSecond - fiveMean^2 = 21287696959/623001600 ∧
    fiveSecond / fiveMean^2 - 1 = 21287696959/25256519929 := @Tur.five_moments

example : ∀ (g : ℝ) (_hg : 0 < g),
    fiveSecond / fiveMean^2 - 1 < 2 / Real.tanh g ^ 2 - 1 := @Tur.five_violation

end

section
-- Paths.lean
open Real
example : ∀ (x : ℝ) (a : Bool),
    0 < gibbsBit x a := @Tur.gibbs_bit_pos

example : ∀ (x y z : ℝ) (a b c : Bool),
    0 < pathMass x y z a b c := @Tur.path_mass_pos

example : ∀ (x y z : ℝ),
    pathExpectation x y z (fun _ _ _ _ => 1) = 1 := @Tur.path_normalized

example : ∀ (d a b c : Bool),
    let m := pathShift d a b c
    pathShift (!d) m.1 m.2.1 m.2.2 = (a,b,c) := @Tur.path_inverse

example : ∀ (d a b c : Bool),
    pathCurrent 1 1 1 d a b c = 0 := @Tur.path_excitation

example : ∀ (i j k : ℝ) (d a b c : Bool),
    let m := pathShift d a b c
    pathCurrent i j k d a b c + (i*(bitValue a - bitValue m.1) +
      j*(bitValue b - bitValue m.2.1) + k*(bitValue c - bitValue m.2.2)) = 0 := @Tur.path_first_law

example : ∀ (x : ℝ) (a : Bool),
    log (gibbsBit x a) = (1 - bitValue a)*x - log (1 + exp x) := @Tur.gibbs_bit_log

example : ∀ (x y z : ℝ) (a b c : Bool),
    log (pathMass x y z a b c) =
      (1-bitValue a)*x + (1-bitValue b)*y + (1-bitValue c)*z -
      (log (1+exp x) + log (1+exp y) + log (1+exp z) + log 2) := @Tur.path_mass_log

example : ∀ (x y z : ℝ) (d a b c : Bool),
    let m := pathShift d a b c
    log (pathMass x y z a b c / pathMass x y z m.1 m.2.1 m.2.2) =
      pathCurrent x y z d a b c := @Tur.path_log_ratio

example : ∀ (x y z i j k : ℝ),
    pathMean x y z i j k = thermalMean (exp x) (exp y) (exp z) i j k := @Tur.path_mean_eq

example : ∀ (x y z i j k : ℝ),
    pathSecond x y z i j k = thermalSecond (exp x) (exp y) (exp z) i j k := @Tur.path_second_eq

example : ∀ (x y z : ℝ),
    pathEntropy x y z = thermalEntropy (exp x) (exp y) (exp z) := @Tur.path_entropy_eq

example : ∀ (x y z i j k : ℝ) (_hx : 0 < x) (_hy : 0 < y) (_hz : 0 < z)
    (_hm : pathMean x y z i j k ≠ 0),
    0 < pathEntropy x y z ∧
    (∃! g : ℝ, 0 < g ∧ pathEntropy x y z = g*tanh g) ∧
    (∀ g : ℝ, 0 < g → pathEntropy x y z = g*tanh g →
      2/(tanh g)^2-1 < (pathSecond x y z i j k-(pathMean x y z i j k)^2) /
        (pathMean x y z i j k)^2) := @Tur.path_floor

example : ∀ (x y z : ℝ),
    pathExpectation x y z (fun d a b c =>
      let m := pathShift d a b c
      log (pathMass x y z a b c / pathMass x y z m.1 m.2.1 m.2.2)) =
      pathEntropy x y z := @Tur.path_expected_log

end

section
-- Projection.lean
example : ∀ (a b c : ℝ),
    (b-c)+(c-a)+(a-b) = 0 := @Tur.site_cycle

example : ∀ (f g h a b c : ℝ),
    let F := (b-a)*f+(c-b)*g+(a-c)*h
    let B := (c-a)*f+(a-b)*g+(b-c)*h
    let V := f*(1-f)*((b-a)^2+(c-a)^2)+g*(1-g)*((c-b)^2+(a-b)^2)
           + h*(1-h)*((a-c)^2+(b-c)^2)
    F+B = (h-g)*(b-c)+(f-h)*(c-a)+(g-f)*(a-b) ∧
    V+F^2+B^2 = (g+h-2*g*h)*(b-c)^2+(h+f-2*h*f)*(c-a)^2+(f+g-2*f*g)*(a-b)^2 := @Tur.direction_pair

example : ∀ (s t v x y z : ℝ) (_hs : 0 < s) (_ht : 0 < t) (_hv : 0 < v),
    let l := (x+y+z)/(1/s+1/t+1/v)
    s*(x-l/s)^2+t*(y-l/t)^2+v*(z-l/v)^2 =
      s*x^2+t*y^2+v*z^2-(x+y+z)^2/(1/s+1/t+1/v) := @Tur.projection_sq

example : ∀ (s t v x y z a b c : ℝ)
    (_hs : 0 < s) (_ht : 0 < t) (_hv : 0 < v) (_habc : a+b+c = 0),
    (s*x*a+t*y*b+v*z*c)^2 ≤
    (s*a^2+t*b^2+v*c^2)*(s*x^2+t*y^2+v*z^2-(x+y+z)^2/(1/s+1/t+1/v)) := @Tur.weighted_cs

example : ∀ (M E q T : ℝ) (_hm : M ≠ 0) (_hq : 0 < q)
    (_hcs : (2*M)^2 ≤ (2*E)*q) (_hT : q < T^2),
    2/T^2-1 < (E-M^2)/M^2 := @Tur.floor_from_moments

end

section
-- Scaled.lean
open Set Filter Topology MeasureTheory Real
example : ∀ (P T : ℝ) (F : ℝ → ℝ) (_hT : 0 < T)
    (_hk : ∀ A : ℝ, 0 < A → A*T < 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
       0 < A*P ∧ A*P < 1 ∧ A*P/(1-u*(A*P)) < A*F u),
    0 < P ∧ P < T ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → P/(1-u*(P/T)) ≤ F u := @Tur.scaled_limit

example : ∀ (a x z : ℝ) (_ha : 0 < a) (_hax : a ≤ x) (_hxz : x ≤ z)
    (_hz : z < 1) (_haz : a < z),
    let Λ := wt z a + wt a x
    let q := Q (wt x z) (wt z a) (wt a x) (bias x z) (bias z a) (bias a x)
    0 < q ∧ q < Λ ∧ Λ ≤ 1-a^2 ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      q/(1-u*(q/Λ)) ≤ K (wt x z) (wt z a) (wt a x) (bias x z) (bias z a) (bias a x) u := @Tur.scaled_sorted_kernel

example : ∀ (s t v x y z q Λ : ℝ) (_hq : 0 < q) (_hqΛ : q < Λ)
    (_hx : x^2 < 1) (_hy : y^2 < 1) (_hz : z^2 < 1)
    (_hk : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → q/(1-u*(q/Λ)) ≤ K s t v x y z u),
    Λ * (√(q/Λ) * artanh (√(q/Λ))) ≤
      s*(x*artanh x)+t*(y*artanh y)+v*(z*artanh z) := @Tur.scaled_entropy_of_kernel

example : ∀ (q Λ g : ℝ) (_hq : 0 < q) (_hqΛ : q < Λ) (_hg : 0 < g)
    (_hs : Λ*(√(q/Λ)*artanh (√(q/Λ))) ≤ Λ*(g*tanh g)),
    q ≤ Λ*(tanh g)^2 := @Tur.scaled_inverse_comparison

example : ∀ (a x z i j k g : ℝ) (_ha : 0 < a) (_hax : a ≤ x) (_hxz : x ≤ z)
    (_hz : z < 1) (_hcycle : i+j+k=0) (_hg : 0 < g),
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
    2/(Λ*(tanh g)^2)-1 ≤ (E-M^2)/M^2 := @Tur.scaled_site_floor

example : ∀ (q r : ℝ) (_hq : 1 < q) (_hqr : q ≤ r),
    pol q ≤ pol r := @Tur.ordered_pol

example : ∀ (q : ℝ) (_hq : 1 < q),
    pol q = tanh (log q / 2) := @Tur.pol_eq_tanh_log

example : ∀ (q r s : ℝ) (_hq : 1 < q) (_hqr : q ≤ r) (_hrs : r ≤ s),
    let Λ := wt (pol s) (pol q) + wt (pol q) (pol r)
    0 < Λ ∧ Λ ≤ 1-(pol q)^2 := @Tur.thermal_lambda_bounds

example : ∀ (q r s i j k g : ℝ) (_hq : 1 < q) (_hqr : q ≤ r) (_hrs : r ≤ s)
    (_hm : thermalMean q r s i j k ≠ 0) (_hg : 0 < g),
    let Λ := wt (pol s) (pol q) + wt (pol q) (pol r)
    thermalEntropy q r s / Λ = g * tanh g →
    2/(Λ*(tanh g)^2)-1 ≤ (thermalSecond q r s i j k - (thermalMean q r s i j k)^2)/
      (thermalMean q r s i j k)^2 := @Tur.scaled_thermal_floor

example : ∀ (q r i j : ℝ) (_hq : 1 < q) (_hqr : q < r) (_hij : i ≠ j),
    let Λ := wt (pol r) (pol q) + wt (pol q) (pol r)
    let g := (log r - log q) / 2
    thermalMean q r r i j j ≠ 0 ∧ 0 < g ∧ thermalEntropy q r r / Λ = g * tanh g ∧
      2/(Λ*(tanh g)^2)-1 = (thermalSecond q r r i j j - (thermalMean q r r i j j)^2)/
        (thermalMean q r r i j j)^2 := @Tur.scaled_thermal_equality

end

section
-- Separation.lean
open Real Set MeasureTheory
example : ∀ {t : ℝ} (d : ℝ) (_ht : t^2 < 1),
    ContinuousOn (gapIntegrand t d) (Icc 0 1) := @Tur.gap_cont

example : ∀ (s t d : ℝ) (_h : s^2 ≤ t^2) (_ht : t^2 < 1),
    (∫ r in (0:ℝ)..1, gapIntegrand s d r) ≤ ∫ r in (0:ℝ)..1, gapIntegrand t d r := @Tur.gap_mono_integral

example : ∀ (t d : ℝ) (_ht : 0 < t) (_ht1 : t^2 < 1) (_hp : 0 < t*artanh t),
    (∫ r in (0:ℝ)..1, gapIntegrand t d r) =
      (1-d*t^2)*(gapOffset t-d)*(t*artanh t)/t^2 := @Tur.gap_integral

example : ∀ (d : ℝ),
    (∫ r in (0:ℝ)..1, gapIntegrand 0 d r) = 1/3-d := @Tur.gap_zero_integral

example : ∀ (s t : ℝ) (_hs : 0 < s) (_hst : s ≤ t) (_ht : t^2 < 1)
    (_hsa : 0 < s*artanh s) (_hta : 0 < t*artanh t),
    1/3 ≤ gapOffset t ∧ gapOffset s ≤ gapOffset t := @Tur.gap_offset_compare

example : ∀ (g : ℝ) (_hg : 0 < g),
    0 < tanh g := @Tur.gap_tanh_pos

example : ∀ (S L g h : ℝ) (_hs : 0 < S) (_hl : 0 < L) (_hl1 : L ≤ 1)
    (_hg : 0 < g) (_hh : 0 < h) (_he : S = g*tanh g) (_he' : S/L = h*tanh h),
    2/3*(1/L-1) ≤ (2/(L*(tanh h)^2)-1) - (2/(tanh g)^2-1) := @Tur.gap_curve

example : ∀ (x L : ℝ) (_hl : 0 < L) (_ha : L ≤ 1-(tanh (x/2))^2),
    2/3*(sinh (x/2))^2 ≤ 2/3*(1/L-1) := @Tur.gap_sinh

example : ∀ (x y z i j k g : ℝ) (_hx : 0 < x) (_hxy : x ≤ y) (_hyz : y ≤ z)
    (_hm : pathMean x y z i j k ≠ 0) (_hg : 0 < g) (_he : pathEntropy x y z = g*tanh g),
    let L := wt (pol (exp z)) (pol (exp x)) + wt (pol (exp x)) (pol (exp y))
    2/3*(sinh (x/2))^2 ≤ 2/3*(1/L-1) ∧
      2/3*(1/L-1) ≤ (pathSecond x y z i j k - (pathMean x y z i j k)^2) /
        (pathMean x y z i j k)^2 - (2/(tanh g)^2-1) := @Tur.path_separation

end

section
-- Thermal.lean
open Real Set
example : ∀ (q : ℝ) (_hq : 1 < q),
    0 < pol q ∧ pol q < 1 := @Tur.pol_bounds

example : ∀ (q r : ℝ) (_hq : 1 < q) (_hr : 1 < r),
    let w := wt (pol q) (pol r)
    let d := bias (pol q) (pol r)
    w = jumpWeight q r ∧ w*d = occ r-occ q ∧
    w*(d*artanh d) = (occ r-occ q)*(log q-log r)/2 := @Tur.thermal_edge

example : ∀ (q r s i j k g : ℝ) (_hq : 1 < q) (_hr : 1 < r) (_hs : 1 < s)
    (_hg : 0 < g) (_hm : thermalMean q r s i j k ≠ 0)
    (_he : thermalEntropy q r s = g*tanh g),
    2/(tanh g)^2-1 < (thermalSecond q r s i j k-(thermalMean q r s i j k)^2) /
      (thermalMean q r s i j k)^2 := @Tur.thermal_floor

example : StrictMonoOn (fun v : ℝ => v*tanh v) (Ioi 0) := @Tur.monotone_g_tanh

example : ∀ (S : ℝ) (_hS : 0 < S),
    ∃! g : ℝ, 0 < g ∧ S = g*tanh g := @Tur.floor_parameter

example : ∀ (q r : ℝ) (_hq : 1 < q) (_hr : 1 < r),
    0 ≤ (occ r-occ q)*(log q-log r) ∧
    ((occ r-occ q)*(log q-log r) = 0 → occ r = occ q) := @Tur.edge_entropy

example : ∀ (q r s i j k : ℝ) (_hq : 1 < q) (_hr : 1 < r) (_hs : 1 < s)
    (_hm : thermalMean q r s i j k ≠ 0),
    0 < thermalEntropy q r s := @Tur.thermal_entropy_pos

example : ∀ (q r s i j k : ℝ) (_hq : 1 < q) (_hr : 1 < r) (_hs : 1 < s)
    (_hm : thermalMean q r s i j k ≠ 0),
    ∃! g : ℝ, 0 < g ∧ thermalEntropy q r s = g*tanh g ∧
      2/(tanh g)^2-1 < (thermalSecond q r s i j k-(thermalMean q r s i j k)^2) /
        (thermalMean q r s i j k)^2 := @Tur.sharp_thermal_floor

end

end Tur

open Lean Elab Command
run_cmd logInfo "SIGNATURES_OK authored=105"

-- A second check inspects every constant in the imported project modules.
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let expected : Array Name := #[`Tur.K.eq_1,
      `Tur.Q.eq_1,
      `Tur.all_kernel,
      `Tur.bernoulli_edge_ratio,
      `Tur.beta_bound,
      `Tur.bias.eq_1,
      `Tur.bias_range,
      `Tur.biasedMean.eq_1,
      `Tur.biasedSecond.eq_1,
      `Tur.biased_boundary_square,
      `Tur.biased_boundary_strict,
      `Tur.biased_boundary_strokes,
      `Tur.biased_boundary_value,
      `Tur.biased_entropy_formula,
      `Tur.biased_moments,
      `Tur.biased_temperature_order,
      `Tur.biased_violation,
      `Tur.bitValue.eq_1,
      `Tur.channelPi.eq_1,
      `Tur.channelTerm.eq_1,
      `Tur.channel_entropy_lt,
      `Tur.channel_pi_value,
      `Tur.channel_pivot_gt,
      `Tur.channel_temperature_order,
      `Tur.channel_violation,
      `Tur.continuous_kernel,
      `Tur.contrastMean3.eq_1,
      `Tur.contrastSecond3.eq_1,
      `Tur.contrast_of_entropy,
      `Tur.coordEdges,
      `Tur.coordK,
      `Tur.coordQ,
      `Tur.coordinates,
      `Tur.cycle_signal_bound,
      `Tur.direction_pair,
      `Tur.edge_entropy,
      `Tur.endpoint,
      `Tur.endpointClosed,
      `Tur.endpointCubic,
      `Tur.endpointDenoms,
      `Tur.endpointDenomsClosed,
      `Tur.endpointLeft,
      `Tur.endpointNonneg,
      `Tur.endpointRight,
      `Tur.entropy_of_kernel,
      `Tur.fair_permutation_floor,
      `Tur.fiveMean.eq_1,
      `Tur.fiveSecond.eq_1,
      `Tur.five_moments,
      `Tur.five_temperature_order,
      `Tur.five_violation,
      `Tur.floor_from_moments,
      `Tur.floor_parameter,
      `Tur.forward_moments,
      `Tur.forward_violation,
      `Tur.fourMean.eq_1,
      `Tur.fourSecond.eq_1,
      `Tur.four_moments,
      `Tur.four_temperature_order,
      `Tur.four_violation,
      `Tur.gapIntegrand.eq_1,
      `Tur.gap_cont,
      `Tur.gap_curve,
      `Tur.gap_integral,
      `Tur.gap_mono_integral,
      `Tur.gap_offset_compare,
      `Tur.gap_sinh,
      `Tur.gap_tanh_pos,
      `Tur.gap_zero_integral,
      `Tur.gibbsBit.eq_1,
      `Tur.gibbs_bit_log,
      `Tur.gibbs_bit_pos,
      `Tur.integral_kernel,
      `Tur.integrand.eq_1,
      `Tur.inverse_comparison,
      `Tur.jumpWeight.eq_1,
      `Tur.kernel_den,
      `Tur.log_two_upper,
      `Tur.monotone_g_tanh,
      `Tur.occ.eq_1,
      `Tur.ordered_pol,
      `Tur.pathCurrent.eq_1,
      `Tur.pathExpectation.eq_1,
      `Tur.pathMass.eq_1,
      `Tur.pathMean.eq_1,
      `Tur.pathPair.eq_1,
      `Tur.pathSecond.eq_1,
      `Tur.pathShift.eq_1,
      `Tur.path_entropy_eq,
      `Tur.path_excitation,
      `Tur.path_expected_log,
      `Tur.path_first_law,
      `Tur.path_floor,
      `Tur.path_inverse,
      `Tur.path_log_ratio,
      `Tur.path_mass_log,
      `Tur.path_mass_pos,
      `Tur.path_mean_eq,
      `Tur.path_normalized,
      `Tur.path_second_eq,
      `Tur.path_separation,
      `Tur.permutation_moments,
      `Tur.permutation_variation,
      `Tur.pol_bounds,
      `Tur.pol_eq_tanh_log,
      `Tur.projection_sq,
      `Tur.reduced_kernel,
      `Tur.ringFiveMean.eq_1,
      `Tur.ringFiveSecond.eq_1,
      `Tur.ringFourMean.eq_1,
      `Tur.ringFourSecond.eq_1,
      `Tur.rotate_bound,
      `Tur.scaled_entropy_of_kernel,
      `Tur.scaled_inverse_comparison,
      `Tur.scaled_limit,
      `Tur.scaled_site_floor,
      `Tur.scaled_sorted_kernel,
      `Tur.scaled_thermal_equality,
      `Tur.scaled_thermal_floor,
      `Tur.sharp_thermal_floor,
      `Tur.site_cycle,
      `Tur.sorted_kernel,
      `Tur.swap_bound,
      `Tur.tanh_fourth_le_entropy,
      `Tur.tanh_sq_le_entropy,
      `Tur.thermalEntropy.eq_1,
      `Tur.thermalMean.eq_1,
      `Tur.thermalSecond.eq_1,
      `Tur.thermal_edge,
      `Tur.thermal_entropy_pos,
      `Tur.thermal_floor,
      `Tur.thermal_lambda_bounds,
      `Tur.three_quarter_moments,
      `Tur.three_quarter_violation,
      `Tur.three_terminal_floor,
      `Tur.variation_one_side,
      `Tur.weighted_cs,
      `Tur.weighted_integral]
  let modules : Array Name := #[`Tur, `Tur.Bridge, `Tur.Channel, `Tur.Contrast, `Tur.Coordinates, `Tur.Cycles, `Tur.Endpoint, `Tur.Floor, `Tur.Kernel, `Tur.Padding, `Tur.Paths, `Tur.Projection, `Tur.Scaled, `Tur.Separation, `Tur.Thermal]
  let mut visited : Array Name := #[]
  let mut seen : Array Name := #[]
  let mut total : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if (`Tur).isPrefixOf modName then
      unless modules.contains modName do
        throwError "Unexpected module {modName}"
      visited := visited.push modName
      let decls := env.header.moduleData[i]!.constants
      logInfo m!"MODULE {modName} {decls.size}"
      for ci in decls do
        let n := ci.name
        total := total + 1
        if let .axiomInfo _ := ci then
          throwError "Project axiom: {n}"
        let ax ← Lean.collectAxioms n
        for a in ax do
          unless permitted.contains a do
            throwError "Forbidden dependency: {n} uses {a}"
        logInfo m!"CHECKED {modName} {n} {ax}"
        if let .thmInfo _ := ci then
          if !isPrivateName n && !n.isInternal then
            unless expected.contains n do
              throwError "Missing print-axioms entry for {n}"
            seen := seen.push n
  for m in modules do
    unless visited.contains m do
      throwError "Missing module {m}"
  for n in expected do
    unless seen.contains n do
      throwError "Expected theorem missing: {n}"
  unless total == 258 && seen.size == expected.size do
    throwError "Incorrect declaration count"
  logInfo m!"AUDIT_OK declarations={total} public_theorems={seen.size}"

#print axioms Tur.K.eq_1
#print axioms Tur.Q.eq_1
#print axioms Tur.all_kernel
#print axioms Tur.bernoulli_edge_ratio
#print axioms Tur.beta_bound
#print axioms Tur.bias.eq_1
#print axioms Tur.bias_range
#print axioms Tur.biasedMean.eq_1
#print axioms Tur.biasedSecond.eq_1
#print axioms Tur.biased_boundary_square
#print axioms Tur.biased_boundary_strict
#print axioms Tur.biased_boundary_strokes
#print axioms Tur.biased_boundary_value
#print axioms Tur.biased_entropy_formula
#print axioms Tur.biased_moments
#print axioms Tur.biased_temperature_order
#print axioms Tur.biased_violation
#print axioms Tur.bitValue.eq_1
#print axioms Tur.channelPi.eq_1
#print axioms Tur.channelTerm.eq_1
#print axioms Tur.channel_entropy_lt
#print axioms Tur.channel_pi_value
#print axioms Tur.channel_pivot_gt
#print axioms Tur.channel_temperature_order
#print axioms Tur.channel_violation
#print axioms Tur.continuous_kernel
#print axioms Tur.contrastMean3.eq_1
#print axioms Tur.contrastSecond3.eq_1
#print axioms Tur.contrast_of_entropy
#print axioms Tur.coordEdges
#print axioms Tur.coordK
#print axioms Tur.coordQ
#print axioms Tur.coordinates
#print axioms Tur.cycle_signal_bound
#print axioms Tur.direction_pair
#print axioms Tur.edge_entropy
#print axioms Tur.endpoint
#print axioms Tur.endpointClosed
#print axioms Tur.endpointCubic
#print axioms Tur.endpointDenoms
#print axioms Tur.endpointDenomsClosed
#print axioms Tur.endpointLeft
#print axioms Tur.endpointNonneg
#print axioms Tur.endpointRight
#print axioms Tur.entropy_of_kernel
#print axioms Tur.fair_permutation_floor
#print axioms Tur.fiveMean.eq_1
#print axioms Tur.fiveSecond.eq_1
#print axioms Tur.five_moments
#print axioms Tur.five_temperature_order
#print axioms Tur.five_violation
#print axioms Tur.floor_from_moments
#print axioms Tur.floor_parameter
#print axioms Tur.forward_moments
#print axioms Tur.forward_violation
#print axioms Tur.fourMean.eq_1
#print axioms Tur.fourSecond.eq_1
#print axioms Tur.four_moments
#print axioms Tur.four_temperature_order
#print axioms Tur.four_violation
#print axioms Tur.gapIntegrand.eq_1
#print axioms Tur.gap_cont
#print axioms Tur.gap_curve
#print axioms Tur.gap_integral
#print axioms Tur.gap_mono_integral
#print axioms Tur.gap_offset_compare
#print axioms Tur.gap_sinh
#print axioms Tur.gap_tanh_pos
#print axioms Tur.gap_zero_integral
#print axioms Tur.gibbsBit.eq_1
#print axioms Tur.gibbs_bit_log
#print axioms Tur.gibbs_bit_pos
#print axioms Tur.integral_kernel
#print axioms Tur.integrand.eq_1
#print axioms Tur.inverse_comparison
#print axioms Tur.jumpWeight.eq_1
#print axioms Tur.kernel_den
#print axioms Tur.log_two_upper
#print axioms Tur.monotone_g_tanh
#print axioms Tur.occ.eq_1
#print axioms Tur.ordered_pol
#print axioms Tur.pathCurrent.eq_1
#print axioms Tur.pathExpectation.eq_1
#print axioms Tur.pathMass.eq_1
#print axioms Tur.pathMean.eq_1
#print axioms Tur.pathPair.eq_1
#print axioms Tur.pathSecond.eq_1
#print axioms Tur.pathShift.eq_1
#print axioms Tur.path_entropy_eq
#print axioms Tur.path_excitation
#print axioms Tur.path_expected_log
#print axioms Tur.path_first_law
#print axioms Tur.path_floor
#print axioms Tur.path_inverse
#print axioms Tur.path_log_ratio
#print axioms Tur.path_mass_log
#print axioms Tur.path_mass_pos
#print axioms Tur.path_mean_eq
#print axioms Tur.path_normalized
#print axioms Tur.path_second_eq
#print axioms Tur.path_separation
#print axioms Tur.permutation_moments
#print axioms Tur.permutation_variation
#print axioms Tur.pol_bounds
#print axioms Tur.pol_eq_tanh_log
#print axioms Tur.projection_sq
#print axioms Tur.reduced_kernel
#print axioms Tur.ringFiveMean.eq_1
#print axioms Tur.ringFiveSecond.eq_1
#print axioms Tur.ringFourMean.eq_1
#print axioms Tur.ringFourSecond.eq_1
#print axioms Tur.rotate_bound
#print axioms Tur.scaled_entropy_of_kernel
#print axioms Tur.scaled_inverse_comparison
#print axioms Tur.scaled_limit
#print axioms Tur.scaled_site_floor
#print axioms Tur.scaled_sorted_kernel
#print axioms Tur.scaled_thermal_equality
#print axioms Tur.scaled_thermal_floor
#print axioms Tur.sharp_thermal_floor
#print axioms Tur.site_cycle
#print axioms Tur.sorted_kernel
#print axioms Tur.swap_bound
#print axioms Tur.tanh_fourth_le_entropy
#print axioms Tur.tanh_sq_le_entropy
#print axioms Tur.thermalEntropy.eq_1
#print axioms Tur.thermalMean.eq_1
#print axioms Tur.thermalSecond.eq_1
#print axioms Tur.thermal_edge
#print axioms Tur.thermal_entropy_pos
#print axioms Tur.thermal_floor
#print axioms Tur.thermal_lambda_bounds
#print axioms Tur.three_quarter_moments
#print axioms Tur.three_quarter_violation
#print axioms Tur.three_terminal_floor
#print axioms Tur.variation_one_side
#print axioms Tur.weighted_cs
#print axioms Tur.weighted_integral
