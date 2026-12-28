import Original56.AxisChain
import Bridge.StepsSplitAxis

/-!
The conserved charges and the string-charge relation for Δ ≥ 1 (10_axisroots.tex:162-168).

F_D = F_{0D} = `fusedT … 0 D` is the fused eigenvalue of the transfer matrix for the auxiliary spin j/2, D = j+1, evaluated at
w = x - iDt (`shiftD`), e_0 = `edge0` is the edge factor s(w/2) with s = id (Δ = 1) or s = sin (Δ > 1), and N = rL, with r = 1 for
the periodic and r = 2 for the open chain.  X_D and H_j, T_j are the functions of (3.16) and (4.2), (4.3), t = 1 for Δ = 1 and
t = arcosh Δ for Δ > 1.

* `logDeriv_double`: ∂_λ = 2∂_x for x = 2λ, the factor ½ of the text.
* `charge_isotropic`, `charge_easyAxis`: (i/2π)(N⁻¹∂_x log F_D(x - iDt) - ∂_x log e_0(x)) → X_D(x)/2 in probability for D ≥ 2,
  uniformly on compact sets of real x ≠ 0 (Δ = 1), of real x ∉ πℤ (Δ > 1).
* `charge_relation_isotropic`, `charge_relation_easyAxis`: Y_D = X_D/2 is holomorphic for |Im w| < t, and
  Y_{j+1}(x+iy) + Y_{j+1}(x-iy) - Y_j(x) - Y_{j+2}(x) → ρ_j(x) = T_j(x) - H_j(x) as y ↑ t: the shifts by ±it act by 2C.
* `string_charge_isotropic`, `string_charge_easyAxis`: on the finite chains this combination of the limits Y_D of the charges is
  the density of μ_{j-1} - μ_{j+1}, for the line measures μ_k of the zeros of Q.

The chain is periodic with the twist e^{-ia} for per := true, so per := true, a := 0 is the periodic chain of the text; it is open
with the ratios a, g of the end fields for per := false.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Inv Har Bridge Bridge.Steps
open Axis (Cyl conjCyl lineHeights circHeights DataLine DataCirc VL VC lineX mL mC jumpX)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)
open AxPass (dRat dSin)
open scoped LogQuad

/-- ∂_λ = 2∂_x for x = 2λ. -/
theorem logDeriv_double (F : ℂ → ℂ) (w : ℂ) : logDeriv (fun w' : ℂ => F (2 * w')) w = 2 * logDeriv F (2 * w) := by
  rw [logDeriv_apply, logDeriv_apply, deriv_comp_mul_left, smul_eq_mul, mul_div_assoc]

/-! ### The edge factors on the real axis -/

/-- e_0 and e_D are complex conjugates of each other on the real axis, and ∂_y log|e_D| = πa there; hence
∂_x log(e_0e_D)/2 - ∂_x log e_0 = -iπa. -/
theorem edge_quot {s : ℂ → ℂ} (hs : Differentiable ℂ s) (hc : ∀ w, s (conj w) = conj (s w)) {t a : ℝ} {D : ℕ} {x : ℝ}
    (h0 : edge0 s t 0 D x ≠ 0)
    (hd : HasDerivAt (fun y : ℝ => Real.log ‖s (shiftD t 0 D (x + y * Complex.I) / 2 + D * (t * Complex.I))‖) (π * a) 0) :
    logDeriv (fun ζ => edge0 s t 0 D ζ * edgeD s t 0 D ζ) x / 2 - logDeriv (edge0 s t 0 D) x =
      -((π * a : ℝ) : ℂ) * Complex.I := by
  have hD : Differentiable ℂ (edgeD s t 0 D) := hs.comp (by unfold shiftD; fun_prop)
  have h00 : Differentiable ℂ (edge0 s t 0 D) := hs.comp (by unfold shiftD; fun_prop)
  have c1 : edge0 s t 0 D = conj ∘ edgeD s t 0 D ∘ conj := by
    funext ζ
    simp only [Function.comp, edge0, Inv.edgeD]
    rw [← hc]
    congr 1
    simp only [shiftD, map_add, map_mul, map_div₀, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I, map_natCast,
      map_ofNat]
    push_cast; ring
  have c2 : edge0 s t 0 D x = conj (edgeD s t 0 D x) := by
    rw [c1]; simp only [Function.comp, Complex.conj_ofReal]
  have c3 : deriv (edge0 s t 0 D) x = conj (deriv (edgeD s t 0 D) x) := by
    have h := (hD x).hasDerivAt.conj_conj
    rw [← c1, Complex.conj_ofReal] at h
    exact h.deriv
  have hD0 : edgeD s t 0 D x ≠ 0 := fun h => h0 (by rw [c2, h, map_zero])
  have c4 : logDeriv (edge0 s t 0 D) x = conj (logDeriv (edgeD s t 0 D) x) := by
    rw [logDeriv_apply, logDeriv_apply, c2, c3, map_div₀]
  have c5 : (logDeriv (edgeD s t 0 D) x).im = -(π * a) := by
    have h := log_vertical (f := edgeD s t 0 D) (x := x) (y := 0) (hD _) (by simpa using hD0)
    have h1 := h.unique hd
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h1
    linarith
  have c6 : logDeriv (fun ζ => edge0 s t 0 D ζ * edgeD s t 0 D ζ) x = logDeriv (edge0 s t 0 D) x + logDeriv (edgeD s t 0 D) x :=
    logDeriv_mul (x:ℂ) h0 hD0 (h00 _) (hD _)
  rw [c6, c4]
  apply Complex.ext
  · simp
  · simp [c5]

/-- The passage from the logarithmic derivative of F_D to X_D/2, X = a + f. -/
theorem charge_limit {A E G d : ℂ} {a f X δ : ℝ} (hG : G / 2 - E = -((π * a : ℝ) : ℂ) * Complex.I)
    (hd : d = Complex.I * ((π * f : ℝ) : ℂ)) (hX : X = a + f) (h : ‖A - (G / 2 - d)‖ < 2 * π * δ) :
    ‖Complex.I / (2 * π) * (A - E) - ((X / 2 : ℝ) : ℂ)‖ < δ := by
  have hπ := Real.pi_pos
  have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have e1 : Complex.I / (2 * π) * (A - E) - ((X / 2 : ℝ) : ℂ) = Complex.I / (2 * π) * (A - (G / 2 - d)) := by
    have e2 : Complex.I / (2 * π) * (G / 2 - E - d) = ((X / 2 : ℝ) : ℂ) := by
      rw [hG, hd, hX]
      push_cast
      field_simp
      linear_combination (-(a:ℂ) - f) * Complex.I_sq
    rw [← e2]; ring
  have e3 : ‖Complex.I / (2 * π)‖ = 1 / (2 * π) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]; simp
  rw [e1, norm_mul, e3, one_div, inv_mul_lt_iff₀ (by positivity)]
  exact h

/-! ### The relation of the limits -/

/-- Y_D = X_D/2 for a solution of (4.2), (4.3) in either regime; E_n are the functions I_n of (3.16), with
∂_yE_n(x,y) = π(X_n(x+iy) + X_n(x-iy))/2 and the limit πCX_n(x) at y ↑ t. -/
theorem charge_rel {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (M : Model X μ) {t : ℝ} (ht : 0 < t) {H : ℕ → X → ℝ} {pr : ℝ → X} {E : ℕ → X → ℝ → ℝ}
    (h : ∀ n, ∃ F : ℂ → ℂ, (∀ w : ℂ, |w.im| < t → DifferentiableAt ℂ F w) ∧ (∀ x : ℝ, F x = (M.XAx H (n+2) (pr x) : ℝ)) ∧
      ∀ x y : ℝ, |y| < t → (∃ v : ℝ, (F (x + y * Complex.I) + F (x - y * Complex.I)) / 2 = v) ∧
        HasDerivAt (E (n+2) (pr x)) (π * ((F (x + y * Complex.I) + F (x - y * Complex.I)) / 2).re) y)
    (hE : ∀ n x, Tendsto (deriv (E (n+2) x)) (𝓝[<] t) (𝓝 (π * (M.a (n+1) x - H (n+1) x)))) :
    ∃ Y : ℕ → ℂ → ℂ, (∀ w, Y 1 w = 0) ∧
      (∀ D, 1 ≤ D → (∀ w : ℂ, |w.im| < t → DifferentiableAt ℂ (Y D) w) ∧
        ∀ x : ℝ, Y D x = ((M.XAx H D (pr x) / 2 : ℝ) : ℂ)) ∧
      ∀ j : ℕ, 1 ≤ j → ∀ x : ℝ,
        Tendsto (fun y : ℝ => Y (j+1) (x + y * Complex.I) + Y (j+1) (x - y * Complex.I) - Y j x - Y (j+2) x)
          (𝓝[<] t) (𝓝 ((jumpX M H j (pr x) : ℝ) : ℂ)) := by
  have hπ := Real.pi_pos
  choose F f1 f2 f3 using h
  let Y : ℕ → ℂ → ℂ := fun D w => if D ≤ 1 then 0 else F (D-2) w / 2
  have y1 : Y 1 = fun _ => 0 := by funext w; exact ite_eq_left le_rfl
  have y2 : ∀ n, Y (n+2) = fun w => F n w / 2 := fun n => by funext w; exact ite_eq_right (by omega)
  have hY : ∀ D, 1 ≤ D → (∀ w : ℂ, |w.im| < t → DifferentiableAt ℂ (Y D) w) ∧
      ∀ x : ℝ, Y D x = ((M.XAx H D (pr x) / 2 : ℝ) : ℂ) := by
    intro D hD
    rcases Nat.lt_or_ge 1 D with h | h
    · obtain ⟨n, rfl⟩ : ∃ n, D = n + 2 := ⟨D - 2, by omega⟩
      rw [y2]
      exact ⟨fun w hw => (f1 n w hw).div_const 2, fun x => by simp only [f2]; push_cast; rfl⟩
    · obtain rfl : D = 1 := le_antisymm h hD
      rw [y1]
      refine ⟨fun w _ => differentiableAt_const _, fun x => ?_⟩
      have h1 : M.XAx H 1 (pr x) = 0 := ite_eq_left le_rfl
      simp [h1]
  refine ⟨Y, fun w => by rw [y1], hY, fun j hj x => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have g1 : Tendsto (fun y : ℝ => ((deriv (E (n+2) (pr x)) y / π : ℝ) : ℂ)) (𝓝[<] t)
      (𝓝 ((M.a (n+1) (pr x) - H (n+1) (pr x) : ℝ) : ℂ)) := by
    have h1 := (hE n (pr x)).div_const π
    rw [mul_div_cancel_left₀ _ hπ.ne'] at h1
    exact (Complex.continuous_ofReal.tendsto _).comp h1
  have g2 : Tendsto (fun y : ℝ => Y (n+1+1) (x + y * Complex.I) + Y (n+1+1) (x - y * Complex.I)) (𝓝[<] t)
      (𝓝 ((M.a (n+1) (pr x) - H (n+1) (pr x) : ℝ) : ℂ)) := by
    refine g1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with y hy
    obtain ⟨⟨v, h1⟩, h2⟩ := f3 n x y (abs_lt.2 ⟨by linarith [hy.1], hy.2⟩)
    rw [h2.deriv, mul_div_cancel_left₀ _ hπ.ne', h1, Complex.ofReal_re, ← h1, y2]
    ring
  have g3 := (g2.sub_const (Y (n+1) x)).sub_const (Y (n+1+2) x)
  rw [(hY (n+1) (by omega)).2, (hY (n+1+2) (by omega)).2] at g3
  simp only [(hY (n+1) (by omega)).2, (hY (n+1+2) (by omega)).2]
  convert g3 using 2
  unfold jumpX
  push_cast; ring

/-- **The string-charge relation for the limits, Δ = 1** (10_axisroots.tex:162-168): Y_D = X_D/2, for the auxiliary spin (D-1)/2,
is holomorphic for |Im w| < 1, and Y_{j+1}(x+iy) + Y_{j+1}(x-iy) - Y_j(x) - Y_{j+2}(x) → ρ_j(x) as y ↑ 1. -/
theorem charge_relation_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) :
    ∃ Y : ℕ → ℂ → ℂ, (∀ w, Y 1 w = 0) ∧
      (∀ D, 1 ≤ D → (∀ w : ℂ, |w.im| < 1 → DifferentiableAt ℂ (Y D) w) ∧
        ∀ x : ℝ, Y D x = ((lineModel.XAx (holes l T) D x / 2 : ℝ) : ℂ)) ∧
      ∀ j : ℕ, 1 ≤ j → ∀ x : ℝ,
        Tendsto (fun y : ℝ => Y (j+1) (x + y * Complex.I) + Y (j+1) (x - y * Complex.I) - Y j x - Y (j+2) x)
          (𝓝[<] 1) (𝓝 ((T j x - holes l T j x : ℝ) : ℂ)) := by
  have hs' : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hl' := hl; have hT' := hT
  rw [← hs'] at hl' hT'
  obtain ⟨-, -, d3⟩ := Axis.second_identity_isotropic hl hT
  obtain ⟨Y, h1, h2, h3⟩ := charge_rel lineModel one_pos (H := holes l T) (pr := id)
    (E := lineHeights.IM (holes l T))
    (fun n => by
      obtain ⟨⟨F, f1, f2, f3⟩, -⟩ := d3 n
      exact ⟨F, f1, f2, fun x y hy => ⟨⟨_, (f3 x y hy).1⟩, (f3 x y hy).2⟩⟩)
    fun n x => ((d3 n).2 x).1
  refine ⟨Y, h1, h2, fun j hj x => ?_⟩
  have h4 := h3 j hj x
  rw [Axis.jumpX_eq lineModel hl' hT' hj] at h4
  exact h4

/-- **The string-charge relation for the limits, Δ > 1** (10_axisroots.tex:162-168), t = arcosh Δ: Y_D = X_D/2, the charge in the
variable x for the auxiliary spin (D-1)/2, is holomorphic for |Im w| < t, and
Y_{j+1}(x+iy) + Y_{j+1}(x-iy) - Y_j(x) - Y_{j+2}(x) → ρ_j(x) as y ↑ t: the shifts by ±it act by 2C. -/
theorem charge_relation_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) :
    ∃ Y : ℕ → ℂ → ℂ, (∀ w, Y 1 w = 0) ∧
      (∀ D, 1 ≤ D → (∀ w : ℂ, |w.im| < Real.arcosh Δ → DifferentiableAt ℂ (Y D) w) ∧
        ∀ x : ℝ, Y D x = (((circleModel Δ hΔ).XAx (holes l T) D (x : Circ) / 2 : ℝ) : ℂ)) ∧
      ∀ j : ℕ, 1 ≤ j → ∀ x : ℝ,
        Tendsto (fun y : ℝ => Y (j+1) (x + y * Complex.I) + Y (j+1) (x - y * Complex.I) - Y j x - Y (j+2) x)
          (𝓝[<] (Real.arcosh Δ)) (𝓝 ((T j (x : Circ) - holes l T j (x : Circ) : ℝ) : ℂ)) := by
  obtain ⟨-, -, d3⟩ := Axis.second_identity_easyAxis hΔ hl hT
  obtain ⟨Y, h1, h2, h3⟩ := charge_rel (circleModel Δ hΔ) (Real.arcosh_pos hΔ) (H := holes l T) (pr := fun x : ℝ => (x : Circ))
    (E := (circHeights Δ hΔ).IM (holes l T))
    (fun n => by
      obtain ⟨⟨F, f1, f2, f3⟩, -⟩ := d3 n
      exact ⟨F, f1, f2, fun x y hy => ⟨⟨_, (f3 x y hy).1⟩, (f3 x y hy).2⟩⟩)
    fun n x => ((d3 n).2 x).1
  refine ⟨Y, h1, h2, fun j hj x => ?_⟩
  have h4 := h3 j hj x
  rw [Axis.jumpX_eq (circleModel Δ hΔ) hl hT hj] at h4
  exact h4

/-! ### The charges and the relation on the finite chains -/

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]

/-- **The charges, Δ = 1** (10_axisroots.tex:162-168), D ≥ 2, 0 < ν < 1: (i/2π)(N⁻¹∂_x log F_D(x - iD) - ∂_x log e_0(x)) →
X_D(x)/2 in probability, uniformly on every compact set of real x ≠ 0. -/
theorem charge_isotropic (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L) {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
    {D : ℕ} (hD : 2 ≤ D) {K : Set ℝ} (hK : IsCompact K) (hKs : ∀ x ∈ K, x ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => gibbsD 1 per a g V b L {i | ¬ ∀ x ∈ K,
      fusedT (ends per a g) id (fun _ => 1) 1 L (f L i) 0 D (shiftD 1 0 D x) ≠ 0 ∧
      ‖Complex.I / (2 * π) * (logDeriv (fusedT (ends per a g) id (fun _ => 1) 1 L (f L i) 0 D)
          (shiftD 1 0 D x) / (((ends per a g).r * L : ℕ) : ℂ) -
        logDeriv (edge0 id 1 0 D) x) -
        ((lineModel.XAx (holes (l z b) (T z b)) D x / 2 : ℝ) : ℂ)‖ < δ}) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  have key := Bridge.Steps.split_isotropic hF hm hl hT hν hν' hn hz hD (K := (fun x : ℝ => (x:ℂ)) '' K)
    (hK.image Complex.continuous_ofReal) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨by simp, by simpa using hKs x hx⟩) (δ := 2 * π * δ) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds key (fun _ => zero_le) fun L =>
    measure_mono fun i hi hB => hi fun x hx => ?_
  obtain ⟨a0, -, -, a3⟩ := hB _ (mem_image_of_mem _ hx)
  refine ⟨a0, ?_⟩
  have h1 : edge0 id 1 0 D (x:ℂ) ≠ 0 :=
    Bridge.Steps.strip_line hD (ζ := (x:ℂ)) (show |(x:ℂ).im| < 1 by simp)
  have h2 := edge_quot (s := id) (t := 1) (a := lineModel.a D x) (D := D) (x := x) differentiable_id (fun _ => rfl) h1
    (Inv.edge_axis lineHeights (pr := id) (s := id) (fun w l => by
      rw [show ((lineHeights.t : ℝ) : ℂ) * Complex.I = Complex.I by
        rw [show lineHeights.t = 1 from rfl, Complex.ofReal_one, one_mul]]
      exact Har.id_edge w l) (show 0 < D by omega) x)
  refine charge_limit h2 (imag_isotropic hl hT b z hD (hKs x hx)) ?_ a3
  have h3 : ¬ D ≤ 1 := by omega
  exact ite_eq_right h3

/-- **The charges, Δ > 1** (10_axisroots.tex:162-168), t = arcosh Δ, D ≥ 2, 0 < ν < 1:
(i/2π)(N⁻¹∂_x log F_D(x - iDt) - ∂_x log e_0(x)) → X_D(x)/2 in probability, uniformly on every compact set of real x ∉ πℤ. -/
theorem charge_easyAxis {Δ : ℝ} (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L)) (hΔ : 1 < Δ)
    (hm : ∀ L, m L ≤ L) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    {D : ℕ} (hD : 2 ≤ D) {K : Set ℝ} (hK : IsCompact K) (hKs : ∀ x ∈ K, Real.sin x ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => gibbsD Δ per a g V b L {i | ¬ ∀ x ∈ K,
      fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i) 0 D (shiftD (Real.arcosh Δ) 0 D x) ≠ 0 ∧
      ‖Complex.I / (2 * π) * (logDeriv (fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i) 0 D)
          (shiftD (Real.arcosh Δ) 0 D x) / (((ends per a g).r * L : ℕ) : ℂ) -
        logDeriv (edge0 Complex.sin (Real.arcosh Δ) 0 D) x) -
        (((circleModel Δ hΔ).XAx (holes (l z b) (T z b)) D (x : Circ) / 2 : ℝ) : ℂ)‖ < δ}) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  have key := Bridge.Steps.split_easyAxis hF hΔ hm hl hT hν hν' hn hz hD (K := (fun x : ℝ => (x:ℂ)) '' K)
    (hK.image Complex.continuous_ofReal) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨by simpa using Real.arcosh_pos hΔ, by simpa using hKs x hx⟩) (δ := 2 * π * δ) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds key (fun _ => zero_le) fun L =>
    measure_mono fun i hi hB => hi fun x hx => ?_
  obtain ⟨a0, -, -, a3⟩ := hB _ (mem_image_of_mem _ hx)
  refine ⟨a0, ?_⟩
  have h1 : edge0 Complex.sin (Real.arcosh Δ) 0 D (x:ℂ) ≠ 0 :=
    Bridge.Steps.strip_circ hD (ζ := (x:ℂ)) (show |(x:ℂ).im| < Real.arcosh Δ by simpa using Real.arcosh_pos hΔ)
  have h2 := edge_quot (s := Complex.sin) (t := Real.arcosh Δ) (a := (circleModel Δ hΔ).a D (x : Circ)) (D := D) (x := x)
    Complex.differentiable_sin Complex.sin_conj h1
    (Inv.edge_axis (circHeights Δ hΔ) (pr := fun x : ℝ => (x : Circ)) (s := Complex.sin) (Har.sin_edge _)
      (show 0 < D by omega) x)
  refine charge_limit h2 (imag_easyAxis hΔ hl hT b z hD (hKs x hx)) ?_ a3
  have h3 : ¬ D ≤ 1 := by omega
  exact ite_eq_right h3

section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ}
  (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)
  (hm : ∀ L, m L ≤ L)
  (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
  {φ : ℕ → ℕ} (hφ : StrictMono φ)
include hl hT hF hr hm hν hν' hn hz hφ

/-- **The string-charge relation on the chains, Δ = 1** (10_axisroots.tex:162-168).  There are functions Y_D, Y_1 = 0,
holomorphic for |Im w| < 1, such that for D ≥ 2 the charge (i/2π)(N⁻¹∂_x log F_D(x - iD) - ∂_x log e_0(x)) converges to
Y_D(x) = X_D(x)/2 in probability, and for almost every sequence of samples and every weak limit μ of the root measures the
combination
R_j(x) = lim_{y↑1} (Y_{j+1}(x+iy) + Y_{j+1}(x-iy)) - Y_j(x) - Y_{j+2}(x) is the density of μ_{j-1} - μ_{j+1}. -/
theorem string_charge_isotropic :
    ∃ Y : ℕ → ℂ → ℂ, (∀ w, Y 1 w = 0) ∧
      (∀ D : ℕ, 2 ≤ D → (∀ w : ℂ, |w.im| < 1 → DifferentiableAt ℂ (Y D) w) ∧
        (∀ x : ℝ, Y D x = ((lineModel.XAx (holes (l z b) (T z b)) D x / 2 : ℝ) : ℂ)) ∧
        ∀ K : Set ℝ, IsCompact K → (∀ x ∈ K, x ≠ 0) → ∀ δ : ℝ, 0 < δ →
          Tendsto (fun L => gibbsD 1 per a g V b L {i | ¬ ∀ x ∈ K,
            fusedT (ends per a g) id (fun _ => 1) 1 L (f L i) 0 D (shiftD 1 0 D x) ≠ 0 ∧
            ‖Complex.I / (2 * π) * (logDeriv (fusedT (ends per a g) id (fun _ => 1) 1 L (f L i) 0 D)
                (shiftD 1 0 D x) / (((ends per a g).r * L : ℕ) : ℂ) -
              logDeriv (edge0 id 1 0 D) x) - Y D x‖ < δ}) atTop (𝓝 0)) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
        ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
          Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
          ∀ j : ℕ, 1 ≤ j → ∃ R : ℝ → ℝ,
            (∀ x : ℝ, Tendsto (fun y : ℝ => Y (j+1) (x + y * Complex.I) + Y (j+1) (x - y * Complex.I) - Y j x - Y (j+2) x)
              (𝓝[<] 1) (𝓝 ((R x : ℝ) : ℂ))) ∧
            lineX (mL μ) ((j:ℝ) - 1) = lineX (mL μ) ((j:ℝ) + 1) +
              volume.withDensity fun x => ENNReal.ofReal (R x) := by
  obtain ⟨Y, h1, h2, h3⟩ := charge_relation_isotropic (hl z b) (hT z b)
  obtain ⟨ψ, hψ, h4⟩ := Chain.line_isotropic hl hT hF hr hm hν hν' hn hz hφ
  refine ⟨Y, h1, fun D hD => ⟨(h2 D (by omega)).1, (h2 D (by omega)).2, fun K hK hKs δ hδ => ?_⟩, ψ, hψ,
    h4.mono fun ω h5 χ μ hχ hμ j hj => ⟨_, h3 j hj, (h5 χ μ hχ hμ j hj).1⟩⟩
  simp only [(h2 D (by omega)).2]
  exact charge_isotropic hF hm hl hT hν (by linarith) hn hz hD hK hKs hδ
end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)
  (hm : ∀ L, m L ≤ L)
  (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
  {φ : ℕ → ℕ} (hφ : StrictMono φ)
include hΔ hl hT hF hr hm hν hν' hn hz hφ

/-- **The string-charge relation on the chains, Δ > 1** (10_axisroots.tex:162-168), t = arcosh Δ.  There are functions Y_D,
Y_1 = 0, holomorphic for |Im w| < t, such that for D ≥ 2 the charge (i/2π)(N⁻¹∂_x log F_D(x - iDt) - ∂_x log e_0(x)) converges to
Y_D(x) = X_D(x)/2 in probability, and for almost every sequence of samples and every weak limit μ of the root measures the
combination R_j(x) = lim_{y↑t} (Y_{j+1}(x+iy) + Y_{j+1}(x-iy)) - Y_j(x) - Y_{j+2}(x) is the density of μ_{j-1} - μ_{j+1}, with μ_k
at the height kt. -/
theorem string_charge_easyAxis :
    ∃ Y : ℕ → ℂ → ℂ, (∀ w, Y 1 w = 0) ∧
      (∀ D : ℕ, 2 ≤ D → (∀ w : ℂ, |w.im| < Real.arcosh Δ → DifferentiableAt ℂ (Y D) w) ∧
        (∀ x : ℝ, Y D x = (((circleModel Δ hΔ).XAx (holes (l z b) (T z b)) D (x : Circ) / 2 : ℝ) : ℂ)) ∧
        ∀ K : Set ℝ, IsCompact K → (∀ x ∈ K, Real.sin x ≠ 0) → ∀ δ : ℝ, 0 < δ →
          Tendsto (fun L => gibbsD Δ per a g V b L {i | ¬ ∀ x ∈ K,
            fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i) 0 D (shiftD (Real.arcosh Δ) 0 D x) ≠ 0 ∧
            ‖Complex.I / (2 * π) * (logDeriv (fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i) 0 D)
                (shiftD (Real.arcosh Δ) 0 D x) / (((ends per a g).r * L : ℕ) : ℂ) -
              logDeriv (edge0 Complex.sin (Real.arcosh Δ) 0 D) x) - Y D x‖ < δ}) atTop (𝓝 0)) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
        ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
          Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
          ∀ j : ℕ, 1 ≤ j → ∃ R : Circ → ℝ,
            (∀ x : ℝ, Tendsto (fun y : ℝ => Y (j+1) (x + y * Complex.I) + Y (j+1) (x - y * Complex.I) - Y j x - Y (j+2) x)
              (𝓝[<] (Real.arcosh Δ)) (𝓝 ((R (x : Circ) : ℝ) : ℂ))) ∧
            lineX (mC μ) (((j:ℝ) - 1) * Real.arcosh Δ) = lineX (mC μ) (((j:ℝ) + 1) * Real.arcosh Δ) +
              volume.withDensity fun x => ENNReal.ofReal (R x) := by
  obtain ⟨Y, h1, h2, h3⟩ := charge_relation_easyAxis hΔ (hl z b) (hT z b)
  obtain ⟨ψ, hψ, h4⟩ := Chain.line_easyAxis hΔ hl hT hF hr hm hν hν' hn hz hφ
  refine ⟨Y, h1, fun D hD => ⟨(h2 D (by omega)).1, (h2 D (by omega)).2, fun K hK hKs δ hδ => ?_⟩, ψ, hψ,
    h4.mono fun ω h5 χ μ _ hχ hμ j hj => ⟨_, h3 j hj, (h5 χ μ hχ hμ j hj).1⟩⟩
  simp only [(h2 D (by omega)).2]
  exact charge_easyAxis hF hΔ hm hl hT hν (by linarith) hn hz hD hK hKs hδ
end EasyAxis

#print axioms logDeriv_double
#print axioms charge_isotropic
#print axioms charge_easyAxis
#print axioms charge_relation_isotropic
#print axioms charge_relation_easyAxis
#print axioms string_charge_isotropic
#print axioms string_charge_easyAxis

end XXZ.AnnalsGibbs.TBA.Original
