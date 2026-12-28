import Bridge.StepsAxisLine
import AnnalsGibbs.ClaudeTBAMainH2

/-!
The jump of the normal derivative at an edge for Δ = 1 and Δ > 1 (10_axisroots.tex:143-161), the first equality of (5.13).

μ is a weak limit of the root measures of the finite chains, 0 < ν ≤ 1/2, V its potential, μ_k its restriction to the height kt,
t = 1 for Δ = 1 and t = arcosh Δ for Δ > 1; I_n are the functions (3.16) and X_n(x) = π⁻¹∂_yI_n(x,0).

* `vertexD`: the two formulas for V((j-1)t+y) - V((j+1)t+y), y < 0 and y > 0, of lines 146-152.
* `line_side`, `circle_side`: ∂_yI_n(x,y) is continuous at y = 0 with the value πX_n(x) and tends to
  π(CX_n)(x) = π(a_{n-1} - H_{n-1})(x) at y = t⁻, for every x.
* `vertex_sides`: hence the derivative of `vertexD` in y has the limits π(CX_{j+1} - X_{j+2})(x) at 0⁺ and
  π(X_j - CX_{j+1})(x) at 0⁻.
* `normal_isotropic`, `normal_easyAxis`: for all weak limits, V((j-1)t+y) - V((j+1)t+y) is `vertexD` almost everywhere, and
  the density of μ_{j-1} - μ_{j+1} is the jump of ∂_y`vertexD` at y = 0 divided by 2π, that is ½(2CX_{j+1} - X_j - X_{j+2}) = ρ_j.
  The difference of the measures is known from (1.6), as in `jump_*`; the distributional Laplacian is not used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv Har
open Axis (Cyl conjCyl lineHeights circHeights DataLine DataCirc VL VC lineX mL mC jumpX)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)
open scoped LogQuad

/-! ### The two formulas and their derivatives -/

/-- V((j-1)t+y) - V((j+1)t+y) for -t < y < 0 and for 0 < y < t (10_axisroots.tex:146-152). -/
def vertexD {X : Type*} (t : ℝ) (I : ℕ → X → ℝ → ℝ) (j : ℕ) (x : X) (y : ℝ) : ℝ :=
  if y < 0 then I j x y - I (j+1) x (t + y) else -I (j+2) x y - I (j+1) x (t - y)

/-- f is differentiable for |y| < t, and f' is continuous at 0 with the value πa and tends to πc at t⁻. -/
def Side (t : ℝ) (f : ℝ → ℝ) (a c : ℝ) : Prop :=
  (∀ y, |y| < t → DifferentiableAt ℝ f y) ∧ Tendsto (deriv f) (𝓝 0) (𝓝 (π * a)) ∧ Tendsto (deriv f) (𝓝[<] t) (𝓝 (π * c))

/-- The derivatives on the two sides of an edge. -/
theorem vertex_sides {X : Type*} {t : ℝ} (ht : 0 < t) {I : ℕ → X → ℝ → ℝ} {j : ℕ} {x : X} {a c d e c₁ c₂ : ℝ}
    (h1 : Side t (I j x) a c₁) (h2 : Side t (I (j+1) x) e c) (h3 : Side t (I (j+2) x) d c₂) :
    Tendsto (deriv (vertexD t I j x)) (𝓝[>] 0) (𝓝 (π * c - π * d)) ∧
    Tendsto (deriv (vertexD t I j x)) (𝓝[<] 0) (𝓝 (π * a - π * c)) := by
  obtain ⟨f1, f2, -⟩ := h1
  obtain ⟨g1, -, g3⟩ := h2
  obtain ⟨k1, k2, -⟩ := h3
  constructor
  · have l1 : Tendsto (fun y : ℝ => t - y) (𝓝[>] 0) (𝓝[<] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (show Continuous fun y : ℝ => t - y by fun_prop).tendsto 0
        rw [sub_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy using sub_lt_self t hy
    refine ((g3.comp l1).sub (k2.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with y hy
    have a1 : |y| < t := abs_lt.2 ⟨by linarith [hy.1], hy.2⟩
    have a2 : |t - y| < t := abs_lt.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have d := ((k1 y a1).hasDerivAt.neg).sub (HasDerivAt.comp_const_sub t y (g1 (t - y) a2).hasDerivAt)
    have h := (d.congr_of_eventuallyEq (f₁ := vertexD t I j x) (by
      filter_upwards [lt_mem_nhds hy.1] with v hv
      unfold vertexD
      rw [ite_eq_right (not_lt.2 hv.le)]; rfl)).deriv
    rw [h]; simp only [Function.comp]; ring
  · have l1 : Tendsto (fun y : ℝ => t + y) (𝓝[<] 0) (𝓝[<] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (show Continuous fun y : ℝ => t + y by fun_prop).tendsto 0
        rw [add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy using add_lt_of_neg_right t hy
    refine ((f2.mono_left nhdsWithin_le_nhds).sub (g3.comp l1)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show -t < 0 by linarith)] with y hy
    have a1 : |y| < t := abs_lt.2 ⟨hy.1, by linarith [hy.2]⟩
    have a2 : |t + y| < t := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have d := (f1 y a1).hasDerivAt.sub (HasDerivAt.comp_const_add t y (g1 (t + y) a2).hasDerivAt)
    have h := (d.congr_of_eventuallyEq (f₁ := vertexD t I j x) (by
      filter_upwards [gt_mem_nhds hy.2] with v hv
      unfold vertexD
      rw [ite_eq_left hv]; rfl)).deriv
    rw [h]; rfl

theorem side_zero {f : ℝ → ℝ} (h : ∀ y, f y = 0) (t : ℝ) : Side t f 0 0 := by
  obtain rfl : f = fun _ => 0 := funext h
  refine ⟨fun _ _ => differentiableAt_const _, ?_, ?_⟩ <;>
    simp only [deriv_const', mul_zero] <;> exact tendsto_const_nhds

/-- `Side` for a function that is equal in the strip to one whose vertical derivative is the mean of the values of a holomorphic
function at x ± iy. -/
theorem side_of {t : ℝ} (ht : 0 < t) {f g : ℝ → ℝ} (h : ∀ y, |y| < t → f y = g y) {F : ℂ → ℂ}
    (hF : ∀ w : ℂ, |w.im| < t → DifferentiableAt ℂ F w) {x a c : ℝ} (ha : F x = a)
    (hg : ∀ y : ℝ, |y| < t → HasDerivAt g (π * ((F (x + y * Complex.I) + F (x - y * Complex.I)) / 2).re) y)
    (hc : Tendsto (deriv g) (𝓝[<] t) (𝓝 (π * c))) : Side t f a c := by
  have k := fun L : ℝ => Main.deriv_of_eq_strip (L := L) ht h
  have D := fun y hy => (k 0).1 y _ hy (hg y hy)
  refine ⟨fun y hy => (D y hy).differentiableAt, ?_, (k _).2.1 hc⟩
  have c1 : ContinuousAt F (x:ℂ) := (hF x (by rw [Complex.ofReal_im, abs_zero]; exact ht)).continuousAt
  have p1 : Tendsto (fun y : ℝ => (x:ℂ) + y * Complex.I) (𝓝 0) (𝓝 (x:ℂ)) := by
    have h := (show Continuous fun y : ℝ => (x:ℂ) + y * Complex.I by fun_prop).tendsto 0
    rwa [Complex.ofReal_zero, zero_mul, add_zero] at h
  have p2 : Tendsto (fun y : ℝ => (x:ℂ) - y * Complex.I) (𝓝 0) (𝓝 (x:ℂ)) := by
    have h := (show Continuous fun y : ℝ => (x:ℂ) - y * Complex.I by fun_prop).tendsto 0
    rwa [Complex.ofReal_zero, zero_mul, sub_zero] at h
  have l := (Complex.continuous_re.tendsto _).comp (((c1.tendsto.comp p1).add (c1.tendsto.comp p2)).div_const 2)
  rw [ha, add_self_div_two, Complex.ofReal_re] at l
  refine (l.const_mul π).congr' ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (show |(0:ℝ)| < t by rwa [abs_zero])] with y hy
  exact (D y hy).deriv.symm

/-- The limits of the derivative of `vertexD` for the solution of (4.2), (4.3), in both regimes. -/
theorem normal_limits {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (M : Model X μ) {t b z : ℝ} (ht : 0 < t) {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) {I : ℕ → X → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0)
    (hs : ∀ n x, Side t (I (n+2) x) (M.XAx (holes l T) (n+2) x) (M.a (n+1) x - holes l T (n+1) x)) {j : ℕ} (hj : 1 ≤ j) :
    ∃ P N : X → ℝ, ∀ x, (P x = π * (M.a j x - holes l T j x - M.XAx (holes l T) (j+2) x) ∧
        N x = π * (M.XAx (holes l T) j x - (M.a j x - holes l T j x))) ∧
      Tendsto (deriv (vertexD t I j x)) (𝓝[>] 0) (𝓝 (P x)) ∧ Tendsto (deriv (vertexD t I j x)) (𝓝[<] 0) (𝓝 (N x)) ∧
      Tendsto (deriv (I (j+1) x)) (𝓝[<] t) (𝓝 (π * (M.a j x - holes l T j x))) ∧
      (P x - N x) / (2*π) = jumpX M (holes l T) j x ∧ (P x - N x) / (2*π) = T j x - holes l T j x := by
  have h3 : ∀ x, ∃ c, Side t (I j x) (M.XAx (holes l T) j x) c := fun x => by
    obtain rfl | ⟨n, rfl⟩ : j = 1 ∨ ∃ n, j = n + 2 := by
      rcases Nat.lt_or_ge 1 j with h | h
      exacts [Or.inr ⟨j - 2, by omega⟩, Or.inl (by omega)]
    · exact ⟨0, side_zero (h1 x) t⟩
    · exact ⟨_, hs n x⟩
  have h4 : ∀ x, Side t (I (j+1) x) (M.XAx (holes l T) (j+1) x) (M.a j x - holes l T j x) := fun x => by
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact hs n x
  have h5 : ∀ x, (π * (M.a j x - holes l T j x) - π * M.XAx (holes l T) (j+2) x -
      (π * M.XAx (holes l T) j x - π * (M.a j x - holes l T j x))) / (2*π) = jumpX M (holes l T) j x := fun x => by
    unfold jumpX; field_simp; ring
  refine ⟨fun x => π * (M.a j x - holes l T j x) - π * M.XAx (holes l T) (j+2) x,
    fun x => π * M.XAx (holes l T) j x - π * (M.a j x - holes l T j x),
    fun x => ⟨⟨(mul_sub _ _ _).symm, (mul_sub _ _ _).symm⟩, ?_⟩⟩
  obtain ⟨c, h6⟩ := h3 x
  obtain ⟨h7, h8⟩ := vertex_sides ht h6 (h4 x) (hs j x)
  exact ⟨h7, h8, (h4 x).2.2, h5 x, (h5 x).trans (Axis.jumpX_eq M hl hT hj x)⟩

/-! ### Δ = 1 -/

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ}

section Isotropic

/-- ∂_yI_{n+2}(x,y) at y = 0 and at y = 1⁻, Δ = 1. -/
theorem line_side {l T : ℕ → ℝ → ℝ} (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : DataLine (lineModel.XAx (holes l T)) I) (n : ℕ) (x : ℝ) :
    Side 1 (I (n+2) x) (lineModel.XAx (holes l T) (n+2) x) (lineModel.a (n+1) x - holes l T (n+1) x) := by
  obtain ⟨-, d2, d3⟩ := Axis.second_identity_isotropic hl hT
  obtain ⟨⟨F, f1, f2, f3⟩, f4⟩ := d3 n
  exact side_of one_pos (d2 I hI (n+1) x) f1 (f2 x) (fun y hy => (f3 x y hy).2) (f4 x).1

variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ} [∀ L, Nonempty (Sector L (m L))]
  (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)
  (hm : ∀ L, m L ≤ L)
  (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
  {φ : ℕ → ℕ} (hφ : StrictMono φ)
include hl hT hF hr hm hν hν' hn hz hφ

/-- **The jump of the normal derivative at an edge, Δ = 1** (10_axisroots.tex:143-161).  Let I_n be the functions (3.16), μ a weak
limit of the root measures, V its potential and μ_k its restriction to the height k.  For almost every (x,y), 0 < |y| < 1, and all
j ≥ 1, V(j-1+y) - V(j+1+y) is the function `vertexD` of lines 146-152.  For every j ≥ 1 and every x its derivative in y has limits
P(x) = π(CX_{j+1} - X_{j+2})(x) at 0⁺ and M(x) = π(X_j - CX_{j+1})(x) at 0⁻, and

  μ_{j-1} - μ_{j+1} = (P - M)/2π dx = ½(2CX_{j+1} - X_j - X_{j+2}) dx = ρ_j dx,

where X_n(x) = π⁻¹∂_yI_n(x,0), and CX_{j+1}(x) = a_j(x) - H_j(x) is the limit of π⁻¹∂_yI_{j+1}(x,y) at y = 1⁻. -/
theorem normal_isotropic {I : ℕ → ℝ → ℝ → ℝ} (hI : DataLine (lineModel.XAx (holes (l z b) (T z b))) I) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        (∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j → 0 < |p.2| → |p.2| < 1 →
          VL μ p.1 ((j:ℝ) - 1 + p.2) - VL μ p.1 ((j:ℝ) + 1 + p.2) = vertexD 1 I j p.1 p.2) ∧
        ∀ j : ℕ, 1 ≤ j → ∃ P M : ℝ → ℝ,
          (∀ A, MeasurableSet A → (lineX (mL μ) ((j:ℝ) - 1)).real A - (lineX (mL μ) ((j:ℝ) + 1)).real A =
            ∫ x in A, (P x - M x) / (2*π)) ∧
          ∀ x, (P x = π * (lineModel.a j x - holes (l z b) (T z b) j x - lineModel.XAx (holes (l z b) (T z b)) (j+2) x) ∧
              M x = π * (lineModel.XAx (holes (l z b) (T z b)) j x - (lineModel.a j x - holes (l z b) (T z b) j x))) ∧
            Tendsto (deriv (vertexD 1 I j x)) (𝓝[>] 0) (𝓝 (P x)) ∧ Tendsto (deriv (vertexD 1 I j x)) (𝓝[<] 0) (𝓝 (M x)) ∧
            Tendsto (deriv (I (j+1) x)) (𝓝[<] 1) (𝓝 (π * (lineModel.a j x - holes (l z b) (T z b) j x))) ∧
            (P x - M x) / (2*π) = jumpX lineModel (holes (l z b) (T z b)) j x ∧
            (P x - M x) / (2*π) = T z b j x - holes (l z b) (T z b) j x := by
  obtain ⟨ψ, hψ, h1⟩ := propagate_isotropic hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ hχ hμ => ?_⟩
  obtain ⟨c1, c2, c3⟩ := h2 χ μ hχ hμ
  have c2 := c2.trans (rho_sum_isotropic hl hT hν hν' hz).symm
  have hM := momentum_line hl hT hI
  refine ⟨(Axis.vertex_isotropic (hl z b) (hT z b) hM c1 c2 c3).mono fun p hp j hj h0 h3 => ?_, fun j hj => ?_⟩
  · obtain ⟨h4, h5⟩ := hp j hj
    obtain ⟨h6, h7⟩ := abs_lt.1 h3
    unfold vertexD
    by_cases h : p.2 < 0
    · rw [ite_eq_left h]; exact h4 h6 h
    · rw [ite_eq_right h]; exact h5 (lt_of_le_of_ne (not_lt.1 h) (Ne.symm (abs_pos.1 h0))) h7
  · have hs' : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
    have hl' := hl z b; have hT' := hT z b
    rw [← hs'] at hl' hT'
    obtain ⟨P, M, h5⟩ := normal_limits lineModel one_pos hl' hT' hI.one (line_side (hl z b) (hT z b) hI) hj
    exact ⟨P, M, fun A hA => by
      simp only [(h5 _).2.2.2.2.1]; exact ((Axis.axisjump_isotropic (hl z b) (hT z b) hM c1 c2 c3).1 j hj A hA).1, h5⟩
end Isotropic

/-! ### Δ > 1 -/

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ)

/-- ∂_yI_{n+2}(x,y) at y = 0 and at y = t⁻, t = arcosh Δ. -/
theorem circle_side {l T : ℕ → Circ → ℝ} (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) {I : ℕ → Circ → ℝ → ℝ}
    (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes l T)) I) (n : ℕ) (x : Circ) :
    Side (Real.arcosh Δ) (I (n+2) x) ((circleModel Δ hΔ).XAx (holes l T) (n+2) x)
      ((circleModel Δ hΔ).a (n+1) x - holes l T (n+1) x) := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨-, d2, d3⟩ := Axis.second_identity_easyAxis hΔ hl hT
  obtain ⟨⟨F, f1, f2, f3⟩, f4⟩ := d3 n
  exact side_of (Real.arcosh_pos hΔ) (d2 I hI (n+1) (v : Circ)) f1 (f2 v) (fun y hy => (f3 v y hy).2) (f4 (v : Circ)).1

variable {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool} [∀ L, Nonempty (Sector L (m L))]
  (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)
  (hm : ∀ L, m L ≤ L)
  (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
  {φ : ℕ → ℕ} (hφ : StrictMono φ)
include hΔ hl hT hF hr hm hν hν' hn hz hφ

/-- **The jump of the normal derivative at an edge, Δ > 1** (10_axisroots.tex:143-161), t = arcosh Δ.  Let I_n be the functions
(3.16), μ a weak limit of the root measures, V its potential and μ_k its restriction to the height kt.  For almost every (x,y),
0 < |y| < t, and all j ≥ 1, V((j-1)t+y) - V((j+1)t+y) is the function `vertexD` of lines 146-152.  For every j ≥ 1 and every x its
derivative in y has limits P(x) = π(CX_{j+1} - X_{j+2})(x) at 0⁺ and M(x) = π(X_j - CX_{j+1})(x) at 0⁻, and

  μ_{j-1} - μ_{j+1} = (P - M)/2π dx = ½(2CX_{j+1} - X_j - X_{j+2}) dx = ρ_j dx,

where X_n(x) = π⁻¹∂_yI_n(x,0), and CX_{j+1}(x) = a_j(x) - H_j(x) is the limit of π⁻¹∂_yI_{j+1}(x,y) at y = t⁻. -/
theorem normal_easyAxis {I : ℕ → Circ → ℝ → ℝ}
    (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes (l z b) (T z b))) I) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        (∀ᵐ p ∂((volume : Measure Circ).prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j → 0 < |p.2| → |p.2| < Real.arcosh Δ →
          VC μ p.1 (((j:ℝ) - 1) * Real.arcosh Δ + p.2) - VC μ p.1 (((j:ℝ) + 1) * Real.arcosh Δ + p.2) =
            vertexD (Real.arcosh Δ) I j p.1 p.2) ∧
        ∀ j : ℕ, 1 ≤ j → ∃ P M : Circ → ℝ,
          (∀ A, MeasurableSet A → (lineX (mC μ) (((j:ℝ) - 1) * Real.arcosh Δ)).real A -
            (lineX (mC μ) (((j:ℝ) + 1) * Real.arcosh Δ)).real A = ∫ x in A, (P x - M x) / (2*π)) ∧
          ∀ x, (P x = π * ((circleModel Δ hΔ).a j x - holes (l z b) (T z b) j x -
                (circleModel Δ hΔ).XAx (holes (l z b) (T z b)) (j+2) x) ∧
              M x = π * ((circleModel Δ hΔ).XAx (holes (l z b) (T z b)) j x -
                ((circleModel Δ hΔ).a j x - holes (l z b) (T z b) j x))) ∧
            Tendsto (deriv (vertexD (Real.arcosh Δ) I j x)) (𝓝[>] 0) (𝓝 (P x)) ∧
            Tendsto (deriv (vertexD (Real.arcosh Δ) I j x)) (𝓝[<] 0) (𝓝 (M x)) ∧
            Tendsto (deriv (I (j+1) x)) (𝓝[<] (Real.arcosh Δ))
              (𝓝 (π * ((circleModel Δ hΔ).a j x - holes (l z b) (T z b) j x))) ∧
            (P x - M x) / (2*π) = jumpX (circleModel Δ hΔ) (holes (l z b) (T z b)) j x ∧
            (P x - M x) / (2*π) = T z b j x - holes (l z b) (T z b) j x := by
  have ht := Real.arcosh_pos hΔ
  obtain ⟨ψ, hψ, h1⟩ := propagate_easyAxis hΔ hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ _ hχ hμ => ?_⟩
  obtain ⟨c1, c2, c3⟩ := h2 χ μ hχ hμ
  have c2 := c2.trans (rho_sum_easyAxis hΔ hl hT hν hν' hz).symm
  have hM := momentum_circle hΔ hl hT hI
  refine ⟨(Axis.vertex_easyAxis hΔ (hl z b) (hT z b) hM c1 c2 c3).mono fun p hp j hj h0 h3 => ?_, fun j hj => ?_⟩
  · obtain ⟨h4, h5⟩ := hp j hj
    obtain ⟨h6, h7⟩ := abs_lt.1 h3
    unfold vertexD
    by_cases h : p.2 < 0
    · rw [ite_eq_left h]; exact h4 h6 h
    · rw [ite_eq_right h]; exact h5 (lt_of_le_of_ne (not_lt.1 h) (Ne.symm (abs_pos.1 h0))) h7
  · obtain ⟨P, M, h5⟩ := normal_limits (circleModel Δ hΔ) ht (hl z b) (hT z b) hI.one (circle_side hΔ (hl z b) (hT z b) hI) hj
    exact ⟨P, M, fun A hA => by
      simp only [(h5 _).2.2.2.2.1]; exact ((Axis.axisjump_easyAxis hΔ (hl z b) (hT z b) hM c1 c2 c3).1 j hj A hA).1, h5⟩
end EasyAxis

#print axioms vertex_sides
#print axioms normal_isotropic
#print axioms normal_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
