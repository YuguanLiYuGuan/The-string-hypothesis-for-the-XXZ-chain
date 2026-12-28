import Bridge.StepsNormDerAxis
import Bridge.StepsNormDerPlane
import Bridge.StepsRate

/-! The norm of a shifted product and its first derivative, with
constants chosen before the coefficients. Adapted from
Bridge/StepsNormDerAxis.lean lines 41–86. -/
set_option maxHeartbeats 950000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff lifted)
open Inversion.Reorder.Fusion
open Inversion.Reorder (op norm_op State)
open Gibbs.Bond (liftVector lift_unit)
open Q.Generic (spinBasis)
open StringsIX.Resonance.Opp (Aux)
open StringsIX.Resonance.Opp.General (scale scale_cast)
open AxPass (localF scalarF passR ringR ringCost lOpen rOpen)

namespace CompactSplit

theorem ring_bounds {T : Type} [Fintype T] {φ : ℂ → ℂ} {M : ℕ} {η c : ℂ} {U W : Set ℂ} (per : Bool)
    (l r : T → Aux M × Aux M) (hU : IsOpen U) (hc : c ≠ 0) (hφ : ∀ v, AnalyticAt ℂ φ v) (hW : IsOpen W) {v : ℂ → ℂ}
    (hv : Continuous v) (hUW : ∀ ζ ∈ U, v ζ ∈ W) (hg : ∀ u ∈ W, scalarF φ M η u ≠ 0)
    (hs : ∀ ζ ∈ U, StringsIX.Returns.Smooth (localF φ M η (v ζ)))
    (hp : ∀ ζ₀ ∈ U, ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ζ₀, ∀ n i j, ‖passR (localF φ M η (v ζ)) n false 0 i j‖ ≤ C)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {C₃ : ℝ} (h3 : 0 ≤ C₃) :
    ∃ C : ℝ, ∀ {Ω : ℕ → Type} {a : T → ℂ → ℂ → ℂ} (ha : ∀ t, AxPass.Reg W (a t))
    (_h : ∀ ζ ∈ K, ∀ t, ‖a t (v ζ) 0‖ + ‖deriv (a t (v ζ)) 0‖ ≤ C₃)
    (ψ : ∀ L, Ω L → State L) (hψ : ∀ L ω, ‖ψ L ω‖ = 1) {A₀ A₁ : ∀ L, Ω L → ℂ → ℂ} {D : ℕ → ℂ → ℂ}
    (hA₀ : ∀ L ω, DifferentiableOn ℂ (A₀ L ω) U) (hA₁ : ∀ L ω, DifferentiableOn ℂ (A₁ L ω) U)
    (hring : ∀ ζ ∈ U, ∀ L ω, ∀ᶠ y in 𝓝 (0:ℂ), (ringR per (localF φ M η (v ζ)) (fun t => a t (v ζ)) l r L (2*c*y)).mulVec
      (ψ L ω).ofLp = (A₁ L ω (ζ+y) * A₀ L ω (ζ-y) / D L ζ) • (ψ L ω).ofLp),
    ∀ ζ ∈ K, ∀ L ω, ‖A₀ L ω ζ * A₁ L ω ζ / D L ζ‖ ≤ C ∧
      ‖StringsIX.SplitIX.difference (scale per L) (A₀ L ω) (A₁ L ω) (D L) ζ‖ ≤ C := by
  obtain ⟨d,H⟩ := compact_const hK (P:=fun d ζ =>
    (∀ n i j, ‖passR (localF φ M η (v ζ)) n false 0 i j‖ ≤ d) ∧
      ∑ i, ∑ j, ‖AxPass.derC (localF φ M η (v ζ)) 0 1 false i j‖ ≤ d)
    (fun _ _ _ hd h => ⟨fun n i j => (h.1 n i j).trans hd,h.2.trans hd⟩)
    (fun ζ hζ => by
      obtain ⟨C,h⟩ := hp ζ (hKU hζ)
      obtain ⟨D,_,h'⟩ := AxPass.der_bounded hφ hg hW hv.continuousAt (hUW ζ (hKU hζ))
      refine ⟨max C D,?_⟩
      filter_upwards [h,h'] with w hw hw'
      exact ⟨fun n i j => (hw n i j).trans (le_max_left _ _),hw'.trans (le_max_right _ _)⟩)
  let R := |d|+C₃
  let B := ∑ _ : T, C₃*((R+1)*R)
  refine ⟨max B (‖c‖ * ringCost T R R R), ?_⟩
  intro Ω a ha _h ψ hψ A₀ A₁ D hA₀ hA₁ hring ζ hz L ω
  have hζ := hKU hz
  have k1 : ∀ n i j, ‖passR (localF φ M η (v ζ)) n false 0 i j‖ ≤ R :=
    fun n i j => (H ζ hz).1 n i j |>.trans ((le_abs_self _).trans (le_add_of_nonneg_right h3))
  have k2 := (H ζ hz).2.trans ((le_abs_self _).trans (le_add_of_nonneg_right h3))
  have k3 := _h ζ hz
  have hC : 0 ≤ R := by unfold R; positivity
  constructor
  · apply le_trans _ (le_max_left _ _)
    have he := (hring ζ hζ L ω).self_of_nhds
    simp only [mul_zero, add_zero, sub_zero,mul_comm (A₁ L ω ζ) (A₀ L ω ζ)] at he
    refine Inversion.eigen_bound (P:=op (ringR per (localF φ M η (v ζ))
      (fun t => a t (v ζ)) l r L 0)) (hψ L ω) (congrArg (WithLp.toLp 2) he)
      ((norm_op _).le.trans ?_)
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun t _ => ?_
    rw [norm_smul]
    exact mul_le_mul ((le_add_of_nonneg_right (norm_nonneg _)).trans (k3 t))
      ((norm_mul_le _ _).trans (mul_le_mul (AxPass.backR_norm per k1 L _)
        (k1 L _ _) (norm_nonneg _) (by positivity))) (norm_nonneg _) h3
  · apply le_trans _ (le_max_right _ _)
    have hd : ∀ t, DifferentiableAt ℂ (a t (v ζ)) 0 := fun t => (ha t).diff _ (hUW ζ hζ)
    obtain ⟨-, x, j1, j2⟩ := AxPass.difference_action hc (S := ringR per (localF φ M η (v ζ)) (fun t => a t (v ζ)) l r L)
      (A := A₀ L ω) (B := A₁ L ω) (D := D L) (fun x y => AxPass.ring_diff per l r (hs ζ hζ) hd L x y)
      ((hA₀ L ω ζ hζ).differentiableAt (hU.mem_nhds hζ)) ((hA₁ L ω ζ hζ).differentiableAt (hU.mem_nhds hζ)) (hring ζ hζ L ω)
    have hcost : 0 ≤ ringCost T R R R := by unfold ringCost; positivity

    rcases Nat.eq_zero_or_pos L with rfl | hL
    · rw [j2, scale_cast, Nat.cast_zero, mul_zero, div_zero, norm_zero]
      positivity
    · have i1 := AxPass.ring_norm (C := R) (D := R) (W := R) per l r (hs ζ hζ) hd
        k1 hC k2 (fun t => (k3 t).trans (le_add_of_nonneg_left (abs_nonneg d))) hL
      have i2 := Inversion.eigen_bound (P := op (StringsIX.Resonance.derivM
        (ringR per (localF φ M η (v ζ)) (fun t => a t (v ζ)) l r L))) (hψ L ω) (congrArg (WithLp.toLp 2) j1)
        ((norm_op _).le.trans i1)
      have hL' : (0:ℝ) < L := by exact_mod_cast hL
      have hm := AxPass.one_le_mult per
      rw [j2, scale_cast, norm_div, norm_mul, norm_mul, Complex.norm_natCast, div_le_iff₀ (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left (i2.trans ?_) (norm_nonneg c)
      gcongr
      exact le_mul_of_one_le_left hL'.le hm
#print axioms ring_bounds
end CompactSplit
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
