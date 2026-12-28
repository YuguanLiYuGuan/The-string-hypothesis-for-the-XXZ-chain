/-
The positive cone of real L² and Krein–Rutman for an operator with compact square.
-/
module

public import KR.Square
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section

open Filter Set Topology

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Multiplication by a nonnegative real preserves the almost-everywhere order. -/
theorem real_posSMulMono : PosSMulMono ℝ (Lp ℝ 2 μ) := by
  refine PosSMulMono.of_smul_nonneg fun c hc f hf ↦ ?_
  rw [← coeFn_nonneg] at hf ⊢
  filter_upwards [coeFn_smul c f, hf] with x hx hfx
  rw [hx, Pi.smul_apply]
  exact mul_nonneg hc hfx

attribute [local instance] real_posSMulMono

/-- The positive cone of real L² with the usual almost-everywhere order. -/
noncomputable def positiveCone (μ : Measure α) : ProperCone ℝ (Lp ℝ 2 μ) :=
  ProperCone.positive ℝ (Lp ℝ 2 μ)

theorem mem_positiveCone (f : Lp ℝ 2 μ) : f ∈ positiveCone μ ↔ 0 ≤ f := Iff.rfl

theorem mem_positiveCone_iff_ae (f : Lp ℝ 2 μ) :
    f ∈ positiveCone μ ↔ ∀ᵐ x ∂μ, 0 ≤ f x :=
  (coeFn_nonneg f).symm

theorem positiveCone_salient (μ : Measure α) :
    (positiveCone μ : ConvexCone ℝ (Lp ℝ 2 μ)).Salient :=
  ConvexCone.salient_positive

/-- Every real L² function is a difference of two nonnegative L² functions. -/
theorem span_positiveCone (μ : Measure α) :
    Submodule.span ℝ (positiveCone μ : Set (Lp ℝ 2 μ)) = ⊤ := by
  refine top_unique fun f _ ↦ ?_
  have hp : f⁺ ∈ positiveCone μ := (mem_positiveCone _).2 (posPart_nonneg f)
  have hn : f⁻ ∈ positiveCone μ := (mem_positiveCone _).2 (negPart_nonneg f)
  simpa only [posPart_sub_negPart] using
    (Submodule.span ℝ (positiveCone μ : Set (Lp ℝ 2 μ))).sub_mem
      (Submodule.subset_span hp) (Submodule.subset_span hn)

theorem dense_span_positiveCone (μ : Measure α) :
    Dense (Submodule.span ℝ (positiveCone μ : Set (Lp ℝ 2 μ)) : Set (Lp ℝ 2 μ)) := by
  rw [span_positiveCone, Submodule.top_coe]
  exact dense_univ

variable {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

/-- The Collatz–Wielandt lower bound follows by applying a positive functional to
`c ^ n • y ≤ (T ^ n) y` and comparing with the norms of the powers of `T`. -/
theorem le_gelfandRadius_of_smul_le
    (hT : ∀ x, 0 ≤ x → 0 ≤ T x) {y : Lp ℝ 2 μ} (hy : 0 ≤ y) (hy0 : y ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hcy : c • y ≤ T y) :
    c ≤ gelfandRadius T :=
  ProperCone.le_gelfandRadius_of_sub_smul_mem (positiveCone_salient μ)
    (T := T) (fun x hx ↦ hT x hx) hy hy0 hc (sub_nonneg.mpr hcy)

/-- Krein–Rutman on real L². A nonzero nonnegative `y` with `c • y ≤ T y`, `c > 0`,
supplies a positive lower bound on the radius. The operator itself need not be compact. -/
theorem exists_eigenvector_dual_of_compact_sq
    (hT₂ : IsCompactOperator (T ^ 2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (hT : ∀ x, 0 ≤ x → 0 ≤ T x) {y : Lp ℝ 2 μ} (hy : 0 ≤ y) (hy0 : y ≠ 0)
    {c : ℝ} (hc : 0 < c) (hcy : c • y ≤ T y) :
    c ≤ gelfandRadius T ∧ 0 < gelfandRadius T ∧
    (∃ x, 0 ≤ x ∧ x ≠ 0 ∧ T x = gelfandRadius T • x) ∧
    (∃ ℓ : StrongDual ℝ (Lp ℝ 2 μ), ℓ ≠ 0 ∧ (∀ x, 0 ≤ x → 0 ≤ ℓ x) ∧
      ℓ.comp T = gelfandRadius T • ℓ) ∧
    (gelfandRadius T ∈ spectrum ℝ T ∧ ∀ᶠ z in 𝓝[≠] gelfandRadius T, z ∉ spectrum ℝ T) ∧
    spectralRadius ℝ T = ENNReal.ofReal (gelfandRadius T) := by
  have hle := le_gelfandRadius_of_smul_le hT hy hy0 hc.le hcy
  have hr := hc.trans_le hle
  obtain ⟨⟨x, hx, hTx⟩, hdual, hspec⟩ :=
    ProperCone.exists_eigenvector_dual_of_compact_sq
      (positiveCone_salient μ) (dense_span_positiveCone μ) hT₂ (fun x hx ↦ hT x hx) hr
  obtain ⟨hmem, hx0⟩ := Module.End.hasEigenvector_iff.mp hTx
  exact ⟨hle, hr, ⟨x, hx, hx0, Module.End.mem_eigenspace_iff.mp hmem⟩, hdual, hspec⟩

end MeasureTheory.Lp
