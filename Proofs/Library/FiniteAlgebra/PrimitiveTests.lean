import XXZ.PhaseThreePrimitiveSpan

/-! Steps 26 §3 and 60 §1. A comparison family may be checked in the
algebra of the actual transfer coefficients at generic rational q.
The test matrices here are given after clearing denominators. -/

noncomputable section
open Polynomial Matrix Filter
namespace XXZ.Step61.Fixed
open Step22 Step33 Step37

namespace Comparison
variable {n : ℕ} {B : Family n}

def transferAlgebra (n : ℕ) (x : ℚ) :=
  Algebra.adjoin ℚ (Set.range fun j : ℕ =>
    (transferCoeff n j).map (Polynomial.evalRingHom x))

def Tests (B : Family n) : Prop :=
  ∀ᶠ q : ℚ in cofinite, ∀ j, test q B j ∈ transferAlgebra n (q+q⁻¹)

theorem mem_order_eval {x : ℚ} {M : Matrix (Word n) (Word n) ℚ}
    (h : M ∈ transferAlgebra n x) :
    ∃ A : order n, A.val.map (Polynomial.evalRingHom x) = M := by
  unfold transferAlgebra at h
  induction h using Algebra.adjoin_induction with
  | mem M h =>
    obtain ⟨j,rfl⟩ := h
    exact ⟨⟨_, transferCoeff_mem_order n j⟩, rfl⟩
  | algebraMap c =>
    refine ⟨⟨C c • 1, (order n).smul_mem _ (one_mem_orderOf (jointAlgebra n))⟩, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    by_cases h : i = j <;> simp [h]
  | add M N _ _ hM hN =>
    obtain ⟨A,rfl⟩ := hM
    obtain ⟨B,rfl⟩ := hN
    exact ⟨A+B, by ext; simp⟩
  | mul M N _ _ hM hN =>
    obtain ⟨A,rfl⟩ := hM
    obtain ⟨B,rfl⟩ := hN
    exact ⟨⟨_, mul_mem_orderOf (jointAlgebra n) A.property B.property⟩,
      Matrix.map_mul⟩

theorem Tests.inSpan (h : Tests B) (a : OrderBasis n) : InSpan a B := by
  filter_upwards [h] with q hq
  intro j
  obtain ⟨A,hA⟩ := mem_order_eval (hq j)
  let φ := Polynomial.evalRingHom (q+q⁻¹)
  apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
  refine ⟨fun i => φ (a.repr A i), ?_⟩
  rw [← hA]
  have he := congrArg (order n).subtype (a.sum_repr A)
  rw [map_sum] at he
  ext u v
  have e := congrArg (fun M => φ (M u v)) he
  simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] at e
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, value, matrices]
  exact e

theorem Tests.trailing_eq (h : Tests B) (hne : traceGram B ≠ 0)
    {a : OrderBasis n} (ha : PrimitiveCoordinates a) : ∃ t : ℤ, t ≠ 0 ∧
    ((traceGram B).trailingCoeff : ℚ) = (t : ℚ)^2 * (orderGram a).leadingCoeff :=
  (h.inSpan a).trailing_eq hne ha

end Comparison

def TestBound : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∃ B : Comparison.Family n,
    Comparison.Tests B ∧ traceGram B ≠ 0 ∧
    Real.log |((traceGram B).trailingCoeff : ℝ)| ≤
      C * dimR n * lengthR n * Real.log (2 * lengthR n)

theorem TestBound.spanBound (h : TestBound) : SpanBound := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨B,hB,hne,hlog⟩ := hn
  exact ⟨B,hne,hB.inSpan,hlog⟩

theorem TestBound.orderLeading (h : TestBound) : OrderLeadingBound :=
  h.spanBound.orderLeading

end XXZ.Step61.Fixed
