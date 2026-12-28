import StringsIX.ClusterIXUniform
import StringsIX.ClusterIXProduct
import StringsIX.VarIXUniform

/-! The two routes to clustering feed the same finite-size estimates.
One constant works for every parameter and every admissible family of
local operators, so the parameter may be chosen afresh at each length. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {H : Product.State}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {r : Bool} {X : (k : ℕ) → Physical (k+1)} {z : ℕ → ℂ}
variable {b w Δ B δ J : ℝ}

def Variance (H : Product.State) (r : Bool) (X : (k : ℕ) → Physical (k+1))
    (z : ℕ → ℂ) (δ M : ℝ) : Prop :=
  Summable z ∧ ∀ n : ℕ, 1 ≤ n → ∀ R : ℕ, R = cutoff (5/δ) n ∨ R = n →
    let S := root H n
    let Y := mainTerm (translates r X n) R (∑' k, z k)
    weighted S Y ≤ M * n * (1+Real.log n)^4 ∧
    weighted S Yᴴ ≤ M * n * (1+Real.log n)^4

theorem variance (hb : 0 ≤ B) (hd : 0 < δ) (hc : 1 ≤ C) (hg : 0 < γ)
    (hj : 16 * Bond.size b w Δ ≤ J)
    (hX : LocalReturns (freeExponent b w Δ) X B δ)
    (h₁ : OnePoint (freeExponent b w Δ) (translates r X) z C γ)
    (h₂ : ∀ n, TwoPoint (freeExponent b w Δ n) C γ) :
    Variance (freeExponent b w Δ) r X z δ (passCost B C γ δ J + 1) := by
  have ha := translates_inserted r X
  have hS := (hX.xxz hb hj ha).summable (free_self b w Δ) hd (zero_le_one.trans hc) hg h₁
  refine ⟨hS,?_⟩
  intro n hn R hR
  obtain ⟨hu,hv⟩ := xxz_at_length hn hb hd hc hg hj hX ha h₁ (h₂ n) hR
  have he : passCost B C γ δ J * n * (1+Real.log n)^4 ≤
      (passCost B C γ δ J + 1) * n * (1+Real.log n)^4 := by
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  exact ⟨hu.trans he,hv.trans he⟩

theorem Representation.fixed {F : Transfer E} (A : Representation (freeExponent b w Δ) r F D)
    (h : Approximation F C γ) (hD : 0 ≤ D) (hb : 0 ≤ B) (hd : 0 < δ) :
    let H := freeExponent b w Δ
    ∃ M : ℝ, 0 < M ∧ ∀ X, LocalReturns H X B δ →
      Variance H r X (bulkMean H (translates r X)) δ M := by
  obtain ⟨K,hK,hg,h₁,h₂⟩ := A.both (free_self b w Δ) h hD
  let J := 16 * Bond.size b w Δ
  have hp := passCost_nonneg B K γ δ J
  exact ⟨passCost B K γ δ J + 1,by positivity,fun X hx =>
    variance hb hd hK hg le_rfl hx (h₁ X hx.charge) h₂⟩

theorem product_variance (w Δ : ℝ) (hb : 0 ≤ B) (hd : 0 < δ) :
    let H := freeExponent 0 w Δ
    ∃ M : ℝ, 0 < M ∧ ∀ r X, LocalReturns H X B δ →
      Variance H r X (fun k => mean (H (k+1)) (X k)) δ M := by
  let J := 16 * Bond.size 0 w Δ
  have hp := passCost_nonneg B 1 1 δ J
  exact ⟨passCost B 1 1 δ J + 1,by positivity,fun s X hx =>
    variance hb hd le_rfl zero_lt_one le_rfl hx (product_one w Δ s X) (product_two w Δ)⟩

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  {coupling field anisotropy : T → ℝ} {V : T → Transfer E}
  [CompleteSpace E] [Nontrivial E]

/-- No dependence of M on X, the point t in the compact parameter set,
the length, or the choice of cutoff. -/
theorem Family.variance (h : Family V) (hD : 0 ≤ D) (hb : 0 ≤ B) (hd : 0 < δ)
    (hc : Continuous coupling) (hw : Continuous field) (ha : Continuous anisotropy)
    (A : ∀ t, Representation (freeExponent (coupling t) (field t) (anisotropy t)) r (V t) D) :
    ∃ M : ℝ, 0 < M ∧ ∀ t,
      let H := freeExponent (coupling t) (field t) (anisotropy t)
      ∀ X, LocalReturns H X B δ → Variance H r X (bulkMean H (translates r X)) δ M := by
  obtain ⟨J,hJ⟩ := compact_size hc hw ha
  obtain ⟨K,γ,hK,hg,hV⟩ := h.intervals (fun t =>
    free_self (coupling t) (field t) (anisotropy t)) hD A
  have hp := passCost_nonneg B K γ δ J
  refine ⟨passCost B K γ δ J + 1,by positivity,?_⟩
  intro t L X hx
  exact Cluster.variance hb hd hK hg (hJ t) hx ((hV t).1 X hx.charge) (hV t).2

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.variance
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.fixed
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.product_variance
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Family.variance
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
