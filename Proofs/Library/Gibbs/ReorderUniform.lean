import AnnalsGibbs.NormUniform
import AnnalsGibbs.ReorderPair
import AnnalsGibbs.ReorderPairCompact

/-! Compact parameter sets in Section 3. No input about the norm of
the product, its quotient, or eigenvectors is used for these bounds. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Filter Real
open scoped Matrix.Norms.L2Operator Topology
open Step61.Site.Fusion Step61.Site.Fusion.Spin.MetricForm.Line
open Product.PassNorm
set_option maxHeartbeats 1000000
variable {M : ℕ} {b : Bool} {X : Type} [TopologicalSpace X] [CompactSpace X]
  {a x y : X → ℝ}

theorem operator_compact (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ z, Valid (M+1) b (a z) (y z)) (hne : ∀ z, x z ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ z, ∀ (n : ℕ) (p : Equiv.Perm (Fin n))
      (i j r v : Fin (M+2)) (k l : Product.Index M),
      let η := anisotropy (a z)
      let w := point (M+1) b (a z) (x z) (y z)
      ‖Product.U M η w p i j r v‖ + ‖Product.entry M η w p k l‖ ≤ B := by
  let P := fun (z : X) (B _ : ℝ) => ∀ (n : ℕ) (p : Equiv.Perm (Fin n))
      (i j r v : Fin (M+2)) (k l : Product.Index M),
      let η := anisotropy (a z)
      let w := point (M+1) b (a z) (x z) (y z)
      ‖Product.U M η w p i j r v‖ + ‖Product.entry M η w p k l‖ ≤ B
  have he : ∀ s, ∃ B γ, 0 < B ∧ 0 < γ ∧ ∀ᶠ t in 𝓝 s, P t B γ := by
    intro s
    obtain ⟨B,hB,hc⟩ := operator_local ha hx hy h hne s
    exact ⟨B,1,hB,one_pos,hc⟩
  obtain ⟨B,_,hB,_,hc⟩ := compact_constants (P:=P)
    (fun _ _ _ _ _ _ hi _ hp n p i j r v k l => (hp n p i j r v k l).trans hi) he
  exact ⟨B,hB,hc⟩

theorem regular_product {f : X → Data (M+1) (M+1)} (hf : Data.Family f)
    (hg : ∀ z, (f z).g = Spin.scalar (M+1) (f z).η (f z).v)
    (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ z, Valid (M+1) b (a z) (y z)) (hne : ∀ z, x z ≠ 0)
    (hη : ∀ z, (f z).η = anisotropy (a z))
    (hv : ∀ z, (f z).v = point (M+1) b (a z) (x z) (y z)) :
    ∃ K : ℝ, ∀ z L, ‖(f z).normalizedProduct L‖ ≤ K := by
  obtain ⟨B,_,hb⟩ := operator_compact ha hx hy h hne
  refine uniform_product_of_U (H:=B) hf ?_ hg ?_
  · intro z
    rw [hη]
    exact (strip ha hx hy h hne).regular z
  intro z L r i j c d
  rw [hη,hv]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans
    (hb z L (Product.order r L) i j c d (0,0) (0,0))

#print axioms operator_compact
#print axioms regular_product
end XXZ.AnnalsGibbs.Inversion.Reorder
end
