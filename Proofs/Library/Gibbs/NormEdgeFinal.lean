import AnnalsGibbs.NormEdgeUniform
import AnnalsGibbs.NormScalarEntry
import AnnalsGibbs.NormPackPair
import AnnalsGibbs.ReorderPairControl

/-! Bounds on compact families including the last level [M+2]=0.
The coordinates here are on the quotient by the scalar matrices. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Filter Real
open scoped Matrix.Norms.L2Operator Topology
open Step61.Site.Fusion Step61.Site.Fusion.Spin.MetricForm.Line
open Product.PassNorm
set_option maxHeartbeats 1000000
variable {M : ℕ} {b : Bool} {X : Type} [TopologicalSpace X] [CompactSpace X]
  {a x y : X → ℝ}

theorem interior_compact (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ z, Admissible (M+1) b (a z) (y z)) (hne : ∀ z, x z ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ z, ∀ (n : ℕ) (p : Equiv.Perm (Fin n))
      (i j r v : Fin (M+2)) (k l : Product.ScalarQuotient.Coord (M+1)),
      let η := anisotropy (a z)
      let w := point (M+1) b (a z) (x z) (y z)
      ‖Product.U M η w p i j r v‖ + ‖Product.ScalarQuotient.entry (M+1) η w p k l‖ ≤ B := by
  obtain ⟨H,hH,hb⟩ := uniform_U (M:=M) (η:=fun z => anisotropy (a z))
    (v:=fun z => point (M+1) b (a z) (x z) (y z)) (Admissible.local_U ha hx hy h hne)
  refine ⟨H+2*H,by positivity,fun z n p i j r v k l => ?_⟩
  exact add_le_add (hb z n p i j r v) (Product.ScalarQuotient.norm_entry p (hb z n p) k l)

theorem interior_product {f : X → Data (M+1) (M+1)} (hf : Data.Family f)
    (hg : ∀ z, (f z).g = Spin.scalar (M+1) (f z).η (f z).v)
    (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ z, Admissible (M+1) b (a z) (y z)) (hne : ∀ z, x z ≠ 0)
    (hη : ∀ z, (f z).η = anisotropy (a z))
    (hv : ∀ z, (f z).v = point (M+1) b (a z) (x z) (y z)) :
    ∃ K : ℝ, ∀ z L, ‖(f z).normalizedProduct L‖ ≤ K := by
  obtain ⟨H,_,hb⟩ := uniform_U (M:=M) (η:=fun z => anisotropy (a z))
    (v:=fun z => point (M+1) b (a z) (x z) (y z)) (Admissible.local_U ha hx hy h hne)
  refine Interior.uniform_product_of_U (H:=H) hf ?_ hg ?_
  · intro z
    rw [hη]
    exact Product.Recovery.interior_nonzero (h z).positive
  intro z L r i j c d
  rw [hη,hv]
  exact hb z L (Product.order r L) i j c d

#print axioms interior_compact
#print axioms interior_product
end XXZ.AnnalsGibbs.Inversion.Reorder
end
