import StringsIX.ClusterIXProjection
import StringsIX.ClusterIXFlow
import StringsIX.ClusterIXBasis

/-! The insertion constants on a compact family follow from the four
continuous single-site maps and the maps between the two spaces.
No continuity of spectral projections or of arbitrarily long
insertions is an input. -/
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
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {ι : Type*} [TopologicalSpace ι]
variable {V : ι → Transfer E} {U : ι → Flow E G}

structure ContinuousSites (U : ι → Flow E G) : Prop where
  site : ∀ a b, Continuous fun t => (U t).site a b
  inc : Continuous fun t => (U t).inc
  res : Continuous fun t => (U t).res

theorem Flow.bound (W : Flow E G) :
    ∃ D : ℝ, 0 ≤ D ∧ (∀ a b, ‖W.site a b‖ ≤ D) ∧ ‖W.res‖ * ‖W.inc‖ ≤ D := by
  let L := ∑ a : Bool, ∑ b : Bool, ‖W.site a b‖
  let M := ‖W.res‖ * ‖W.inc‖
  refine ⟨max L M,le_max_of_le_right (by unfold M;positivity),?_,le_max_right _ _⟩
  intro a b
  have hx : ‖W.site a b‖ ≤ ∑ j, ‖W.site a j‖ :=
    single_le_sum (fun _ _ => norm_nonneg _) (mem_univ b)
  have hy : (∑ j, ‖W.site a j‖) ≤ L :=
    single_le_sum (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ a)
  exact (hx.trans hy).trans (le_max_left _ _)

namespace ContinuousSites

theorem transfer (h : ContinuousSites U) :
    Continuous fun t => (U t).transfer := by
  unfold Flow.transfer
  exact continuous_finsetSum _ fun a _ => h.res.clm_comp ((h.site a a).clm_comp h.inc)

theorem family [CompleteSpace E] (h : ContinuousSites U)
    (ht : ∀ t, (U t).transfer = (V t).T)
    (hl : Continuous fun t => (V t).left) (hr : Continuous fun t => (V t).right)
    (hg : ∀ t, Gap (V t)) : Family V := by
  apply family_of_continuous _ hl hr hg
  have he : (fun t => (U t).transfer) = (fun t => (V t).T) := funext ht
  rw [←he]
  exact h.transfer

theorem bound [CompactSpace ι] (h : ContinuousSites U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t,
      (∀ a b, ‖(U t).site a b‖ ≤ D) ∧ ‖(U t).res‖ * ‖(U t).inc‖ ≤ D := by
  let s (a b : Bool) : C(ι,G →L[ℂ] G) := ⟨_,h.site a b⟩
  let i : C(ι,E →L[ℂ] G) := ⟨_,h.inc⟩
  let r : C(ι,G →L[ℂ] E) := ⟨_,h.res⟩
  let L := ∑ a : Bool, ∑ b : Bool, ‖s a b‖
  let M := ‖r‖ * ‖i‖
  refine ⟨max L M,le_max_of_le_right (by unfold M;positivity),fun t => ⟨?_,?_⟩⟩
  · intro a b
    have hx : ‖s a b‖ ≤ ∑ j, ‖s a j‖ :=
      single_le_sum (f:=fun j => ‖s a j‖) (fun j _ => norm_nonneg (s a j)) (mem_univ b)
    have hy : (∑ j, ‖s a j‖) ≤ L :=
      single_le_sum (f:=fun i => ∑ j, ‖s i j‖)
        (fun i _ => sum_nonneg fun j _ => norm_nonneg (s i j)) (mem_univ a)
    exact ((s a b).norm_coe_le_norm t).trans ((hx.trans hy).trans (le_max_left _ _))
  exact (mul_le_mul (r.norm_coe_le_norm t) (i.norm_coe_le_norm t)
    (norm_nonneg _) (norm_nonneg _)).trans (le_max_right _ _)

theorem block (h : ContinuousSites U) (x y : Bits d) :
    Continuous fun t => (U t).block x y := by
  have hw (n : ℕ) (x y : Bits n) : Continuous fun t => (U t).word x y := by
    induction n with
    | zero => simp only [Flow.word_nil]; exact continuous_const
    | succ n ih =>
      simp only [Flow.word_cons]
      exact (h.site _ _).mul (ih _ _)
  exact h.res.clm_comp ((hw d x y).clm_comp h.inc)

theorem operator (h : ContinuousSites U) (X : Physical d) :
    Continuous fun t => assemble (U t).block X := by
  unfold assemble
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    (continuous_const (y:=X x y)).smul (h.block x y)

end ContinuousSites

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.bound
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.ContinuousSites.transfer
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.ContinuousSites.family
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.ContinuousSites.bound
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.ContinuousSites.block
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.ContinuousSites.operator
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
