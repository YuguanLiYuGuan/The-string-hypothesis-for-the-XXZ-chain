import ProofBondCut
import ProofBondJet

/-! Linked cluster cancellation for a fixed insertion, in periodic volume R.
For k derivatives only a buffer of k sites on either side is needed. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Filter Metric
open scoped Topology
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond Matrix XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {R k l : ℕ} {U V S : Finset (Fin R)} {X : Product.Physical R}

theorem mask_mean (z Δ : ℝ) (X : Product.Physical R) (U T : Finset (Fin R)) :
    mean z Δ X U ∘ restrictBonds T = mean z Δ X (U ∩ T) := by
  funext w
  have h : H Δ U (restrictBonds T w) = H Δ (U ∩ T) w := by
    simp only [H,mask]
    rw [← Finset.filter_mem_eq_inter,Finset.sum_filter]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  simp only [Function.comp_apply,mean,Z,h]

theorem drop_outer (z Δ : ℝ) (hs : supported S X) {T C : Finset (Fin R)}
    (hsep : ∀ i ∈ T, (sites i ⊆ S ∧ i ∈ C) ∨ sites i ⊆ Sᶜ) :
    mean z Δ X T =ᶠ[𝓝 0] mean z Δ X (C ∩ T) := by
  let A := T.filter fun i => sites i ⊆ S
  have ha : A.biUnion sites ⊆ S := by
    intro i hi
    obtain ⟨j,hj,hh⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hj).2 hh
  have hc : A ⊆ C ∩ T := by
    intro i hi
    obtain ⟨ht,he⟩ := mem_filter.mp hi
    refine mem_inter.mpr ⟨?_,ht⟩
    rcases hsep i ht with h|h
    · exact h.2
    · exact False.elim (mem_compl.mp (h (show i ∈ sites i by simp [sites])) (he (by simp [sites])))
  have h (B : Finset (Fin R)) (ht : B ⊆ T) (hb : A ⊆ B) :
      mean z Δ X B =ᶠ[𝓝 0] mean z Δ X A := by
    have hv : (B \ A).biUnion sites ⊆ Sᶜ := by
      intro i hi
      obtain ⟨j,hj,hh⟩ := mem_biUnion.mp hi
      obtain ⟨he,hn⟩ := mem_sdiff.mp hj
      rcases hsep j (ht he) with h|h
      · exact False.elim (hn (mem_filter.mpr ⟨ht he,h.1⟩))
      · exact h hh
    simpa only [union_sdiff_of_subset hb] using cancel_outside z Δ hs ha hv
  exact (h T Subset.rfl (filter_subset _ _)).trans (h _ inter_subset_right hc).symm

theorem analytic_mean (z Δ : ℝ) (X : Product.Physical R) (U : Finset (Fin R)) :
    AnalyticAt ℂ (mean z Δ X U) 0 := by
  have ha : AnalyticAt ℂ (H Δ U) 0 := by
    unfold H
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin R => ℂ) i).analyticAt _).smul analyticAt_const
  have hb := (NormedSpace.exp_analytic _).comp ha
  have hc (f : (Fin R → ℂ) → Product.Physical R) (hf : AnalyticAt ℂ f 0) :
      AnalyticAt ℂ (fun w => expected z (f w)) 0 := by
    unfold expected
    refine Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ?_
    exact ((Matrix.entryLinearMap ℂ ℂ i i).toContinuousLinearMap.analyticAt _).comp hf
  exact (hc _ ((analyticAt_const (v:=X)).mul hb)).div (hc _ hb)
    (show Z z Δ U 0 ≠ 0 by simp [Z,H,eval_zero])

theorem buffer (z Δ : ℝ) (hn : l + 2*k + 2 < R)
    (hs : supported (block R k l 0) X) (w : Fin R → ℂ) :
    iteratedDeriv k (fun x : ℂ => mean z Δ X univ (x • w)) 0 =
      iteratedDeriv k (fun x : ℂ =>
        mean z Δ X (univ.filter fun i => i.val+1 < l + 2*k + 1) (x • w)) 0 := by
  refine sparse (analytic_mean ..) (analytic_mean ..) ?_ w
  intro T ht
  rw [mask_mean,mask_mean,univ_inter]
  obtain ⟨j,hj,he⟩ := gap T ht l
  have ha : supported (block R k l j) X := by
    intro i hi
    apply hs i
    simp only [block,mem_filter,mem_univ,true_and] at *
    omega
  apply drop_outer z Δ ha
  intro i hi
  simpa only [mem_filter,mem_univ,true_and] using inside hj hn i (he i hi)

#print axioms buffer
end XXZ.StringsIX.FiniteDifference.Bonds
end
