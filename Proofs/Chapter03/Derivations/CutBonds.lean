import ProofBondLocal
import ProofPressure

/-! At fixed order only a bounded number of bonds near the cut can
change their local derivatives. The bound on the total is opening_cost. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Filter Metric
open scoped Topology
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond Matrix XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {m k : ℕ}

theorem opening_interior (z Δ : ℝ) (hl : 2*k+2 ≤ m)
    {X : Product.Physical (m+1)} (hs : supported (block (m+1) k (m-2*k-2) 0) X)
    (w : Fin (m+1) → ℂ) :
    iteratedDeriv k (fun x : ℂ => mean z Δ X univ (x • w)) 0 =
      iteratedDeriv k (fun x : ℂ => mean z Δ X (Pressure.interval m) (x • w)) 0 := by
  refine sparse (analytic_mean ..) (analytic_mean ..) ?_ w
  intro T ht
  rw [mask_mean,mask_mean,univ_inter]
  obtain ⟨j,hj,he⟩ := gap T ht (m-2*k-2)
  have ha : supported (block (m+1) k (m-2*k-2) j) X := by
    intro i hi
    apply hs i
    simp only [block,mem_filter,mem_univ,true_and] at *
    omega
  apply drop_outer z Δ ha
  intro i hi
  rcases inside hj (by omega) i (he i hi) with h|h
  · refine .inl ⟨h.1, ?_⟩
    simp only [Pressure.interval, mem_erase, mem_univ, and_true]
    intro heq
    have hi := h.2
    rw [heq, Fin.val_last] at hi
    omega
  exact .inr h

def cutSet (m k : ℕ) := (univ : Finset (Fin (m+1))).filter fun i =>
  i.val < k ∨ m < i.val + k + 3

theorem cut_card (m k : ℕ) : (cutSet m k).card ≤ 2*k+3 := by
  let j := fun i : Fin (m+1) => if i.val < k then i.val else k + (m-i.val)
  have h : Set.InjOn j ↑(cutSet m k) := by
    intro x _ y _ e
    apply Fin.ext
    unfold j at e
    split_ifs at e <;> omega
  rw [← card_image_of_injOn h, ← card_range (2*k+3)]
  apply card_le_card
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  have he := (mem_filter.mp hi).2
  rw [mem_range]
  unfold j
  split <;> omega

theorem opening_local (z Δ : ℝ) (hl : 2*k+2 ≤ m)
    (i : Fin (m+1)) (hi : i ∉ cutSet m k) (w : Fin (m+1) → ℂ) :
    iteratedDeriv k (fun x : ℂ => mean z Δ (unitTerm Δ i) univ (x • w)) 0 =
      iteratedDeriv k (fun x : ℂ => mean z Δ (unitTerm Δ i) (Pressure.interval m) (x • w)) 0 := by
  apply opening_interior z Δ hl
  intro j hj
  apply unitTerm_away
  intro h
  apply hj
  simp only [cutSet,mem_filter,mem_univ,true_and,not_or] at hi
  simp only [sites,mem_insert,mem_singleton] at h
  simp only [block,mem_filter,mem_univ,true_and]
  rcases h with e|e
  · rw [e]; omega
  · rw [e, coe_finRotate]; split_ifs <;> simp only [Fin.ext_iff,Fin.val_last] at * <;> omega

#print axioms opening_local
#print axioms cut_card
end XXZ.StringsIX.FiniteDifference.Bonds
