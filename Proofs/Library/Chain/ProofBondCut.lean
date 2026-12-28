import ProofBond

/-! Delete bonds outside the first l+2k+1 sites, with the insertion at
sites k through k+l. A set of k bonds misses one of k+1 nested cuts. -/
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

def radiusOf (k l : ℕ) (i : Fin R) : ℕ :=
  if i.val+1=R then k else if i.val < k then k-i.val-1 else i.val-(k+l)

def block (R k l j : ℕ) := (univ : Finset (Fin R)).filter fun i =>
  k ≤ i.val+j ∧ i.val ≤ k+l+j

theorem gap (T : Finset (Fin R)) (ht : T.card ≤ k) (l : ℕ) :
    ∃ j ≤ k, ∀ i ∈ T, radiusOf k l i ≠ j := by
  obtain ⟨j,hj,he⟩ := exists_mem_notMem_of_card_lt_card
    (show (T.image (radiusOf k l)).card < (range (k+1)).card by
      rw [card_range]; exact (card_image_le.trans ht).trans_lt k.lt_succ_self)
  exact ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),
    fun i hi eq => he (mem_image.mpr ⟨i,hi,eq⟩)⟩

theorem inside {j : ℕ} (hj : j ≤ k) (hn : l + 2*k + 2 < R)
    (i : Fin R) (hf : radiusOf k l i ≠ j) :
    (sites i ⊆ block R k l j ∧ i.val + 1 < l + 2*k + 1) ∨
    sites i ⊆ (block R k l j)ᶜ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show R ≠ 0 by omega)
  simp only [sites,insert_subset_iff,singleton_subset_iff,mem_compl,
    block,mem_filter,mem_univ,true_and,coe_finRotate]
  unfold radiusOf at hf
  split_ifs at * <;> simp only [Fin.ext_iff,Fin.val_last] at * <;> omega

theorem cancel_outside (z Δ : ℝ) (hs : supported S X)
    (hu : U.biUnion sites ⊆ S) (hv : V.biUnion sites ⊆ Sᶜ) :
    mean z Δ X (U ∪ V) =ᶠ[𝓝 0] mean z Δ X U := by
  have sep {i j : Fin R} (hi : i ∈ U) (hj : j ∈ V) :
      Disjoint (sites i) (sites j) :=
    disjoint_left.mpr fun x hx hy => mem_compl.mp (hv (mem_biUnion.mpr ⟨j,hj,hy⟩))
      (hu (mem_biUnion.mpr ⟨i,hi,hx⟩))
  apply cancel_insert z Δ hs hu hv
  · exact disjoint_left.mpr fun i hi hj =>
      disjoint_left.mp (sep hi hj) (show i ∈ sites i by simp [sites]) (by simp [sites])
  · refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨j,hj',hh⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hh).2.2 (sep hj' hj)

#print axioms inside
#print axioms cancel_outside
end XXZ.StringsIX.FiniteDifference.Bonds
end
