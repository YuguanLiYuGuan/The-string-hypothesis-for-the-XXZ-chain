import XXZ.PhaseThreeOddSplit
import XXZ.PhaseThreeBondExp

/-! Fixed angle §3, equation (5). Within a parity class the local
operators commute. Concatenating the two lists uses every bond once,
so only the diagonal terms survive in each diagonal entry. -/

noncomputable section
open Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37
variable {n : ℕ}

private theorem exp_product (J : Finset (Fin (2*n-1)))
    (hp : ∀ j ∈ J, ∀ k ∈ J, j.val % 2 = k.val % 2) :
    exp (β • positiveBonds J) =
      (J.toList.map fun j => exp (β • bondMat j (1/2) 1)).prod := by
  let f := fun j : Fin (2*n-1) => β • bondMat j (1/2) 1
  have hc : (J.toList.toFinset : Set (Fin (2*n-1))).Pairwise
      (fun j k => Commute (f j) (f k)) := by
    rw [Finset.toList_toFinset]
    intro j hj k hk hne
    have he := hp j hj k hk
    have hval : j.val ≠ k.val := fun e => hne (Fin.ext e)
    have hgap : j.val + 1 < k.val ∨ k.val + 1 < j.val := by omega
    exact ((bondMat_commute j k (1/2) 1 (1/2) 1 hgap).smul_left β).smul_right β
  have hs : β • positiveBonds J = ∑ j ∈ J.toList.toFinset, f j := by
    rw [positiveBonds, Finset.smul_sum, Finset.toList_toFinset]
  rw [hs, Matrix.exp_sum_of_commute _ _ hc]
  exact Finset.noncommProd_toFinset J.toList (fun i => exp (f i))
    (fun _ hi _ hj _ => (hc.forall₂ hi hj).exp) J.nodup_toList

theorem parity_diag (s : Word n) :
    (exp (β • positiveBonds (odds n)) * exp (β • positiveBonds (evens n))) s s =
      (97/48:ℝ)^domainWallCount s := by
  have ho (j) (hj : j ∈ odds n) (k) (hk : k ∈ odds n) : j.val % 2 = k.val % 2 :=
    (Nat.odd_iff.mp (mem_filter.mp hj).2).trans (Nat.odd_iff.mp (mem_filter.mp hk).2).symm
  have he (j) (hj : j ∈ evens n) (k) (hk : k ∈ evens n) : j.val % 2 = k.val % 2 :=
    (Nat.even_iff.mp (mem_filter.mp hj).2).trans (Nat.even_iff.mp (mem_filter.mp hk).2).symm
  have hl : ((odds n).toList ++ (evens n).toList).Nodup := by
    refine List.Nodup.append (nodup_toList _) (nodup_toList _) ?_
    intro j hj hk
    exact Finset.disjoint_left.mp (parity_disjoint n) (mem_toList.mp hj) (mem_toList.mp hk)
  let P := fun j : Fin (2*n-1) => exp (β • bondMat j (1/2) 1)
  have h := no_exchange_product P bondExp_off _ hl s
  rw [List.map_append, List.prod_append, List.map_append, List.prod_append,
    Finset.prod_map_toList, Finset.prod_map_toList, ← Finset.prod_union (parity_disjoint n),
    parity_union] at h
  rw [exp_product _ ho, exp_product _ he, h, domainWallCount_eq_flips,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold P
  rw [bondExp_diag]
  by_cases ht : fo_flip s j = s <;> simp [ht]

end XXZ.Step61.Fixed
