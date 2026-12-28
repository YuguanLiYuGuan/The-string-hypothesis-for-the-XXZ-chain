import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic

/-! The support of a periodic bond and the degree of the interaction
graph. We omit length two, where the same support occurs twice. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Finset
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}

def sites (i : Fin R) : Finset (Fin R) := {i,finRotate R i}

def touching (s : Fin R → Finset (Fin R)) (i : Fin R) :=
  univ.filter fun j => j ≠ i ∧ ¬Disjoint (s i) (s j)

theorem different (hR : 2 ≤ R) (i : Fin R) : i.val ≠ (finRotate R i).val := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show R ≠ 0 by omega)
  rw [coe_finRotate]
  split_ifs with e
  · simp only [e,Fin.val_last]
    omega
  omega

theorem no_return (hR : 3 ≤ R) (i : Fin R) : i ≠ finRotate R (finRotate R i) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show R ≠ 0 by omega)
  intro e
  have h := congrArg Fin.val e
  by_cases ha : i = Fin.last m
  · rw [ha,Fin.val_last,finRotate_last,coe_finRotate,Fin.val_zero] at h
    split at h <;> omega
  by_cases hb : finRotate m.succ i = Fin.last m
  · rw [hb,finRotate_last,Fin.val_zero] at h
    have hj := congrArg Fin.val hb
    rw [Fin.val_last,coe_finRotate_of_ne_last ha] at hj
    omega
  rw [coe_finRotate_of_ne_last hb,coe_finRotate_of_ne_last ha] at h
  omega

theorem two_sites_per_bond (hR : 2 ≤ R) (i : Fin R) : (sites i).card = 2 :=
  card_pair (fun h => different hR i (congrArg Fin.val h))

theorem distinct_bonds (hR : 3 ≤ R) : Function.Injective (sites (R:=R)) := by
  intro i j e
  have hi : i ∈ sites j := e ▸ (by simp [sites] : i ∈ sites i)
  have hj : j ∈ sites i := e.symm ▸ (by simp [sites] : j ∈ sites j)
  rw [sites,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|ha
  · rfl
  rcases hj with hb|hb
  · exact hb.symm
  exact False.elim (no_return hR i (ha.trans (congrArg (finRotate R) hb)))

theorem neighbours (i : Fin R) :
    touching sites i ⊆ {(finRotate R).symm i,finRotate R i} := by
  intro j hj0
  obtain ⟨_,hne,hover⟩ := mem_filter.mp hj0
  obtain ⟨k,hi,hj⟩ := not_disjoint_iff.mp hover
  simp only [sites,mem_insert,mem_singleton] at hi hj ⊢
  rcases hi with ha|ha
  · subst k
    rcases hj with he|he
    · exact False.elim (hne he.symm)
    exact Or.inl ((finRotate R).eq_symm_apply.mpr he.symm)
  rcases hj with rfl|hb
  · exact Or.inr ha
  exact False.elim (hne ((finRotate R).injective (hb.symm.trans ha)))

theorem degree (i : Fin R) : (touching sites i).card ≤ 2 := by
  refine (card_le_card (neighbours i)).trans ?_
  exact (card_insert_le _ _).trans (by simp)

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.different
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.no_return
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.two_sites_per_bond
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.distinct_bonds
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.neighbours
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.degree
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end
