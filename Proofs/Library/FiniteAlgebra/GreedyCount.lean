import XXZ.PhaseThreeGreedy
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Counting the selected products in the inversion relations.
Multiplication by a missing variable need not preserve independence,
but deleting a variable does preserve the selection. -/
open Matrix Finset
noncomputable section
namespace XXZ.Step37.Reduce.Greedy
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L i : ℕ} {B : ℕ → Matrix ι ι ℂ} {x : ℂ}

abbrev Members (L : ℕ) (B : ℕ → Matrix ι ι ℂ) := ↥(good L B)
def select (L : ℕ) (B : ℕ → Matrix ι ι ℂ) (s : Members L B) := word B (indices s.val)
def valence (s : Finset ℕ) := ∑ i ∈ s, i

theorem valid_indices (s : Members L B) : Valid L (indices s.val) :=
  fun _ hi => (mem_range.mp (((mem_good _).mp s.property).1 ((mem_indices _ _).mp hi))).le

namespace Rules
variable (R : Rules L x B)
include R

theorem card_half (i : ℕ) :
    2 * ((good L B).filter (i ∈ ·)).card ≤ (good L B).card := by
  let S := good L B
  have h : (S.filter (i ∈ ·)).card ≤ (S.filter fun s => i ∉ s).card := by
    apply card_le_card_of_injOn (fun s => s.erase i)
    · intro s hs
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨R.erase_good h₁ h₂,notMem_erase _ _⟩
    intro s hs t ht he
    simpa [insert_erase (mem_filter.mp hs).2,insert_erase (mem_filter.mp ht).2] using
      congrArg (insert i) he
  change 2 * (S.filter (i ∈ ·)).card ≤ S.card
  have := card_filter_add_card_filter_not (s := S) (i ∈ ·)
  omega

theorem valence_bound :
    4 * (∑ s : Members L B, valence s.val) ≤ (good L B).card * (L * (L-1)) := by
  let S := good L B
  have he (s : Finset ℕ) (hs : s ∈ S) :
      valence s = ∑ i ∈ range L, if i ∈ s then i else 0 := by
    rw [← sum_filter]
    have ht : (range L).filter (· ∈ s) = s := by
      ext i
      exact mem_filter.trans ⟨And.right,fun h => ⟨((mem_good _).mp hs).1 h,h⟩⟩
    rw [ht]
    rfl
  have hu : ∑ s : Members L B, valence s.val =
      ∑ i ∈ range L, (S.filter (i ∈ ·)).card * i := by
    change (∑ s ∈ S.attach, valence s.val) = _
    rw [sum_attach S valence]
    change ∑ s ∈ S, valence s = _
    rw [sum_congr rfl he,sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [hu,← sum_range_id_mul_two,← mul_assoc, mul_sum,mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  have h := Nat.mul_le_mul_right i (R.card_half i)
  dsimp [S]
  nlinarith

theorem span (l : List ℕ) (hl : Valid L l) :
    word B l ∈ Submodule.span ℂ (Set.range (select L B)) := by
  generalize hd : cost L l = d
  induction d using Nat.strong_induction_on generalizing l with
  | ind d ih =>
    by_cases hk : Keep L B l
    · have hn := R.squarefree hl hk
      have hp : (indices l.toFinset).Perm l :=
        (sort_perm_toList _ _).trans (List.toFinset_toList hn)
      have hs : l.toFinset ∈ good L B := by
        apply (mem_good _).mpr
        refine ⟨?_,(R.keep_perm hl hp.symm).mp hk⟩
        intro i hi
        exact mem_range.mpr (R.interior hl hk _ (List.mem_toFinset.mp hi)).2
      exact Submodule.subset_span ⟨⟨l.toFinset,hs⟩,(R.perm hl hp.symm).symm⟩
    have hm : word B l ∈ below L B d := by
      rw [←hd]
      exact not_not.mp hk
    refine Submodule.span_le.mpr ?_ hm
    rintro _ ⟨m,hm,he,rfl⟩
    exact ih _ he _ hm rfl

theorem lower :
    Module.finrank ℂ (Algebra.adjoin ℂ (Set.range (forwardCoeff L x B))) ≤ (good L B).card := by
  have h := R.inv.adjoin_le_shortSpan_of_mem (A := B) R.first R.last
    (fun i _ hi j _ hj => R.comm i hi.le j hj.le) (fun _ _ hi => mem_shortSpan_one _ hi.le)
  have he := adjoin_forwardCoeff_le_interior x R.first R.last
  have hk : shortSpan L (L-1) B ≤ Submodule.span ℂ (Set.range (select L B)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,_,hl,rfl⟩
    exact R.span l hl
  apply le_trans (Submodule.finrank_mono (show
    (Algebra.adjoin ℂ (Set.range (forwardCoeff L x B))).toSubmodule ≤
      Submodule.span ℂ (Set.range (select L B)) from fun _ hf => hk (h (he hf))))
  exact (finrank_range_le_card (R := ℂ) (select L B)).trans_eq (Fintype.card_coe _)

end Rules
end XXZ.Step37.Reduce.Greedy

