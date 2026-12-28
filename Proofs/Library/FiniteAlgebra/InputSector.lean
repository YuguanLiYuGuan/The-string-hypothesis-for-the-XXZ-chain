import XXZ.Step37Compound

/-! Step 61 rank, §3. Reversing the n labels of a j-element subset
pairs each exponent i with n−1−i. Thus the sum of the doubled exponents
has mean j(n−1), also for the empty subset. -/

noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Input
open Step37

variable {n j : ℕ}

private def reverse (s : Sector n j) : Sector n j :=
  ⟨s.val.map (Fin.revPerm : Equiv.Perm (Fin n)).toEmbedding, by
    rw [card_map]
    exact s.property⟩

private theorem mem_reverse (s : Sector n j) (i : Fin n) :
    i ∈ (reverse s).val ↔ i.rev ∈ s.val := by
  simp only [reverse,mem_map_equiv,Fin.revPerm_symm,Fin.revPerm_apply]

private theorem reverse_reverse (s : Sector n j) : reverse (reverse s) = s := by
  apply Subtype.ext
  ext i
  rw [mem_reverse,mem_reverse,Fin.rev_rev]

private def total (s : Sector n j) : ℝ := ∑ i ∈ s.val, (i.val : ℝ)

private theorem total_add_reverse (s : Sector n j) :
    total s + total (reverse s) = j * ((n:ℝ)-1) := by
  unfold total reverse
  rw [sum_map,← sum_add_distrib]
  trans ∑ _i ∈ s.val, ((n:ℝ)-1)
  · refine sum_congr rfl fun i _ => ?_
    change (i.val:ℝ) + (i.rev.val:ℝ) = _
    have e : i.val + i.rev.val + 1 = n := by rw [Fin.val_rev]; omega
    have e' := congrArg (fun k : ℕ => (k:ℝ)) e
    push_cast at e'
    linarith
  rw [sum_const,s.property,nsmul_eq_mul]

theorem sum_sector (n j : ℕ) :
    ∑ s : Sector n j, ∑ k : Fin j, 2 * ((cmp_ord s k).val : ℝ) =
      (n.choose j : ℝ) * (j * ((n:ℝ)-1)) := by
  let e : Equiv.Perm (Sector n j) :=
    ⟨reverse,reverse,reverse_reverse,reverse_reverse⟩
  have h : (∑ s, (total s + total (e s))) = ∑ _s : Sector n j, (j * ((n:ℝ)-1)) :=
    sum_congr rfl fun s _ => total_add_reverse s
  rw [sum_add_distrib,Equiv.sum_comp e total,← two_mul,
    sum_const,card_univ,sector_card,nsmul_eq_mul] at h
  rw [← h,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sum]
  unfold total
  conv_rhs => rw [← map_orderEmbOfFin_univ _ s.property,sum_map]
  rfl

end XXZ.Step61.Fixed.Input
