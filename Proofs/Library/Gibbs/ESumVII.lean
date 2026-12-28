import AnnalsGibbs.EDefsVII

/-! For increasing site indices the first term of the sum is removed at
each step. For decreasing indices the last term is removed instead. The
two orders give the same bulk term and exchange the boundary fields.
We use List.getElem_finRange and List.range_succ from leanprover/lean4
and Finset.sum_range_succ' and Finset.sum_range_succ from
leanprover-community/mathlib4, both v4.36.0 (Apache 2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Matrix Complex Gibbs.Bond Gibbs Product Finset
variable {L : ℕ}

theorem link_swap (Δ : ℝ) (L : ℕ) {i j : ℕ} (h : i ≠ j) :
    link Δ L i j = link Δ L j i := by
  simp only [link,pair,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,star_one,one_smul]
  rw [(E_commute h false true true false).eq,
    (E_commute h true false false true).eq,
    (Sz_away h).Sz_comm.eq, add_comm (E L j true false * _)]

private theorem fin_values (L : ℕ) :
    (List.finRange L).map Fin.val = List.range L := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp

private theorem inside_up (Δ g : ℝ) (n k : ℕ) (i : Fin L) (l : List (Fin L))
    (hi : i.val = k) (hl : l.map Fin.val = List.range' (k+1) n) :
    inside Δ g i l =
      (∑ j ∈ range n, link Δ L (k+j) (k+j+1)) - fieldZ g L (k+n) := by
  induction n generalizing k i l with
  | zero =>
    have he : l = [] := by simpa using hl
    simp [he,inside_nil,hi]
  | succ n ih =>
    cases l with
    | nil => simp [List.range'_succ] at hl
    | cons j l =>
      rw [List.map_cons,List.range'_succ,List.cons.injEq] at hl
      rw [inside_cons,ih (k+1) j l hl.1 hl.2,hi,hl.1,link_swap Δ L (Nat.succ_ne_self k),
        sum_range_succ']
      simp only [Nat.add_zero, Nat.succ_add, Nat.add_succ]
      abel

private theorem inside_down (Δ g : ℝ) (n : ℕ) (i : Fin L) (l : List (Fin L))
    (hi : i.val = n) (hl : l.map Fin.val = (List.range n).reverse) :
    inside Δ g i l =
      (∑ j ∈ range n, link Δ L j (j+1)) - fieldZ g L 0 := by
  induction n generalizing i l with
  | zero =>
    have he : l = [] := by simpa using hl
    simp [he,inside_nil,hi]
  | succ n ih =>
    rw [List.range_succ, List.reverse_append] at hl
    cases l with
    | nil => simp at hl
    | cons j l =>
      simp only [List.map_cons,List.reverse_singleton,List.singleton_append,List.cons.injEq] at hl
      rw [inside_cons,ih j l hl.1 hl.2,hi,hl.1,sum_range_succ]
      abel

theorem sum_links (h : 2 ≤ L) (Δ p g : ℝ) :
    (∑ j ∈ range (L-1), link Δ L j (j+1)) - fieldZ g L (L-1) - fieldZ p L 0 =
      (((L:ℂ)-1)*(Δ:ℂ)) • (1 : Product.Physical L) - reduced Δ p g 0 false L := by
  have hr := exponent_eq 1 0 p g 1 0 Δ 0 false one_ne_zero L
  simp only [div_one,neg_smul,one_smul,zero_smul,add_zero] at hr
  have hf (a : ℝ) (k : ℕ) : field (2*a) L k = -fieldZ a L k := by
    ext x y
    simp [field,fieldZ,Complex.real_smul]
  unfold link
  rw [sum_add_distrib, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, Nat.cast_sub (show 1 ≤ L by omega), Nat.cast_one]
  rw [reduced,sub_eq_add_neg _ (dimensionless _ _ _ _ _ _ _ _),← hr,
    exponent,free_sum,field_sum,zero_smul,zero_add,Gibbs.Bond.boundary,ite_eq_left h]
  simp only [Bool.false_eq_true,ite_false,mul_one,hf]
  abel

theorem sum_ascending (h : 2 ≤ L) (Δ g p : ℝ) (i : Fin L) (l : List (Fin L))
    (hl : List.finRange L = i :: l) :
    inside Δ g i l - fieldZ p L i.val =
      (((L:ℂ)-1)*(Δ:ℂ)) • (1 : Product.Physical L) - reduced Δ p g 0 false L := by
  have he := congrArg (List.map Fin.val) hl.symm
  rw [fin_values,List.range_eq_range'] at he
  have hr : List.range' 0 L = 0 :: List.range' 1 (L-1) := by
    conv => lhs; rw [show L = L-1+1 by omega, List.range'_succ]
  rw [hr,List.map_cons,List.cons.injEq] at he
  rw [inside_up Δ g (L-1) 0 i l he.1 he.2, he.1]
  simpa only [Nat.zero_add] using sum_links h Δ p g

theorem sum_descending (h : 2 ≤ L) (Δ g p : ℝ) (i : Fin L) (l : List (Fin L))
    (hl : (List.finRange L).reverse = i :: l) :
    inside Δ g i l - fieldZ p L i.val =
      (((L:ℂ)-1)*(Δ:ℂ)) • (1 : Product.Physical L) - reduced Δ g p 0 false L := by
  have he := congrArg (List.map Fin.val) hl.symm
  have hr : (List.range L).reverse = (L-1) :: (List.range (L-1)).reverse := by
    conv => lhs; rw [show L = L-1+1 by omega, List.range_succ, List.reverse_append]
    simp
  rw [List.map_reverse,fin_values,hr,List.map_cons,List.cons.injEq] at he
  rw [inside_down Δ g (L-1) i l he.1 he.2, he.1, sub_right_comm]
  exact sum_links h Δ g p

#print axioms link_swap
#print axioms sum_links
#print axioms sum_ascending
#print axioms sum_descending
end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
