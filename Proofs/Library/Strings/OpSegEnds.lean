import StringsIX.OpSegControl

/-! Two special positions of the endpoints. A period gives initial
values for Z and W separately. A split next to the right endpoint
sets ξ to zero, so the child quotient is determined by the two
normalized products and Z of the parent. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open AnnalsGibbs.Inversion
set_option maxHeartbeats 1050000
variable {q h : ℕ → ℂ} {i k j : ℕ} {ω : ℂ}

theorem period (hij : i < j) (ho : ω^2 = 1)
    (hi : h i ≠ 0) (hj : h j ≠ 0) (hq : q i ≠ 0) (hq' : q (i+1) ≠ 0)
    (ha : q j = ω * q i) (hb : q (j+1) = ω * q (i+1)) :
    Z q h i j = 1 + ω * (C q h i j / h i) ∧
    W q h i j = 1 + ω * (C q h i j / h j) := by
  have hw : ω ≠ 0 := by intro hz; simp [hz] at ho
  obtain ⟨hA,hB,hC⟩ := edge_sums q h hij
  rw [Z,W,hA,hB,hC,Y,Y,ha,hb]
  constructor <;> field_simp
  all_goals rcases sq_eq_one_iff.mp ho with he | he <;> rw [he] <;> ring

theorem length_one (hi : h i ≠ 0) (hj : h (i+1) ≠ 0)
    (hq : q i ≠ 0) (hq' : q (i+1) ≠ 0) (hq'' : q (i+2) ≠ 0) :
    p q h i (i+1) = 1 ∧ Z q h i (i+1) = 1 ∧ W q h i (i+1) = 1 := by
  rw [p,Z,W,A,B,F_edge h hq hq',F_edge h hq' hq'']
  exact ⟨div_self (mul_ne_zero hi hj),div_self (mul_ne_zero hi hq'),
    div_self (mul_ne_zero hj hq')⟩

theorem right_end (hik : i < k)
    (hl : p q h i k ≠ 0) (hp : p q h i (k+1) ≠ 0) :
    xi q h i k (k+1) = 0 ∧ aL q h i k (k+1) = p q h i k - 1 ∧
    aR q h i k (k+1) = 0 ∧ Z q h i (k+1) ≠ 0 ∧
    Z q h i k = (1 + aL q h i k (k+1)) /
      (1 + aL q h i k (k+1) / Z q h i (k+1)) := by
  obtain ⟨⟨_,hk⟩,_,hk'⟩ := endpoints_ne hl
  have hr := length_one (factors_ne hl).2.2 (factors_ne hp).2.2 hk hk' (endpoints_ne hp).2.2
  have s := conditions_of_p hik (Nat.lt_succ_self k) hl (show p q h k (k+1) ≠ 0 by rw [hr.1]; exact one_ne_zero)
  have hx : xi q h i k (k+1) = 0 := single_xi q h (Or.inr rfl)
  have hc : C q h i (k+1) ≠ 0 := (factors_ne hl).1.2
  refine ⟨hx,?_,by simp [aR,single_C],(quotients_ne hp).1,Z_child s (factors_ne hp).1.1 hc⟩
  rw [eq_sub_iff_add_eq,add_comm,left_child s,hx,sub_zero,mul_one]

theorem right_end_quotient (hik : i < k)
    (hl : p q h i k ≠ 0) (hp : p q h i (k+1) ≠ 0) :
    Z q h i k = p q h i k / (1 + (p q h i k - 1) / Z q h i (k+1)) := by
  obtain ⟨_,ha,_,_,hz⟩ := right_end hik hl hp
  rw [hz,ha,add_comm (1:ℂ) (p q h i k - 1),sub_add_cancel]

#print axioms XXZ.StringsIX.Segment.period
#print axioms XXZ.StringsIX.Segment.length_one
#print axioms XXZ.StringsIX.Segment.right_end
#print axioms XXZ.StringsIX.Segment.right_end_quotient
end XXZ.StringsIX.Segment
end
