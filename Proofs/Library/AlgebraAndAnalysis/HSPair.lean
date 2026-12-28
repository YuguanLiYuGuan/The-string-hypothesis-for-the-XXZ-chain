import XXZ.Paper93BHSWords

/-! Mixed second moments of signs under uniform sampling of zero weight words. -/
noncomputable section
open Finset
open scoped Classical
namespace XXZ.Paper93B.HS

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

def correlation (i j : ρ) :=
  ∑ x : Words ρ, sign (x.val i) * sign (x.val j)

theorem correlation_self (i : ρ) : correlation i i = Fintype.card (Words ρ) := by
  have h (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]
  simp [correlation,h]

private def permute (e : Equiv.Perm ρ) : Equiv.Perm (Words ρ) where
  toFun x := ⟨x.val ∘ e, (Equiv.sum_comp e (fun i => sign (x.val i))).trans x.property⟩
  invFun x := ⟨x.val ∘ e.symm, (Equiv.sum_comp e.symm (fun i => sign (x.val i))).trans x.property⟩
  left_inv x := Subtype.ext (by funext; simp)
  right_inv x := Subtype.ext (by funext; simp)

theorem correlation_eq {i j t : ρ} (h : i ≠ j) (ht : i ≠ t) :
    correlation i t = correlation i j := by
  have he := Equiv.sum_comp (permute (Equiv.swap j t))
    (fun x => sign (x.val i) * sign (x.val j))
  simpa [correlation,permute,Equiv.swap_apply_of_ne_of_ne h ht] using he

/-- Clearing the denominator avoids any nonemptiness requirement on the word space. -/
theorem correlation_ne {i j : ρ} (h : i ≠ j) :
    ((Fintype.card ρ:ℂ) - 1) * correlation i j = -(Fintype.card (Words ρ):ℂ) := by
  have hs : ∑ t, correlation i t = 0 := by
    unfold correlation
    rw [sum_comm]
    exact sum_eq_zero fun x _ => by rw [← mul_sum,x.property,mul_zero]
  have he (t : ρ) : correlation i t =
      (if i = t then (Fintype.card (Words ρ):ℂ) - correlation i j else 0) +
        correlation i j := by
    by_cases ht : i = t
    · subst t; simp [correlation_self]
    rw [ite_eq_right ht,zero_add,correlation_eq h ht]
  rw [sum_congr (s₁:=univ) rfl (fun t _ => he t),sum_add_distrib] at hs
  simp only [sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul] at hs
  linear_combination hs

end XXZ.Paper93B.HS
end
