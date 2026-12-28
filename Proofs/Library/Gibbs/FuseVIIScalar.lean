import AnnalsGibbs.ReorderCycle

/-! For an arbitrary starting index i, the finite sum F satisfies the
same second-order recurrence as the normalized fused transfer matrices.
Division by shifted Q values is restricted to the indicated finite set. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open Finset
set_option maxHeartbeats 800000

variable {q h τ a d : ℕ → ℂ} {i j K : ℕ}

theorem increment (hij : i ≤ j) (hx : q j ≠ 0) (hy : q (j+1) ≠ 0) :
    q j * F q h i (j+1) - q (j+1) * F q h i j = q i * h j := by
  unfold F
  rw [sum_Ico_succ_top hij]
  field_simp
  ring

theorem F_recurrence (hij : i ≤ j)
    (hx : q j ≠ 0) (hy : q (j+1) ≠ 0) (hz : q (j+2) ≠ 0)
    (he : τ j * q (j+1) = a j * q j + d j * q (j+2))
    (hh : d j * h (j+1) = a j * h j) :
    d j * F q h i (j+2) = τ j * F q h i (j+1) - a j * F q h i j := by
  apply mul_left_cancel₀ hy
  linear_combination d j * increment (h := h) (show i ≤ j+1 by omega) hy hz -
    a j * increment (h := h) hij hx hy - F q h i (j+1) * he + q i * hh

/-- Scalar recursion without Q in its denominators. The initial values
at j=i and j=i+1 are zero and hᵢ, respectively. -/
def value (h τ a d : ℕ → ℂ) (i m : ℕ) : ℂ :=
  (Nat.rec (motive := fun _ => ℂ × ℂ) (0,h i)
    (fun n p => (p.2,(τ (i+n) * p.2 - a (i+n) * p.1) / d (i+n))) m).1

theorem value_zero : value h τ a d i 0 = 0 := rfl
theorem value_one : value h τ a d i 1 = h i := rfl
theorem value_step (m : ℕ) : value h τ a d i (m+2) =
    (τ (i+m) * value h τ a d i (m+1) - a (i+m) * value h τ a d i m) / d (i+m) := rfl

structure Recurrence (q h τ a d : ℕ → ℂ) (K : ℕ) : Prop where
  q_ne : ∀ j ≤ K+1, q j ≠ 0
  d_ne : ∀ j < K, d j ≠ 0
  tq : ∀ j < K, τ j * q (j+1) = a j * q j + d j * q (j+2)
  edge : ∀ j < K, d j * h (j+1) = a j * h j

theorem Recurrence.value_eq (r : Recurrence q h τ a d K) (i m : ℕ)
    (hm : i+m ≤ K+1) :
    value h τ a d i m = F q h i (i+m) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [value_zero,F]
  | one =>
    have hx := r.q_ne i (by omega)
    have hy := r.q_ne (i+1) hm
    rw [value_one,F,sum_Ico_succ_top le_rfl,Ico_self,sum_empty,zero_add]
    field_simp
  | more m ih ih' =>
    have hj : i+m < K := by omega
    rw [value_step,ih (by omega),ih' (by omega),← Nat.add_assoc,← Nat.add_assoc]
    rw [div_eq_iff (r.d_ne _ hj),mul_comm (F _ _ _ (i+m+2))]
    exact (F_recurrence (by omega) (r.q_ne _ (by omega)) (r.q_ne _ (by omega))
      (r.q_ne _ (by omega)) (r.tq _ hj) (r.edge _ hj)).symm

#print axioms increment
#print axioms F_recurrence
#print axioms Recurrence.value_eq
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
end
