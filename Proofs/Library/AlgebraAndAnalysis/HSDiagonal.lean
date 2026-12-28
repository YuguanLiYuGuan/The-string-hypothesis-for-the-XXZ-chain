import XXZ.Paper93BHSPair

/-! Hilbert–Schmidt square of the diagonal Gaudin operator on zero weight words. -/
noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace XXZ.Paper93B.HS
open Step61.Site.Fusion.Spin.Pass

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]
def signed (c : ρ → ℂ) (x : Words ρ) := ∑ i, c i * sign (x.val i)

private theorem expand (c : ρ → ℂ) :
    (∑ x : Words ρ, signed c x * conj (signed c x)) =
      ∑ i, ∑ j, (c i * conj (c j)) * correlation i j := by
  have h (b : Bool) : conj (sign b) = sign b := by cases b <;> simp [sign]
  simp only [signed,map_sum,map_mul,h,Finset.sum_mul_sum]
  simp only [correlation,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring

private theorem contribution (c : ρ → ℂ) (i j : ρ) :
    ((Fintype.card ρ:ℂ)-1) * (c i * conj (c j) * correlation i j) =
      (if i = j then (Fintype.card (Words ρ):ℂ) * (Fintype.card ρ:ℂ) *
        (c i * conj (c i)) else 0) -
        (Fintype.card (Words ρ):ℂ) * (c i * conj (c j)) := by
  by_cases h : i = j
  · subst j
    rw [correlation_self,ite_eq_left rfl]
    ring
  rw [ite_eq_right h,mul_left_comm,correlation_ne h]
  ring

private theorem moment (c : ρ → ℂ) :
    ((Fintype.card ρ:ℂ)-1) * (∑ x : Words ρ, signed c x * conj (signed c x)) =
      (Fintype.card (Words ρ):ℂ) *
        ((Fintype.card ρ:ℂ) * (∑ i, c i * conj (c i)) - (∑ i, c i) * conj (∑ i, c i)) := by
  rw [expand,map_sum,Finset.sum_mul_sum]
  rw [mul_sub]
  simp only [mul_sum,contribution,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
  simp only [mul_assoc]

theorem signed_square (c : ρ → ℂ) :
    ((Fintype.card ρ:ℝ)-1) * (∑ x : Words ρ, ‖signed c x‖^2) =
      (Fintype.card (Words ρ):ℝ) *
        ((Fintype.card ρ:ℝ) * (∑ i, ‖c i‖^2) - ‖∑ i, c i‖^2) := by
  have h := moment c
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_one,
    Complex.ofReal_sum]
  exact h

theorem h_square (c : ρ → ℂ) {k : ℕ} (hk : 0 < k) (hn : Fintype.card ρ = 2*k) :
    square (spin c).H = (Fintype.card (Words ρ):ℝ) *
      ((2*k*(∑ i, ‖c i‖^2) - ‖∑ i, c i‖^2)/(4*(2*(k:ℝ)-1))) := by
  have he : square (spin c).H = (∑ x : Words ρ, ‖signed c x‖^2)/4 := by
    simp [square,spin,Matrix.diagonal_apply,signed,apply_ite,div_pow]
    norm_num
    simp only [div_eq_mul_inv,sum_mul]
  have hm := signed_square c
  rw [hn,Nat.cast_mul,Nat.cast_ofNat] at hm
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [he,← mul_div_assoc,eq_div_iff (by linarith : 4*(2*(k:ℝ)-1) ≠ 0)]
  linarith only [hm]

theorem bounds (c : ρ → ℂ) {k : ℕ} (hk : 0 < k) (hn : Fintype.card ρ = 2*k) :
    Bounds (spin c) k (∑ i, ‖c i‖^2) :=
  spin_bounds c hn (h_le (Nat.cast_nonneg _) hk (sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _) (h_square c hk hn))

end XXZ.Paper93B.HS
end
