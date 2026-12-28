import XXZ.ArithmeticAngles
import XXZ.ArithmeticWeak

/-! Finite normalization in the arithmetic plan, §3. The variable of
the integer polynomial is X = 2Δ. The index s is a positive integer. -/
noncomputable section
open Polynomial
namespace XXZ.Arithmetic

theorem angleQ_monic {s : ℕ} (hs : 0 < s) : (angleQ s).Monic := by
  obtain _ | n := s
  · omega
  induction n with
  | zero => rw [angleQ_one]; exact monic_one
  | succ n ih =>
    cases n with
    | zero => rw [angleQ_two]; exact monic_X
    | succ n =>
      rw [angleQ_add_two]
      have hu := monic_X.mul (ih (by omega))
      apply hu.sub_of_left
      rw [degree_eq_natDegree (angleQ_ne_zero (by omega)), degree_eq_natDegree hu.ne_zero,
        natDegree_mul X_ne_zero (angleQ_ne_zero (by omega)), natDegree_X,
        angleQ_natDegree (by omega), angleQ_natDegree (by omega)]
      exact_mod_cast (show n + 1 - 1 < 1 + (n+1+1-1) by omega)

theorem roots_angleQ {s : ℕ} (hs : 0 < s) :
    (polyC (angleQ s)).roots = (Finset.Ico 1 s).val.map
      (fun k : ℕ => 2 * (Real.cos (k * Real.pi / s) : ℂ)) := by
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset (angleQ_roots_nodup hs)).mpr
    intro z hz
    have he := (mem_roots (polyC_ne_zero (angleQ_ne_zero hs))).mp hz
    have h0 : (polyC (angleQ s)).eval (2*(z/2)) = 0 := by
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
      exact he
    obtain ⟨k, hk, hks, he'⟩ := (angleQ_eval_eq_zero_iff hs _).mp h0
    refine Multiset.mem_map.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk,hks⟩, ?_⟩
    rw [← he', mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  · rw [Multiset.card_map, Finset.card_val, Nat.card_Ico, card_roots_polyC,
      angleQ_natDegree hs]

end XXZ.Arithmetic
