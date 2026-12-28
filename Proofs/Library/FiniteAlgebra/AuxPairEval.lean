import XXZ.PhaseThreeAuxPair

/-! Direct evaluation at the two shifted arguments of Step 61 (5). -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Auxiliary
open Step37.FcWronskian

theorem shift_eval {v w y z : ℂ} (hs : (argSum z).eval y = v+w)
    (hp : (argProd z).eval y = v*w) {i j : ℕ} (hi : i ≤ j) :
    2 * (argProd z ^ i * pos z (j-i)).eval y = v^j*w^i + w^j*v^i ∧
    (v-w) * (argProd z ^ i * neg z (j-i)).eval y =
      (1+y)*(v^j*w^i - w^j*v^i) := by
  obtain ⟨h₁,h₂⟩ := pair_eval hs hp (j-i)
  simp only [eval_mul,eval_pow,hp,mul_pow]
  have hv := pow_add v (j-i) i
  have hw := pow_add w (j-i) i
  rw [Nat.sub_add_cancel hi] at hv hw
  rw [hv,hw]
  constructor
  · linear_combination v^i*w^i*h₁
  · linear_combination v^i*w^i*h₂

theorem kernels_eval {v w y z : ℂ} (hs : (argSum z).eval y = v+w)
    (hp : (argProd z).eval y = v*w) (i j : ℕ) :
    2 * (prodK z i j).eval y = v^i*w^j + w^i*v^j ∧
    (v-w) * (diffK z i j).eval y = (1+y)*(v^i*w^j - w^i*v^j) := by
  by_cases hi : i ≤ j
  · obtain ⟨ha,hb⟩ := shift_eval hs hp hi
    rw [prodK,diffK,if_pos hi,if_pos hi,eval_neg,ha,mul_neg,hb]
    constructor <;> ring
  · rw [prodK,diffK,if_neg hi,if_neg hi]
    exact shift_eval hs hp (le_of_not_ge hi)

theorem sum_diagonal (p b : ℕ) (f : ℕ → ℕ → ℂ)
    (hz : ∀ i j, b < i ∨ p < j → f i j = 0) :
    ∑ k ∈ range (p+b+1), ∑ i ∈ range (k+1), f i (k-i) =
    ∑ i ∈ range (b+1), ∑ j ∈ range (p+1), f i j := by
  have h (k : ℕ) (hk : k ∈ range (p+b+1)) :
      ∑ i ∈ range (k+1), f i (k-i) =
      ∑ i ∈ range (b+1), ∑ j ∈ range (p+1), if i+j=k then f i j else 0 := by
    have h1 : ∑ i ∈ range (k+1), f i (k-i) =
        ∑ i ∈ range (p+b+1), if i ≤ k then f i (k-i) else 0 := by
      rw [← sum_filter]
      have he : (range (p+b+1)).filter (· ≤ k) = range (k+1) := by
        ext m
        simp only [mem_filter,mem_range]
        rw [mem_range] at hk
        omega
      rw [he]
    rw [h1]
    trans ∑ i ∈ range (b+1), if i ≤ k then f i (k-i) else 0
    · symm
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      rw [mem_range] at hi
      split
      · exact hz _ _ (by omega)
      · rfl
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ≤ k ∧ k-i ≤ p
    · rw [sum_eq_single_of_mem (k-i) (mem_range.mpr (by omega)),if_pos hi.1,
        if_pos (by omega : i+(k-i) = k)]
      exact fun j _ hj => if_neg (by omega)
    rw [sum_eq_zero (fun j hj => if_neg (by rw [mem_range] at hj; omega : ¬i+j=k))]
    split
    · exact hz _ _ (by omega)
    · rfl
  rw [sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  simp [show i+j < p+b+1 by omega]

end XXZ.Step61.Auxiliary

