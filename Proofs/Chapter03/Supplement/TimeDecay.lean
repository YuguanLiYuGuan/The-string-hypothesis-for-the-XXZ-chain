import AFXExp
import AFXFree

/- The last induction in 03_gibbs.tex 431–435. -/
noncomputable section
open Finset
namespace XXZ.AnnalsGibbs.TBA.Bridge.Clu
set_option maxHeartbeats 1400000

/-- Induct on the gap *after* weighting. The absolute constant D absorbs
the independent error term also for the first nontrivial length. -/
theorem recur_decay {r : ℕ} {f : ℕ → ℝ} {a C q A : ℝ}
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hq : 1 < q) (hq' : q < 2)
    (hs : HasSum (fun i : ℕ => C * (2:ℝ)⁻¹ ^ (r+i) * q ^ (r+(r+i)+3)) A)
    (hsmall : a * q ^ (2*r+2) + A < 1) (hb : ∀ m, f m ≤ 2)
    (hr : ∀ m, 2*r+2 ≤ m → f m ≤ a * f (m-2*r-2) +
      C * (∑ s ∈ Ico r (m-r-2), (2:ℝ)⁻¹ ^ s * f (m-r-s-3)) + C * (2:ℝ)⁻¹ ^ (m-r-2)) :
    let D := max (2 * q ^ (2*r+2)) (C * q ^ (r+2) / (1 - (a * q ^ (2*r+2) + A)))
    0 < D ∧ ∀ m, f m * q ^ m ≤ D := by
  have hq0 : 0 < q := by linarith
  let t := 1 - (a * q ^ (2*r+2) + A)
  have ht : 0 < t := sub_pos.mpr hsmall
  let D := max (2 * q ^ (2*r+2)) (C * q ^ (r+2) / t)
  have hd : 0 < D := lt_of_lt_of_le (by positivity : 0 < 2 * q ^ (2*r+2)) (le_max_left _ _)
  have hD : C * q ^ (r+2) ≤ D * t := (div_le_iff₀ ht).mp (le_max_right _ _)
  refine ⟨hd,fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : 2*r+2 ≤ m
    · have hshift (k s : ℕ) (h : k+s=m) (hk : k < m) : f k * q ^ m ≤ D * q ^ s := by
        rw [← h,pow_add,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih k hk) (by positivity)
      have tail : C * (2:ℝ)⁻¹ ^ (m-r-2) * q ^ m ≤ C * q ^ (r+2) := by
        calc
          _ = C * q ^ (r+2) * ((2:ℝ)⁻¹*q) ^ (m-r-2) := by
            rw [mul_pow,show q ^ m = q ^ (r+2) * q ^ (m-r-2) from
              by rw [← pow_add,show r+2+(m-r-2) = m by omega]]
            ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ (by positivity) (by linarith))
      have conv : C * (∑ s ∈ Ico r (m-r-2), (2:ℝ)⁻¹ ^ s * f (m-r-s-3)) * q ^ m ≤ A * D := by
        rw [sum_Ico_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          ((hs.summable.sum_le_tsum (range (m-r-2-r)) (fun i _ => by positivity)).trans_eq hs.tsum_eq) hd.le)
        rw [Finset.sum_mul]
        apply sum_le_sum
        intro i hi
        have hii := mem_range.mp hi
        have he := hshift (m-r-(r+i)-3) (r+(r+i)+3) (by omega) (by omega)
        convert mul_le_mul_of_nonneg_left he (show 0 ≤ C * (2:ℝ)⁻¹ ^ (r+i) by positivity) using 1 <;> ring
      refine (mul_le_mul_of_nonneg_right (hr m hm) (show 0 ≤ q^m by positivity)).trans ?_
      rw [add_mul,add_mul,mul_assoc a]
      apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
        (hshift (m-2*r-2) (2*r+2) (by omega) (by omega)) ha) conv) (tail.trans hD)).trans
      unfold t
      exact le_of_eq (by ring)
    · exact (mul_le_mul_of_nonneg_right (hb m) (by positivity : 0 ≤ q^m)).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le (show m ≤ 2*r+2 by omega))
          (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_left _ _))

theorem free_gap_exponential {J : ℝ} (hj : 0 ≤ J) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ b z Δ : ℝ, Gibbs.Bond.size b z Δ ≤ J →
      ∀ m : ℕ, freeGapSup b z Δ J m ≤ D * Real.exp (-(c*m)) := by
  obtain ⟨r,c,A,hr,hc,hc',hs,hsmall⟩ := tilted_sum hj
  -- Choose the bound from the coefficients alone.
  have hq : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc
  have st : 0 ≤ 1 - gain J / 2 := by linarith [gain_le hj]
  have hC : 0 ≤ 12 * errC J := mul_nonneg (by norm_num) (errC_nonneg hj)
  let D := max (2 * Real.exp c ^ (2*r+2))
    (12 * errC J * Real.exp c ^ (r+2) / (1 - ((1-gain J/2) * Real.exp c ^ (2*r+2) + A)))
  refine ⟨c,D,hc,lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro b z Δ hsize m
  have hd := recur_decay st hC hq hc' hs hsmall (fun m => (free_gap_bounds hsize m).2)
    (fun _ hm => free_gap_recurrence hsize hr hm)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm c, Real.exp_nat_mul]
  exact hd.2 m

#print axioms free_gap_exponential
end XXZ.AnnalsGibbs.TBA.Bridge.Clu
