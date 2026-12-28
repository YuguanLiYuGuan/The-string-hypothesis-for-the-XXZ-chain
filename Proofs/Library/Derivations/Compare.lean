import AFOBalance
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical
namespace XXZ.AnnalsGibbs.TBA.Plane.Direct
variable {α b z : ℝ} {r ℓ i j : ℕ}


def err (α b z : ℝ) (r j : ℕ) := excess (mr α j • tot α b z j) (capT α b z r j)

theorem half_err (hp : 0 < α) (ha : α ≤ 1/2) (b z : ℝ)
    (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hm : ν.real univ ≤ 1/2) :
    excess (cvE ν (hole α b z j)) (cvE ν (capT α b z r j)) ≤ 1/2 * err α b z r j :=
  (excess_mono ((cvE_pos ν).mono (hole_le_tot hp ha b z h1 h2))).trans (excess_cv hm _ _)

theorem err_eq (hp : 0 < α) (ha : α ≤ 1/2) (b z : ℝ)
    (hr1 : 1 ≤ r) (ht : ((r+ℓ-1:ℕ):ℕ∞) ≤ len α)
    (hr : ∀ j, r ≤ j → j + 1 < r + ℓ → ¬ (row α j).sw)
    (he : (row α (r+ℓ-1)).sw ∨ ((r+ℓ-1:ℕ):ℕ∞) = len α) (a : Fin ℓ) :
    err α b z r (r+a) = 0 := by
  let w := fun i => err α b z r (r+i)
  refine vanish_run hp ha hr1 ht hr w (fun i => norm_nonneg _) ?_ a
  intro i
  have hi := i.isLt
  let j := r + (i:ℕ)
  let t := r + ℓ - 1
  have hrj : r ≤ j := by unfold j; omega
  have hjt : j ≤ t := by unfold j t; omega
  have hj : (j:ℕ∞) ≤ len α := (show (j:ℕ∞) ≤ t by exact_mod_cast hjt).trans ht
  have hr' : ∀ k, r ≤ k → k < t → ¬ (row α k).sw :=
    fun k h1 h2 => hr k h1 (by unfold t at h2; omega)
  have h1 : 1 ≤ j := hr1.trans hrj
  have hm : 0 ≤ mr α j := by unfold mr; split_ifs <;> norm_num
  have hsol := cap_solution hp ha b z hr1 hrj hjt ht hr' he
  have hsub := source_subsolution hp ha b z hr1 hrj hjt ht hr' he
  change excess (mr α j • tot α b z j) (capT α b z r j) ≤ _
  rw [hsol]
  refine (excess_mul hm _ _).trans (mul_le_mul_of_nonneg_left
    ((excess_mono hsub).trans ((excess_add _ _ _ _).trans (add_le_add
      ((excess_add _ _ _ _).trans (add_le_add ?_ ?_)) ?_))) hm)
  · unfold upperIn
    by_cases h : 1 ≤ (i:ℕ)
    · rw [ite_eq_left h, ite_eq_right (show r ≠ j by unfold j; omega)]
      have lo : 1 ≤ j-1 := by unfold j; omega
      have hi' : ((j-1:ℕ):ℕ∞) ≤ len α :=
        (show ((j-1:ℕ):ℕ∞) ≤ j by exact_mod_cast Nat.sub_le j 1).trans hj
      unfold inpT w
      rw [ite_eq_right (show j ≠ 1 by omega), show r+((i:ℕ)-1) = j-1 by unfold j; omega]
      exact half_err hp ha b z lo hi' (sM_mass _)
    · rw [ite_eq_right h, ite_eq_left (show r = j by unfold j; omega)]
      exact (excess_zero.mpr le_rfl).le
  · unfold nxt
    by_cases h : (i:ℕ) + 1 < ℓ
    · have hj' : j < t := by unfold j t; omega
      rw [ite_eq_left h, ite_eq_left hj', ite_eq_left hj']
      unfold w
      rw [show r+((i:ℕ)+1) = j+1 by unfold j; omega]
      exact half_err hp ha b z (by omega)
        ((show ((j+1:ℕ):ℕ∞) ≤ t by exact_mod_cast hj').trans ht) (sM_mass _)
    · have ht' : ¬ j < t := by unfold j t; omega
      rw [ite_eq_right h, ite_eq_right ht', ite_eq_right ht']
      exact (excess_zero.mpr le_rfl).le
  · unfold diagD
    by_cases hs : (row α j).sw
    · rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs]
      have hc := (isLen_len hp ha).c_pos h1 hj
      exact half_err hp ha b z h1 hj (dM_mass _ _ hc hs.1).le
    · rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs]
      exact (excess_zero.mpr le_rfl).le

end XXZ.AnnalsGibbs.TBA.Plane.Direct
