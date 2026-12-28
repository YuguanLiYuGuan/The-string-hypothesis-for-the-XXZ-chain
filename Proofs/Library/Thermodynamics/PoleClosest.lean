import XXZ.PhaseFourPoleEscape
import XXZ.PhaseFourPoleAway

/-! The single exceptional node may be exponentially close,
but its order divided by n times the sector dimension tends to zero. -/
noncomputable section
open Filter Real Finset
open scoped Topology
namespace XXZ.Step70.Poles
open Arithmetic Arithmetic.Near PhaseThreeCount Step65.Angle
variable {s n : ℕ} {x : ℝ}

theorem near_cost (hn : 0<n) {c : ℝ} (hc : 0 < c)
    (hs : Shift.Avoids n (exp (-(c*n))) x)
    {p : Index} (hp : p ∈ close n x) :
    |term n x p / W n| ≤ c/p.1 + 5*c/√(n:ℝ) := by
  obtain ⟨hp,hh⟩ := mem_filter.mp hp
  have hd := hs.2.2 _ (pt_grid hp)
  have hv : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : gap n ≤ 1 :=
    pow_le_one₀ (by positivity) (div_le_one_of_le₀ (one_le_pow₀ hv) (by positivity))
  have hl : |log (|x-pt p|)| ≤ c*n := by
    have h := log_le_log (exp_pos _) hd
    rw [log_exp] at h
    have ha := Real.log_nonpos (abs_nonneg _) (hh.le.trans ht)
    exact abs_le.mpr ⟨h,ha.trans (by positivity)⟩
  have hn' := (mem hp).1
  have hpos := Nat.centralBinom_pos n
  have hw := nonneg (n:=n) hn'
  rw [abs_div,W_eq,abs_of_pos (by positivity : 0 < (n.centralBinom:ℝ)*(n:ℝ)^2),
    term,abs_mul,abs_of_nonneg hw]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (mul_le_mul (single hn hn') hl (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have hp' : 0 < (p.1:ℝ) := by exact_mod_cast (by omega : 0 < p.1)
  field_simp
  linear_combination (p.1:ℝ)*5*Real.sq_sqrt (Nat.cast_nonneg n)

theorem near_sum (hn : 0<n) {c : ℝ} (hc : 0 < c)
    (hs : Shift.Avoids n (exp (-(c*n))) x)
    {m : ℕ} (hm : 0 < m) (h : ∀ p ∈ close n x, m < p.1) :
    |(∑ p ∈ close n x, term n x p)/W n| ≤ c/m + 5*c/√(n:ℝ) := by
  rw [sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ close n x, (c/m + 5*c/√(n:ℝ)) := by
      apply sum_le_sum
      intro p hp
      refine (near_cost hn hc hs hp).trans (add_le_add ?_ le_rfl)
      exact div_le_div_of_nonneg_left hc.le (by positivity) (by exact_mod_cast (h p hp).le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast close_card n x)

end XXZ.Step70.Poles
