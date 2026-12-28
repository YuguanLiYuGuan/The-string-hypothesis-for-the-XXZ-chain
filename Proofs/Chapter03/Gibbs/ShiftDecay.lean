import AnnalsGibbs.ShiftBound

/-! Connected correlations of the centred replacement observables. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000
variable {n l d k : ℕ} {r : Bool} {H : Product.State}

def corrCost (C : ℝ) (d : ℕ) : ℝ :=
  (shiftCost C d * shiftCost C d + shiftCost C d * shiftError C d 0) * (2:ℝ)^(d+1)

theorem corrCost_pos (C : ℝ) (d : ℕ) : 0 < corrCost C d := by
  unfold corrCost shiftCost shiftError localSize majorant tailWeight
  positivity

theorem shiftError_mul (C : ℝ) (d R : ℕ) :
    shiftError C d R * (2:ℝ)^R = shiftError C d 0 := by
  simp only [shiftError,tailWeight,Nat.add_sub_cancel,pow_zero,inv_pow]
  have h : ((2:ℝ)^R)⁻¹ * 2^R = 1 := inv_mul_cancel₀ (by positivity)
  conv_rhs => rw [← h]
  ring

variable (b z Δ : ℝ)
theorem centred_exp (r : Bool) (hd : d ≤ n) (i j : Site d n) :
    let G := freeExponent b z Δ
    ‖(state (G n) * ((centred G r d n i)ᴴ * centred G r d n j)).trace‖ ≤
      corrCost (controlSize b z Δ d) d * (2:ℝ)⁻¹ ^ (i.val-j.val+(j.val-i.val)) := by
  dsimp only
  rw [simultaneous (free_self _ _ _ _), inv_pow, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
  let C := controlSize b z Δ d
  let G := freeExponent b z Δ
  let D := i.val-j.val+(j.val-i.val)
  let X := shifted G r d n i
  let Y := shifted G r d n j
  have hc := shiftCost_pos C d
  have he : 0 ≤ shiftError C d 0 := by unfold shiftError tailWeight localSize majorant; positivity
  by_cases hs : D ≤ d+1
  · have hw : ‖(state (G n) * X * Y).trace‖ ≤ shiftCost C d * shiftCost C d := by
      rw [Matrix.mul_assoc]
      exact (norm_state_trace (free_self _ _ _ _) _).trans
        ((norm_mul_le X Y).trans (mul_le_mul (shifted_bound b z Δ r hd i)
          (shifted_bound b z Δ r hd j) (norm_nonneg _) hc.le))
    exact mul_le_mul (hw.trans (le_add_of_nonneg_right (mul_nonneg hc.le he)))
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs) (by positivity)
      ((norm_nonneg _).trans (hw.trans (le_add_of_nonneg_right (mul_nonneg hc.le he))))
  let R := D-(d+1)
  have hh : start r i + d + R < start r j ∨ start r j + d + R < start r i := by
    cases r <;> simp [start,offset,R,D] <;> unfold D at hs <;> omega
  have ht := separated_shift b z Δ hd hd i j R hh
  rw [show i.val-j.val+(j.val-i.val) = R + (d+1) by unfold R; unfold D at *; omega,
    pow_add,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2^R)).trans ?_
  rw [mul_assoc,shiftError_mul]
  exact le_add_of_nonneg_left (mul_nonneg hc.le hc.le)

theorem xxz_decay (r : Bool) (d : ℕ) :
    Clustering (freeExponent b z Δ) r d := by
  let c := corrCost (controlSize b z Δ d) d
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  have hc : Tendsto (fun R : ℕ => c * (2:ℝ)⁻¹ ^ R) atTop (𝓝 0) := by
    simpa using h.const_mul c
  intro ε hε
  obtain ⟨R,hR⟩ := (hc.eventually_le_const hε).exists
  have hp : 0 ≤ c := (corrCost_pos _ _).le
  refine ⟨R,c,hp,?_⟩
  filter_upwards [eventually_ge_atTop d] with n hn
  have hb (i j : Site d n) : covariance (freeExponent b z Δ) r d n i j ≤
      c * (2:ℝ)⁻¹ ^ (i.val-j.val+(j.val-i.val)) := by
    dsimp only [covariance]
    rw [root_eq _ (free_self _ _ _ _)]
    exact (Complex.re_le_norm _).trans (centred_exp b z Δ r hn i j)
  constructor
  · exact fun i j => (hb i j).trans (mul_le_of_le_one_right hp
      (pow_le_one₀ (by norm_num) (by norm_num)))
  · intro i j hij
    exact (hb i j).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num) (by omega : R ≤ i.val-j.val+(j.val-i.val))) hp).trans hR)

theorem actual_refresh (r : Bool) (d : ℕ) :
    Tendsto (fun n => traceNorm (Gibbs.difference (root (freeExponent b z Δ)) r d n)) atTop (𝓝 0) :=
  refresh_limit (free_self b z Δ) (variance_limit (xxz_decay b z Δ r d))

#print axioms shiftError_mul
#print axioms centred_exp
#print axioms xxz_decay
#print axioms actual_refresh

end XXZ.AnnalsGibbs.Gibbs.Bond
end
