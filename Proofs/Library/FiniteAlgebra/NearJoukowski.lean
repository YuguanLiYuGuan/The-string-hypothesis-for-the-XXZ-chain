import XXZ.PhaseThreeNearGrid

/-! Step 63, comparison §2, and Step 65, limits §1.
Use the Chebyshev polynomial of ArithmeticAngles to evaluate the
whole grid with both endpoints omitted. Ratios of nested grids
avoid the endpoint factors. -/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Arithmetic.Near

theorem exists_inner {z : ℂ} (hz : z.im ≠ 0) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ w + w⁻¹ = z := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-4) (by decide : 0 < 2)
  let w := (z+r)/2
  have h : w * (z-w) = 1 := by
    unfold w
    linear_combination -hr/4
  have h0 := left_ne_zero_of_mul (h.trans_ne one_ne_zero)
  have hi : w⁻¹ = z-w := (inv_eq_of_mul_eq_one_right h)
  have he : w+w⁻¹ = z := by rw [hi]; ring
  rcases lt_trichotomy ‖w‖ 1 with hw|hw|hw
  · exact ⟨w,h0,hw,he⟩
  · rw [Complex.inv_eq_conj hw] at he
    exact False.elim (hz (by rw [← he]; simp))
  · exact ⟨w⁻¹,inv_ne_zero h0,by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw,
      by rw [inv_inv,add_comm,he]⟩

def rho (z : ℂ) : ℂ := if h : z.im ≠ 0 then (exists_inner h).choose else 0

theorem rho_spec {z : ℂ} (hz : z.im ≠ 0) :
    rho z ≠ 0 ∧ ‖rho z‖ < 1 ∧ rho z + (rho z)⁻¹ = z := by
  rw [rho,dite_eq_left hz]
  exact (exists_inner hz).choose_spec

theorem angleQ_inner {z w : ℂ} (hw : w ≠ 0) (he : w+w⁻¹=z) (m : ℕ) :
    w^m * (polyC (angleQ m)).eval z * (1-w^2) = w*(1-(w^2)^m) := by
  have hh : w*z = w^2+1 := by rw [← he,mul_add,mul_inv_cancel₀ hw,sq]
  induction m using Nat.twoStepInduction with
  | zero => simp [angleQ,polyC]
  | one => simp [angleQ_one,polyC]
  | more m h₀ h₁ =>
    have hq : (polyC (angleQ (m+2))).eval z =
        z * (polyC (angleQ (m+1))).eval z - (polyC (angleQ m)).eval z := by
      rw [angleQ_add_two,polyC,Polynomial.map_sub,Polynomial.map_mul,map_X,
        eval_sub,eval_mul,eval_X]
      rfl
    rw [hq]
    linear_combination (w^2+1)*h₁ - w^2*h₀ +
      w^(m+1)*(polyC (angleQ (m+1))).eval z*(1-w^2)*hh

def errorTerm (m : ℕ) (z : ℂ) := Real.log ‖1 - (rho z ^ 2)^m‖

def E (n m : ℕ) := ((zeros n).map (errorTerm m)).sum / W n

theorem rho_sq_lt {z : ℂ} (hz : z.im ≠ 0) : ‖rho z ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (rho_spec hz).2.1 (by decide)

theorem error_ne {z : ℂ} (hz : z.im ≠ 0) {m : ℕ} (hm : 0 < m) :
    1 - (rho z ^ 2)^m ≠ 0 := by
  have ht : ‖(rho z ^ 2)^m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (rho_sq_lt hz) hm.ne'
  intro h
  rw [← sub_eq_zero.mp h,norm_one] at ht
  exact lt_irrefl _ ht

theorem log_angleQ {z : ℂ} (hz : z.im ≠ 0) {m : ℕ} (hm : 0 < m) :
    Real.log ‖(polyC (angleQ m)).eval z‖ =
      errorTerm m z - errorTerm 1 z - ((m:ℝ)-1) * Real.log ‖rho z‖ := by
  obtain ⟨h₀,_,he⟩ := rho_spec hz
  have h := angleQ_inner h₀ he m
  have hm' := error_ne hz hm
  have h' := mul_ne_zero h₀ hm'
  have ha := left_ne_zero_of_mul (h.trans_ne h')
  have hb := right_ne_zero_of_mul (h.trans_ne h')
  have hl := congrArg (fun t : ℂ => Real.log ‖t‖) h

  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb),
    norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul ha))
      (norm_ne_zero_iff.mpr (right_ne_zero_of_mul ha)),norm_pow,Real.log_pow,
    norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h₀) (norm_ne_zero_iff.mpr hm')] at hl
  rw [errorTerm,errorTerm,pow_one]
  linarith

theorem E_tendsto (n : ℕ) : Tendsto (E n) atTop (𝓝 0) := by
  have ha (z : ℂ) (hz : z ∈ zeros n) :
      Tendsto (fun m => errorTerm m z) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (rho_sq_lt (xxzPoly_noReal n z hz))
    simpa only [errorTerm,sub_zero,norm_one,Real.log_one] using
      ((tendsto_const_nhds (x := (1:ℂ))).sub h).norm.log (by simp)
  unfold E
  suffices h : Tendsto (fun m => ((zeros n).map (errorTerm m)).sum) atTop (𝓝 0) by
    simpa only [zero_div] using h.div_const (W n)
  generalize zeros n = s at ha ⊢
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero,Multiset.sum_zero]; exact tendsto_const_nhds
  | cons z s ih =>
    simpa only [Multiset.map_cons,Multiset.sum_cons,zero_add] using
      (ha z (Multiset.mem_cons_self _ _)).add
        (ih (fun w hw => ha w (Multiset.mem_cons_of_mem hw)))

end XXZ.Arithmetic.Near
