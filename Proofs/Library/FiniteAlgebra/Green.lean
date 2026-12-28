import XXZ.PhaseThreeParameterPositive
import Mathlib.Analysis.SpecialFunctions.Arcosh
section
-- PhaseThreeGreen

/-! Step 61, lead §§4–6. Estimate the Green function of [-1,1]
from the values at all denominators, prior to passing to a weak limit. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Arithmetic

def focal (z : ℂ) : ℝ := (‖z-1‖ + ‖z+1‖)/2
def green (z : ℂ) : ℝ := Real.arcosh (focal z)

theorem focal_ge (z : ℂ) : 1 ≤ focal z := by
  have h := norm_sub_le (z+1) (z-1)
  rw [show z+1-(z-1) = 2 by ring,Complex.norm_ofNat] at h
  unfold focal; linarith

theorem green_nonneg (z : ℂ) : 0 ≤ green z :=
  Real.arcosh_nonneg (focal_ge z)

theorem green_continuous : Continuous green :=
  Real.continuousOn_arcosh.comp_continuous
    (show Continuous focal by unfold focal; fun_prop) (fun z => focal_ge z)

theorem lift_pair (z : ℂ) : ∃ w : ℂ, 1 ≤ ‖w‖ ∧ w+w⁻¹ = 2*z := by
  obtain ⟨a,ha⟩ := Complex.cos_surjective z
  let w := Complex.exp (a * Complex.I)
  have h : w+w⁻¹ = 2*z := by
    rw [←ha,Complex.cos,neg_mul,Complex.exp_neg]
    unfold w; ring
  rcases le_total 1 ‖w‖ with he|he
  · exact ⟨w,he,h⟩
  refine ⟨w⁻¹,?_,by rw [inv_inv,add_comm,h]⟩
  rw [norm_inv]
  exact (one_le_inv₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _))).mpr he

theorem green_log {w z : ℂ} (hw : 1 ≤ ‖w‖) (he : w+w⁻¹ = 2*z) :
    green z = Real.log ‖w‖ := by
  have hp : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw
  have hn : w ≠ 0 := norm_pos_iff.mp hp
  have e (v : ℂ) (hv : v^2=1) : ‖z+v‖ = ‖w+v‖^2/(2*‖w‖) := by
    have a : (z+v)*(2*w)=(w+v)^2 := by
      have b : (2*z)*w = w^2+1 := by rw [←he,add_mul,inv_mul_cancel₀ hn,sq]
      linear_combination b - hv
    rw [eq_div_iff (by positivity),show (2:ℝ)=‖(2:ℂ)‖ from (Complex.norm_ofNat 2).symm,←norm_mul,←norm_mul,
      ←norm_pow,a]
  have a : focal z = Real.cosh (Real.log ‖w‖) := by
    rw [focal,sub_eq_add_neg,e (-1) (by norm_num),e 1 (by simp),←sub_eq_add_neg,
      Real.cosh_log hp,←add_div,add_comm (‖w-1‖^2),parallelogram_law_with_norm ℝ w (1:ℂ),
      norm_one]
    field_simp
    <;> ring
  rw [green,a,Real.arcosh_cosh (Real.log_nonneg hw)]

theorem angle_shift (n : ℕ) {w z : ℂ} (he : w+w⁻¹=2*z) (hw : w ≠ 0) :
    (polyC (angleQ (n+2))).eval (2*z) =
      w^(n+1)+w⁻¹*(polyC (angleQ (n+1))).eval (2*z) := by
  induction n with
  | zero => simp [angleQ_two,angleQ_one,polyC,he]
  | succ n ih =>
    rw [angleQ_add_two (n+1)]
    simp only [polyC,Polynomial.map_sub,Polynomial.map_mul,map_X,eval_sub,eval_mul,eval_X]
    unfold polyC at ih
    rw [←he] at ih ⊢
    rw [show n+1+1=n+2 by rfl,ih,pow_succ _ (n+1)]
    field_simp
    <;> ring

theorem angle_norm (n : ℕ) (z : ℂ) :
    test (angleQ (n+1)) z ≤ (n+1:ℝ)*Real.exp (n * green z) := by
  obtain ⟨w, hw, he⟩ := lift_pair z
  rw [green_log hw he,Real.exp_nat_mul,Real.exp_log (by linarith)]
  have hp := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hw)
  unfold test
  induction n with
  | zero => simp [angleQ_one,polyC]
  | succ n ih =>
    rw [angle_shift n he hp]
    apply (norm_add_le _ _).trans
    rw [norm_pow, norm_mul,norm_inv,Nat.cast_succ]
    have hi : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw
    have hb := mul_le_mul hi ih (norm_nonneg _) zero_le_one
    have ha := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (Nat.le_succ n))
      (show 0 ≤ (n:ℝ)+1 by positivity)
    rw [Nat.succ_eq_add_one] at ha
    linarith


theorem green_sum (P : ℤ[X]) (hp : 0 < P.natDegree) (hr : NoRealRoots P) (n : ℕ) :
    angleValue P (n+1) ≤ Real.log (n+1:ℝ) + n * rootAvg P green := by
  have h (m : Multiset ℂ) (h : ∀ z ∈ m, 0 < test (angleQ (n+1)) (z/2)) :
      (m.map (fun z => Real.log (test (angleQ (n+1)) (z/2)))).sum ≤
        m.card * Real.log (n+1:ℝ) + n*(m.map (fun z => green (z/2))).sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      have hl := Real.log_le_log (h a (Multiset.mem_cons_self a m)) (angle_norm n (a/2))
      rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at hl
      specialize ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
      simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
      linarith
  have e : ∀ z ∈ (polyC P).roots, 0 < test (angleQ (n+1)) (z/2) := by
    intro z hz
    rw [test,mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
    exact norm_pos_iff.mpr (hr.angleQ (by omega) z hz)
  specialize h _ e
  rw [card_roots_polyC] at h
  rw [angleValue_eq (by rintro rfl; simp at hp) hr (by omega),rootAvg,rootAvg,
    div_le_iff₀ (show 0 < (P.natDegree:ℝ) by exact_mod_cast hp),add_mul,mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast hp.ne' : (P.natDegree:ℝ) ≠ 0)]
  rwa [mul_comm (Real.log _)]

theorem green_lower (P : ℤ[X]) (hp : 0 < P.natDegree) (hr : NoRealRoots P)
    {b : ℝ} (hb : ∀ s : ℕ, 3 ≤ s → b ≤ angleValue P s / (↑(s-1:ℕ):ℝ)) :
    b ≤ rootAvg P green := by
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul 2
  have ht' : Tendsto (fun n : ℕ => 2*(Real.log (2*n)/(2*n))+rootAvg P green)
      atTop (𝓝 (rootAvg P green)) := by
    simpa using h.add_const (rootAvg P green)
  apply ge_of_tendsto ht'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have h1 := hb (n+1) (by omega)
  rw [Nat.add_sub_cancel,le_div_iff₀ hpos] at h1
  have hh := green_sum P hp hr n
  have hl := Real.log_le_log (by positivity : 0 < (n:ℝ)+1)
    (by linarith : (n:ℝ)+1 ≤ 2*n)
  rw [show 2*(Real.log (2*n)/(2*(n:ℝ))) = Real.log (2*n)/n by field_simp]
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [add_mul,div_mul_cancel₀ _ hpos.ne']
  linarith

theorem joint_green :
    ∀ᶠ n in atTop, 0.000000000316 ≤ rootAvg (xxzPoly n) green := by
  filter_upwards [Step61.Fixed.Uniform.all_denominators,eventually_ge_atTop 2] with n hn h2
  exact green_lower _ (xxzPoly_pos h2) (xxzPoly_noReal _) hn

end XXZ.Arithmetic
end
end
