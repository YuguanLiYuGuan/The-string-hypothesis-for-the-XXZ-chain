import XXZ.PhaseFourSiteFusionTrace

/-! Step65_station §1.1, (4) for the explicit finite sum in (5).
The constants here require no arithmetic restriction on η. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion
open Bethe Step37 Step33

variable {n M : ℕ} {η u v : ℂ} {θ : FcSite n}

structure Strip (M : ℕ) (η u : ℂ) : Prop where
  left : 1 ≤ u.re
  right : u.re ≤ 2
  width : M*|η.re| ≤ 1/8

theorem hyperbolic_upper (hv : |v.re| ≤ 5) :
    ‖cosh v‖ ≤ Real.exp 5 ∧ ‖sinh v‖ ≤ Real.exp 5 := by
  have h₁ : ‖exp v‖ ≤ Real.exp 5 := by
    rw [norm_exp]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) hv)
  have h₂ : ‖exp (-v)‖ ≤ Real.exp 5 := by
    rw [norm_exp,neg_re]
    exact Real.exp_le_exp.mpr (le_trans (neg_le_abs _) hv)
  unfold cosh sinh
  rw [norm_div,norm_div,norm_ofNat]
  constructor
  · linarith [norm_add_le (exp v) (exp (-v))]
  linarith [norm_sub_le (exp v) (exp (-v))]

theorem hyperbolic_lower (hv : 1/2 ≤ v.re) :
    1/4 ≤ ‖cosh v‖ ∧ 1/4 ≤ ‖sinh v‖ := by
  have h₁ : v.re + 1 ≤ ‖exp v‖ := by
    rw [norm_exp]
    exact Real.add_one_le_exp _
  have h₂ : ‖exp (-v)‖ ≤ 1 := by
    rw [norm_exp,neg_re]
    exact Real.exp_le_one_iff.mpr (by linarith)
  unfold cosh sinh
  rw [norm_div,norm_div,norm_ofNat]
  constructor
  · have h := norm_sub_norm_le (exp v) (-exp (-v))
    rw [norm_neg,sub_neg_eq_add] at h
    linarith
  linarith [norm_sub_norm_le (exp v) (exp (-v))]

theorem Strip.multiple (h : Strip M η u) (j : ℕ) (hj : j ≤ M) : |(j*η).re| ≤ 1/8 := by
  simp only [mul_re,natCast_re,natCast_im,zero_mul,sub_zero,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (abs_nonneg _)).trans h.width

theorem Strip.shifted (h : Strip M η u) (j : ℕ) (hj : j ≤ M) :
    1/2 ≤ (shift η u j).re ∧ |(shift η u j).re| ≤ 5 := by
  have h₁ := abs_le.mp (h.multiple j hj)
  have h₂ := h.left
  have h₃ := h.right
  rw [shift,add_re,abs_le]
  constructor
  · linarith
  constructor <;> linarith

theorem Strip.head (h : Strip M η u) : |(2*u+M*η).re| ≤ 5 := by
  have h₁ := abs_le.mp (h.multiple M le_rfl)
  have h₂ := h.left
  have h₃ := h.right
  rw [add_re,two_mul,add_re,abs_le]
  constructor <;> linarith

theorem eight : 4 * Real.exp 5 ≤ Real.exp 8 := by
  rw [show (8:ℝ) = 3+5 by norm_num,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le

theorem Strip.ratios (h : Strip M η u) : Ratios (cshift η u) M (Real.exp 8) := by
  refine ⟨Real.one_le_exp (by norm_num),fun j hj =>
    cosh_right (lt_of_lt_of_le (by norm_num) (h.shifted j hj).1),?_⟩
  intro i hi j hj
  have h₁ := (hyperbolic_upper (h.shifted i hi).2).1
  have h₂ := (hyperbolic_lower (h.shifted j hj).1).1
  unfold cshift
  rw [norm_div,div_le_iff₀ (by linarith : 0 < ‖cosh (shift η u j)‖)]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos 8).le
  linarith [eight]

theorem Strip.weights (h : Strip M η u) (hθ : ∀ i, ‖θ i‖ ≤ 1/8) :
    Weights M η (fun i => u+θ i) (Real.exp 8) ∧
    Weights M η (fun i => u-θ i) (Real.exp 8) := by
  have H (a : ℂ) (ha : |a.re| ≤ 5) : ‖sinh a‖ ≤ Real.exp 8 :=
    (hyperbolic_upper ha).2.trans (Real.exp_le_exp.mpr (by norm_num))
  have hp := (Real.exp_pos 8).le
  have ho (j : ℕ) (hj : j ≤ M) := H (j*η) (le_trans (h.multiple j hj) (by norm_num))
  refine ⟨⟨hp,?_,ho⟩,⟨hp,?_,ho⟩⟩ <;> intro i j hj <;> apply H <;>
    have h₁ := abs_le.mp (h.multiple j hj) <;>
    have h₂ := abs_le.mp ((abs_re_le_norm _).trans (hθ i)) <;>
    have h₃ := h.left <;> have h₄ := h.right <;>
    simp only [add_re,sub_re,abs_le] <;> constructor <;> linarith

end XXZ.Step61.Site.Fusion

end

/-! Step65_station §1.1. The only dependence on the fusion index
in the bound comes from taking the trace over M+1 auxiliary
coordinates. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion
open Bethe Step37 Step33

variable {n M : ℕ} {η u : ℂ} {θ : FcSite n}

theorem head_simplify (h : Strip M η u) :
    weight η u * (sinh (2*u+M*η) * cosh u / (sinh (2*u) * cshift η u M)) =
      sinh η * sinh (2*u+M*η) / (cosh u * cshift η u M) := by
  have hp : 0 < u.re := by linarith [h.left]
  have ha : sinh u ≠ 0 := Step60.Fusion.sinh_right hp
  have hb := cosh_right hp
  have hc := h.ratios.regular M le_rfl
  rw [weight,sinh_two_mul]
  field_simp

theorem head_bound (h : Strip M η u) :
    ‖weight η u * (sinh (2*u+M*η) * cosh u / (sinh (2*u) * cshift η u M))‖ ≤
      ‖sinh η‖ * Real.exp 11 := by
  have hp : 1/2 ≤ u.re := by linarith [h.left]
  have ha := (hyperbolic_lower hp).1
  have hb : 1/4 ≤ ‖cshift η u M‖ := (hyperbolic_lower (h.shifted M le_rfl).1).1
  have hc := (hyperbolic_upper h.head).2
  have hd := mul_le_mul ha hb (by norm_num) (norm_nonneg _)
  have hg : 16 * Real.exp 5 ≤ Real.exp 11 := by
    have e : 4 ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
    have p := mul_le_mul e e (by norm_num) (Real.exp_pos _).le
    rw [show (11:ℝ) = 3+3+5 by norm_num,Real.exp_add,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  rw [head_simplify h,norm_div,norm_mul,norm_mul,div_le_iff₀ (by linarith :
    0 < ‖cosh u‖ * ‖cshift η u M‖),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hd (Real.exp_pos 11).le]

theorem auxiliary_power (hn : 0 < n) :
    Real.exp 11 * ((2*Real.exp 8)^(2*n) *
      (Real.exp 8^(2+2*n)*((2*Real.exp 8)^(2*n)*1))) ≤ Real.exp (81*n) := by
  have h₀ : 2 * Real.exp 8 ≤ Real.exp 9 := by
    rw [show (9:ℝ) = 1+8 by norm_num,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ (2*n)
  calc
    _ ≤ Real.exp 11 * ((Real.exp 9)^(2*n) *
        (Real.exp 8^(2+2*n)*(Real.exp 9^(2*n)*1))) := by gcongr
    _ ≤ _ := by
      simp only [mul_one,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
      push_cast
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith

theorem amplitude_bound (hn : 0 < n) (h : Strip M η u) (hθ : ∀ i, ‖θ i‖ ≤ 1/8)
    (s t : Word n) :
    ‖amplitude M η u θ s t‖ ≤ (M+1:ℝ) * ‖sinh η‖ * Real.exp (81*n) := by
  obtain ⟨h₁,h₂⟩ := h.weights hθ
  rw [amplitude,Matrix.smul_apply,smul_eq_mul,norm_mul]
  apply (mul_le_mul (head_bound h) (trace_bound h.ratios h₁ h₂ s t)
    (norm_nonneg _) (by positivity)).trans
  have hg := mul_le_mul_of_nonneg_left (auxiliary_power hn)
    (by positivity : 0 ≤ (M+1:ℝ) * ‖sinh η‖)
  convert hg using 1
  ring

end XXZ.Step61.Site.Fusion

end
