import AnnalsGibbs.DVIIIRatDecay
import AnnalsGibbs.DVIIIRatWeights
import AnnalsGibbs.DVIIIModel

/-! On the rational centre line the weighted Hilbert-Schmidt form is conserved. Trace over the physical spin only after multiplying the two actions. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion.Spin (EndSpace depth opposite depth_le opposite_spec spinLift lowerIndex higherIndex reflected residue residue_trace Label residue_continuous trace_continuous)
set_option maxHeartbeats 1150000
variable {M k : ℕ} {η v : ℂ} {G H : EndSpace M} {Q : EndSpace M → ℝ}

open Step61.Site.Fusion.Spin.MetricForm (auxAdj form form_split form_smul form_continuous)
open Step61.Site.Fusion.Spin.Exchange (matrix)
open Step61.Site.Fusion.Spin (State)

def hsForm (M : ℕ) (G : EndSpace M) := (auxAdj (den M) G * G).trace.re

theorem hs_eq (M : ℕ) :
    hsForm M = form (den M) (matrix M M 1 0) := by
  funext G
  have hu := Sine.rad_unit M (a:=1) (t:=0) (by norm_num)
  rw [ofReal_zero,ofReal_one] at hu
  have h := Sine.reg M (a:=1) (by norm_num)
  rw [ofReal_one] at h
  rw [hsForm,form,Sine.pairing_center h (by simp) hu,
    show (M:ℂ)+1 = ((M+1:ℝ):ℂ) by push_cast; rfl,re_ofReal_mul,
    mul_div_cancel_left₀ _ (by positivity)]

theorem hs_nonneg (M : ℕ) (G : EndSpace M) : 0 ≤ hsForm M G := by
  have hu := Sine.rad_unit M (a:=1) (t:=0) (by norm_num)
  rw [ofReal_zero,ofReal_one] at hu
  have h := Sine.reg M (a:=1) (by norm_num)
  rw [ofReal_one] at h
  rw [hs_eq]
  exact Sine.form_center h (by simp) hu (balance M).positive G

theorem hs_cont (M : ℕ) : Continuous (hsForm M) := by
  have h : Continuous (fun G : EndSpace M => auxAdj (den M) G) := by
    apply continuous_matrix
    intro i j
    exact continuous_const.mul (continuous_star.comp (continuous_apply_apply j i))
  exact continuous_re.comp (h.mul continuous_id).matrix_trace

theorem lift_trace (G H : EndSpace M) :
    (spinLift G * spinLift H).trace = 2 * (G * H).trace := by
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,spinLift,Fintype.sum_prod_type,
    two_mul,Finset.sum_add_distrib]

def out (η v : ℂ) (G : EndSpace M) :=
  L M η (v+η) * spinLift G * (-L M η (-v-M*η))

theorem trace_out (η v : ℂ) (G H : EndSpace M) :
    (out η v G * out η v H).trace = scalar M η v * scalar M η v * (2*(G*H).trace) := by
  let A := L M η (v+η)
  let B := -L M η (-v-M*η)
  have he : B*A = scalar M η v • 1 := scalar_eq M η v
  change (A * spinLift G * B * (A * spinLift H * B)).trace = _
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc _ B A,he,mul_smul_comm,
    Matrix.mul_one,smul_mul_assoc,smul_mul_assoc,trace_smul,trace_mul_cycle]
  simp only [←Matrix.mul_assoc,he,smul_mul_assoc,Matrix.one_mul,trace_smul,
    smul_eq_mul,lift_trace,mul_assoc]

theorem sum_trace (η v : ℂ) (G H : EndSpace M) :
    (∑ i : Label, (localAction η v G i.2 i.1 * localAction η v H i.1 i.2).trace) =
      (out η v G * out η v H).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,localAction,out,
    Matrix.of_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Finset.sum_add_distrib]
  ring

theorem mid_conservation (M : ℕ) (x : ℝ) : Conservation I (mid M x) (hsForm M) where
  sum G := by
    let v := mid M x
    have hh := (mirror M x).scalar (balance M)
    have he : scalar M I v * scalar M I v = ((‖scalar M I v‖^2:ℝ):ℂ) := by
      conv_lhs => rhs; rw [←hh]
      rw [mul_conj,normSq_eq_norm_sq]
    simp only [hsForm,adj_action (balance M) (mirror M x),←Complex.re_sum]
    rw [sum_trace,trace_out,he,re_ofReal_mul,factor]
    rw [two_mul,add_re]
    unfold v
    ring
  split G := by
    have hu := Sine.rad_unit M (a:=1) (t:=0) (by norm_num)
    rw [ofReal_zero,ofReal_one] at hu
    rw [hs_eq]
    exact form_split hu (balance M).positive G

theorem centre_blocks {x : ℝ} (hx : x ≠ 0) (hm : 0 < M) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ n (G : EndSpace M), G.trace = 0 →
      paths I (pt M x 0) (hsForm M) n G / factor M I (pt M x 0)^n ≤
        B * Real.exp (-γ*n) * hsForm M G := by
  refine physical_blocks hx hm ?_ (hs_nonneg M) (hs_cont M) ?_
  · rw [show pt M x 0 = mid M x by simp [pt,mid]]
    exact mid_conservation M x
  · rw [hs_eq]
    exact form_smul _ _

#print axioms hs_eq
#print axioms hs_nonneg
#print axioms hs_cont
#print axioms lift_trace
#print axioms trace_out
#print axioms sum_trace
#print axioms mid_conservation
#print axioms centre_blocks
end XXZ.AnnalsGibbs.Product.Rational
end