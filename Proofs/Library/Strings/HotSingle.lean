import StringsIX.LowerIXNormalization
import StringsIX.ReturnIXOperator

/-! One-site term of the zero inverse temperature check in §5.6. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix Finset XXZ.StringsIX.Returns
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1350000
variable (c : Model) {n : ℕ}
theorem hot_block (a x : Bool) (κ : ℂ) :
    c.localBlock (x,x) κ (c.terminal a) (c.terminal a) * c.spinSign a x =
      (if a = x then sinh (c.w/2) else sinh ((c.w-κ)/2)) / c.scale κ := by
  have ho : Spin.opposite (M:=c.s) (c.terminal a,x) ≠ (c.terminal a,x) := by
    cases x <;> simp [Spin.opposite]
  simp only [localBlock,Matrix.smul_apply,smul_eq_mul,block,Matrix.of_apply,Spin.L,ho,
    ite_true,ite_false,mul_one,mul_zero,add_zero,c.depth_terminal,Spin.S]
  by_cases h : a=x
  · simp only [h,ite_true,Nat.sub_zero,c.shift,spinSign]
    rw [show (c.w-κ)/2+(c.p*↑Real.pi*I+κ/2) = c.w/2+c.p*↑Real.pi*I by ring,
      Ends.sinh_period,div_eq_inv_mul]
    change _ * (c.phase * _) * c.phase = _
    rw [mul_assoc, mul_right_comm c.phase, c.phase_sq,one_mul]
    ring
  simp [h,spinSign,div_eq_inv_mul]

def hotFactor := cosh (c.w/2) / (4 * sinh (c.w/2))

theorem hot_single (a x : Bool) :
    c.Oword a [(x,x)] = if a = x then c.hotFactor else -c.hotFactor := by
  rw [Oword,Eword,E_one,scalar_cons,scalar_nil,mul_one]
  have h := ((c.a_local (x,x) (c.terminal a) (c.terminal a)).differentiableAt.hasDerivAt.mul_const
    (c.spinSign a x)).deriv
  simp only [derivM,inputD]
  rw [←h]
  have he :
      (fun κ => c.localBlock (x,x) κ (c.terminal a) (c.terminal a)*c.spinSign a x) =
        fun κ => (if a=x then sinh (c.w/2) else sinh ((c.w-κ)/2)) / c.scale κ :=
    funext (c.hot_block a x)
  rw [he]
  have hn : c.scale 0 ≠ 0 := by rw [c.scale_zero]; exact c.bulk_ne
  have hb := c.bulk_ne
  by_cases e : a=x
  · simp only [e,ite_true]
    rw [((hasDerivAt_const (0:ℂ) (sinh (c.w/2))).fun_div c.lower_scale_deriv hn).deriv,
      c.scale_zero,hotFactor]
    field_simp
    ring
  simp only [e,ite_false]
  have hx := (Complex.hasDerivAt_sinh _).comp (0:ℂ)
    (((hasDerivAt_id' (0:ℂ)).const_sub c.w).div_const 2)
  change deriv (fun κ => (Complex.sinh ∘ (fun κ => (c.w-κ)/2)) κ / c.scale κ) 0 = _
  rw [(hx.fun_div c.lower_scale_deriv hn).deriv,c.scale_zero,hotFactor]
  simp only [Function.comp_apply,sub_zero]
  field_simp
  ring

theorem hot_matrix (a : Bool) (x : Bits 1) :
    c.O a 1 x x = if a = x 0 then c.hotFactor else -c.hotFactor := by
  simpa [O,letters,List.ofFn_succ] using c.hot_single a (x 0)

#print axioms hot_block
#print axioms hot_single
#print axioms hot_matrix
end XXZ.StringsIX.Resonance.Model
end
