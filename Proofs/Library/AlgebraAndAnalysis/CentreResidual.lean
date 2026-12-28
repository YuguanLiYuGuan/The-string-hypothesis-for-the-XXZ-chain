import XXZ.Paper93BCentreCoefficients

/-!
# The residual derivative in the root coordinates of §7.3

Along x_b ↦ x_b + t, the polynomials P and f vary by a linear and a
quadratic pencil. When we subtract the two logarithmic derivatives at
the same moving point, the derivative of that point cancels.
-/

noncomputable section
open Finset Polynomial Matrix Lagrange Filter
open scoped Topology
open XXZ.Step70.Volume
namespace XXZ.Paper93B.Centre

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
  {z : ι → ℂ} {x : Fin k → ℂ} {P S : ℂ[X]}

private def qlin (P S : ℂ[X]) (r : ℂ) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun U := -(((derivative (change P S U 0)).eval r * (centre P S).eval r -
    (change P S U 0).eval r * (derivative (centre P S)).eval r) / ((centre P S).eval r)^2)
  map_add' U V := by
    have h : change P S (U + V) 0 = change P S U 0 + change P S V 0 := by
      simp only [change, derivative_add, map_zero]; ring
    simp only [h, derivative_add, eval_add]
    ring
  map_smul' t U := by
    have h : change P S (t • U) 0 = t • change P S U 0 := by
      simp only [change, smul_eq_C_mul, derivative_mul, derivative_C, map_zero]; ring
    simp only [h, map_smul, eval_smul, RingHom.id_apply, smul_eq_mul]
    ring

private theorem rootBlock_apply (hf : ∀ i, (centre (nodal univ x) S).eval (x i) ≠ 0)
    (a b : Fin k) :
    rootBlock x S a b =
      qlin (nodal univ x) S (x a) (columnPoly x 1 b) := by
  let U := columnPoly x 1 b
  have hu : U.natDegree < k := by
    unfold U columnPoly
    apply (natDegree_C_mul_le _ _).trans_lt
    rw [leave_degree]
    have h := b.isLt
    omega
  have he := U.as_sum_range_C_mul_X_pow' hu
  rw [← Fin.sum_univ_eq_sum_range] at he
  have h := congrArg (qlin (nodal univ x) S (x a)) he
  simp only [← smul_eq_C_mul, map_sum, map_smul, smul_eq_mul] at h
  rw [rootBlock, Matrix.mul_apply]
  refine Eq.trans ?_ h.symm
  refine sum_congr rfl fun j _ => ?_
  simp only [quotientP, differential, Matrix.of_apply]
  rw [(((change (nodal univ x) S (X^j.val) 0).hasDerivAt (x a)).fun_div
    ((centre (nodal univ x) S).hasDerivAt (x a)) (hf a)).deriv, mul_comm]
  rfl

def shiftRoot (x : Fin k → ℂ) (b : Fin k) (t : ℂ) (a : Fin k) :=
  x a + if a = b then t else 0

@[simp] theorem shiftRoot_zero (x : Fin k → ℂ) (b : Fin k) : shiftRoot x b 0 = x := by
  funext i; simp [shiftRoot]

theorem shiftRoot_deriv (x : Fin k → ℂ) (a b : Fin k) :
    HasDerivAt (fun t => shiftRoot x b t a) (if a = b then 1 else 0) 0 := by
  by_cases h : a = b
  · simpa [shiftRoot, h] using (hasDerivAt_id' (0:ℂ)).const_add (x b)
  · simp [shiftRoot, h, hasDerivAt_const]

theorem shiftRoot_nodal (x : Fin k → ℂ) (b : Fin k) (t : ℂ) :
    nodal univ (shiftRoot x b t) = nodal univ x + Polynomial.C t * columnPoly x 1 b := by
  have he : nodal (univ.erase b) (shiftRoot x b t) = nodal (univ.erase b) x := by
    simp only [nodal_eq]
    exact prod_congr rfl fun j hj => by simp [shiftRoot, (mem_erase.mp hj).1]
  rw [nodal_eq_mul_nodal_erase (v := shiftRoot x b t) (mem_univ b),
    nodal_eq_mul_nodal_erase (v := x) (mem_univ b), he]
  have h : leave x b = nodal (univ.erase b) x := rfl
  simp only [columnPoly, h, shiftRoot, ite_true, map_add, Pi.one_apply, map_neg, map_one]
  ring

private theorem derivative_eval_pencil (A B D : ℂ[X]) {y : ℂ → ℂ} {v : ℂ}
    (hy : HasDerivAt y v 0) :
    HasDerivAt (fun t => (A + Polynomial.C t * B + Polynomial.C (t^2) * D).eval (y t))
      ((derivative A).eval (y 0) * v + B.eval (y 0)) 0 := by
  have h (F : ℂ[X]) := (F.hasDerivAt (y 0)).comp 0 hy
  have hi := hasDerivAt_id' (0:ℂ)
  have hsum := ((h A).add (hi.mul (h B))).add ((hi.pow 2).mul (h D))
  simpa [Function.comp_def, eval_add, eval_mul, eval_C] using! hsum

private theorem ratio_variation (P S U : ℂ[X]) {y : ℂ → ℂ} {v : ℂ}
    (hy : HasDerivAt y v 0) (hf : (centre P S).eval (y 0) ≠ 0) :
    HasDerivAt (fun t =>
      (derivative (centre P S)).eval (y t) / (centre P S).eval (y t) -
      (derivative (centre (P + Polynomial.C t * U) S)).eval (y t) /
        (centre (P + Polynomial.C t * U) S).eval (y t)) (qlin P S (y 0) U) 0 := by
  let F := centre P S
  let A := change P S U 0
  let B := centre U 0
  let T (t : ℂ) := F + Polynomial.C t * A + Polynomial.C (t^2) * B
  have ht (t : ℂ) : centre (P + Polynomial.C t * U) S = T t := by
    simpa [F, A, B, T] using centre_expand P S U 0 t
  have he : T 0 = F := by simp [T]
  have h₁ := derivative_eval_pencil F A B hy
  have h₂ : HasDerivAt (fun t => (derivative (T t)).eval (y t))
      ((derivative (derivative F)).eval (y 0)*v + (derivative A).eval (y 0)) 0 := by
    simpa only [T, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add]
      using derivative_eval_pencil (derivative F) (derivative A) (derivative B) hy
  have h₃ := (((derivative F).hasDerivAt (y 0)).comp 0 hy).fun_div ((F.hasDerivAt (y 0)).comp 0 hy) hf
  have h₄ := h₂.fun_div h₁ (show (T 0).eval (y 0) ≠ 0 by rw [he]; exact hf)
  have h := h₃.sub h₄
  simp only [ht]
  convert h using 1
  · rfl
  change -(((derivative A).eval (y 0) * F.eval (y 0) - A.eval (y 0) *
      (derivative F).eval (y 0)) / (F.eval (y 0))^2) = _
  simp only [Function.comp_apply, show F + Polynomial.C (0:ℂ) * A + Polynomial.C ((0:ℂ)^2) * B = F from he, he]
  ring

private theorem log_centre (hx : Function.Injective x) (i : Fin k) (hi : x i ≠ 0)
    (hf : (centre (nodal univ x) S).eval (x i) ≠ 0) :
    (derivative (centre (nodal univ x) S)).eval (x i) / (centre (nodal univ x) S).eval (x i) -
      (x i)⁻¹ - 2 * ∑ b, (x i - x b)⁻¹ = 0 := by
  have he := congrArg (Polynomial.eval (x i)) (centre_ode (nodal univ x) S)
  simp only [eval_mul, eval_add, eval_X, eval_sub, eval_nodal_at_node (mem_univ i),
    eval_zero, mul_zero, add_zero, second_derivative_node hx i] at he
  have hdp := derivative_node_ne hx i
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hi hf) hdp)
  rw [zero_mul]
  field_simp
  simp only [one_div]
  linear_combination -he

private theorem shifted_regular (hx : Function.Injective x) (hd : ∀ i a, z i - x a ≠ 0)
    (hx0 : ∀ i, x i ≠ 0) (b : Fin k) :
    ∀ᶠ t in 𝓝 (0:ℂ), Function.Injective (shiftRoot x b t) ∧
      (∀ i a, z i - shiftRoot x b t a ≠ 0) ∧ (∀ a, shiftRoot x b t a ≠ 0) := by
  have hc (a) := (shiftRoot_deriv x a b).continuousAt
  have hs (a a' : Fin k) : ∀ᶠ t in 𝓝 (0:ℂ), a ≠ a' → shiftRoot x b t a ≠ shiftRoot x b t a' := by
    by_cases h : a = a'
    · exact .of_forall fun _ ne => (ne h).elim
    have he := ((hc a).sub (hc a')).eventually_ne
      (show shiftRoot x b 0 a - shiftRoot x b 0 a' ≠ 0 by
        rw [shiftRoot_zero]; exact sub_ne_zero.mpr (hx.ne h))
    exact he.mono fun _ hh _ => sub_ne_zero.mp hh
  have hu (i) (a) : ∀ᶠ t in 𝓝 (0:ℂ), z i - shiftRoot x b t a ≠ 0 :=
    (continuousAt_const.sub (hc a)).eventually_ne (by simpa only [Pi.sub_apply, shiftRoot_zero] using hd i a)
  have hv (a) : ∀ᶠ t in 𝓝 (0:ℂ), shiftRoot x b t a ≠ 0 :=
    (hc a).eventually_ne (by rw [shiftRoot_zero]; exact hx0 a)
  filter_upwards [eventually_all.mpr (fun a => eventually_all.mpr (hs a)),
    eventually_all.mpr (fun i => eventually_all.mpr (hu i)), eventually_all.mpr hv] with t ht hj h0
  exact ⟨fun i j h => by_contra fun ne => ht i j ne h, hj, h0⟩

/-- Each column of the coefficient root block is the derivative of the
    fixed-f residual when that root alone is displaced. -/
theorem residual_hasDerivAt (hx : Function.Injective x) (hd : ∀ i a, z i - x a ≠ 0)
    (hx0 : ∀ a, x a ≠ 0) (hf : centre (nodal univ x) S = nodal univ z)
    (a b : Fin k) : HasDerivAt (fun t => residual z (shiftRoot x b t) a) (rootBlock x S a b) 0 := by
  let P := nodal univ x
  let U := columnPoly x 1 b
  let y := fun t => shiftRoot x b t a
  have hne (i) : (centre P S).eval (x i) ≠ 0 := by
    rw [show P = nodal univ x from rfl, hf]
    exact eval_nodal_not_at_node fun j _ => (sub_ne_zero.mp (hd j i)).symm
  have hy := shiftRoot_deriv x a b
  have hy0 : y 0 = x a := by simp [y]
  have he := ratio_variation P S U hy (show (centre P S).eval (y 0) ≠ 0 by rw [hy0]; exact hne a)
  have hh : HasDerivAt (fun t => (centre (P + Polynomial.C t * U) S).eval (y t))
      ((derivative (centre P S)).eval (y 0) * (if a = b then 1 else 0) +
       (change P S U 0).eval (y 0)) 0 := by
    have h (t : ℂ) : centre (P + Polynomial.C t * U) S =
        centre P S + Polynomial.C t * change P S U 0 + Polynomial.C (t^2) * centre U 0 := by
      simpa using centre_expand P S U 0 t
    simp only [h]
    exact derivative_eval_pencil _ _ _ hy
  have hu := hh.continuousAt.eventually_ne
    (show (centre (P + Polynomial.C 0 * U) S).eval (y 0) ≠ 0 by simpa [hy0] using hne a)
  rw [rootBlock_apply hne]
  rw [shiftRoot_zero] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [shifted_regular hx hd hx0 b, hu] with t ht hval
  have hnod : P + Polynomial.C t * U = nodal univ (shiftRoot x b t) := (shiftRoot_nodal x b t).symm
  rw [hnod] at hval
  have hlog := log_centre ht.1 a (ht.2.2 a) hval
  have hf0 : (nodal univ z).eval (shiftRoot x b t a) ≠ 0 :=
    eval_nodal_not_at_node fun i _ => (sub_ne_zero.mp (ht.2.1 i a)).symm
  rw [residual, ← XXZ.Step60.Free.nodal_log hf0, hnod, show centre P S = nodal univ z from hf]
  linear_combination hlog

/-- Residual differential, in the coordinate directions x_b. -/
def residualMatrix (z : ι → ℂ) (x : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a b => deriv (fun t => residual z (shiftRoot x b t) a) 0

theorem rootBlock_eq (hx : Function.Injective x) (hd : ∀ i a, z i - x a ≠ 0)
    (hx0 : ∀ a, x a ≠ 0) (hf : centre (nodal univ x) S = nodal univ z) :
    rootBlock x S = residualMatrix z x := by
  ext a b
  exact (residual_hasDerivAt hx hd hx0 hf a b).deriv.symm

theorem coefficient_residual (hx : Function.Injective x) (hd : ∀ i a, z i - x a ≠ 0)
    (hz0 : ∀ i, z i ≠ 0) (hs : S.natDegree ≤ k)
    (hf : centre (nodal univ x) S = nodal univ z) :
    ‖(coefficientJacobian (nodal univ x) S k).det‖ =
      ‖XXZ.Step65.Det.Isotropic.res (nodal univ x) S‖ * ‖(nodal univ x).eval 0‖^2 *
        ‖(residualMatrix z x).det‖ := by
  have hx0 : ∀ a, x a ≠ 0 := by
    intro a ha
    apply constant_ne_zero hz0 hf
    simpa only [ha] using eval_nodal_at_node (v := x) (mem_univ a)
  have h := coefficient_resultant hx hs
    (show ∀ i, (centre (nodal univ x) S).eval (x i) ≠ 0 from fun a => by
      rw [hf]
      exact eval_nodal_not_at_node fun i _ => (sub_ne_zero.mp (hd i a)).symm)
  rw [rootBlock_eq hx hd hx0 hf] at h
  exact h

end XXZ.Paper93B.Centre
end
