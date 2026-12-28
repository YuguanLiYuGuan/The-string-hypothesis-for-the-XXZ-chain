import XXZ.Paper93BCentreResidual

/-!
# The differential of G in the root directions of §7.3

We first compare the two derivatives on the columns V. All nodes are
held fixed while one root is displaced. The terms containing derivatives
of E and X vanish because the residual at the base point is zero.
-/

noncomputable section
open Finset Matrix Polynomial Lagrange Filter
open scoped Topology
namespace XXZ.Paper93B.Centre

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
  {z : ι → ℂ} {x : Fin k → ℂ} {S : ℂ[X]}

omit [DecidableEq ι] in
private theorem shift_closed (hx : Function.Injective x) (hd : ∀ i a, z i - x a ≠ 0)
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

def V (z : ι → ℂ) (x : Fin k → ℂ) : Matrix ι (Fin k) ℂ :=
  Matrix.of fun i a => z i / (z i - x a)^2

private theorem G_residual (hz : Function.Injective z) (hx : Function.Injective x)
    (hd : ∀ i a, z i - x a ≠ 0) (hx0 : ∀ a, x a ≠ 0) (i : ι) :
    G z (u z x) i =
      ∑ a, E z x i a * (-x a) * residual z x a := by
  have he : u z x = E z x *ᵥ (fun _ => 1) := by
    funext j; simp [u, E, mulVec_apply_eq_sum]
  have h (a : Fin k) :
      ((1 + diagonal x * KT z x) *ᵥ (fun _ => 1)) a = -x a * residual z x a := by
    have hs : ∑ j, C z x j a = -(∑ j, (x a - z j)⁻¹) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by simp only [C, Matrix.of_apply, neg_inv, neg_sub]
    rw [mulVec_apply_eq_sum]
    simp only [Matrix.add_apply, Matrix.one_apply, diagonal_mul, KT, diagonal_apply,
      Matrix.of_apply, mul_one, sum_add_distrib, ← Finset.mul_sum, hs, residual,
      Finset.sum_ite_eq, mem_univ, ite_true]
    have ha := hx0 a
    field_simp
    ring
  rw [G_eq_A_mulVec]
  refine (congrArg (fun v => (A z (u z x) *ᵥ v) i) he).trans ?_
  rw [mulVec_mulVec, A_mul_E hz hx hd, ← mulVec_mulVec, mulVec_apply_eq_sum]
  exact sum_congr rfl fun a _ => by rw [h a, mul_assoc]

private theorem deriv_E (hd : ∀ i a, z i - x a ≠ 0)
    (b : Fin k) (i : ι) (a : Fin k) :
    HasDerivAt (fun t => E z (shiftRoot x b t) i a) (if a = b then V z x i a else 0) 0 := by
  have he := ((shiftRoot_deriv x a b).const_sub (z i)).inv
    (show z i - shiftRoot x b 0 a ≠ 0 by simpa using hd i a)
  by_cases h : a = b
  · simpa [h, E, V, C, diagonal_mul, div_eq_mul_inv] using! he.const_mul (z i)
  · simpa [h, E, V, C, diagonal_mul] using! he.const_mul (z i)

private theorem deriv_u (hd : ∀ i a, z i - x a ≠ 0) (b : Fin k) :
    HasDerivAt (fun t => u z (shiftRoot x b t)) (fun i => V z x i b) 0 := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have h := HasDerivAt.fun_sum (u := univ) (fun a _ => deriv_E hd b i a)
  simpa [u, E, diagonal_mul] using h

theorem M_mul_V (hz : Function.Injective z) (hx : Function.Injective x)
    (hd : ∀ i a, z i - x a ≠ 0) (hx0 : ∀ a, x a ≠ 0)
    (hf : centre (nodal univ x) S = nodal univ z) :
    M z (u z x) (u z x) * V z x = E z x * (-(diagonal x * rootBlock x S)) := by
  ext i b
  have hs := (hasFDerivAt_G z (u z x)).comp_hasDerivAt_of_eq 0 (deriv_u hd b) (by simp)
  have ht : HasDerivAt (fun t => G z (u z (shiftRoot x b t)) i)
      ((M z (u z x) (u z x) * V z x) i b) 0 := by
    simpa only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap, mulVecLin_apply,
      mulVec_apply_eq_sum, Matrix.mul_apply] using! (hasDerivAt_pi.mp hs i)
  have hu (a : Fin k) :
      HasDerivAt (fun t => E z (shiftRoot x b t) i a * (-shiftRoot x b t a) *
        residual z (shiftRoot x b t) a)  (E z x i a * (-x a) * rootBlock x S a b) 0 := by
    have h := ((deriv_E hd b i a).mul (shiftRoot_deriv x a b).neg).mul
      (residual_hasDerivAt hx hd hx0 hf a b)
    simpa only [Pi.mul_apply, Pi.neg_apply, shiftRoot_zero, residual_zero hx hd hx0 hf,
        mul_zero, zero_add] using! h
  apply ht.unique
  rw [Matrix.mul_apply]
  simp only [Matrix.neg_apply, diagonal_mul, mul_neg]
  have h := HasDerivAt.fun_sum (u := univ) (fun a _ => hu a)
  simp only [mul_neg, neg_mul, mul_assoc] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [shift_closed hx hd hx0 b] with t hreg
  simpa only [mul_neg, neg_mul, mul_assoc] using G_residual hz hreg.1 hreg.2.1 hreg.2.2 i

private def reduceE (x : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  diagonal (fun a => 1 + ∑ b, x a * (x a - x b)⁻¹) +
    Matrix.of fun b a => -(x b * (x a - x b)⁻¹)

private theorem diagonal_E (hx : Function.Injective x) (hd : ∀ i a, z i - x a ≠ 0) :
    diagonal (u z x) * E z x = E z x * reduceE x + V z x * diagonal x := by
  ext i a
  have h (b) (hb : b ∈ univ.erase a) :
      E z x i a * E z x i b =
      E z x i a * (x a * (x a - x b)⁻¹) - E z x i b * (x b * (x a - x b)⁻¹) := by
    have h₁ := hd i a
    have h₂ := hd i b
    have h₃ := sub_ne_zero.mpr (hx.ne (mem_erase.mp hb).1.symm)
    simp only [E, C, Matrix.of_apply, diagonal_mul]
    field_simp
    ring
  have ha : E z x i a * E z x i a = E z x i a + V z x i a * x a := by
    have h₁ := hd i a
    simp only [E, C, V, Matrix.of_apply, diagonal_mul]
    field_simp
    ring
  have hu : u z x i = ∑ b, E z x i b := by simp [u, E]
  rw [diagonal_mul, hu, mul_comm, Finset.mul_sum,
    ← Finset.add_sum_erase _ _ (mem_univ a), ha, sum_congr rfl h, sum_sub_distrib,
    reduceE, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply, mul_diagonal, mul_diagonal,
    Matrix.mul_apply, mul_add, Finset.mul_sum]
  simp only [Matrix.of_apply, mul_neg, sum_neg_distrib, sum_erase_eq_sub (mem_univ a),
    sub_self, _root_.inv_zero, mul_zero, sub_zero]
  ring

/-- On E, the only term outside the span of E is V X. -/
theorem M_mul_E (hz : Function.Injective z) (hx : Function.Injective x)
    (hd : ∀ i a, z i - x a ≠ 0) :
    ∃ W : Matrix (Fin k) (Fin k) ℂ,
      M z (u z x) (u z x) * E z x = E z x * W + V z x * diagonal x := by
  refine ⟨1 + diagonal x * KT z x + reduceE x, ?_⟩
  have he : M z (u z x) (u z x) = A z (u z x) + diagonal (u z x) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [M, A]
      ring
    · simp [M, A, h]
  rw [he, Matrix.add_mul, A_mul_E hz hx hd, diagonal_E hx hd]
  simp only [Matrix.mul_add, add_assoc]

private def pencil (x : Fin k → ℂ) (d : Blocks k → ℂ) (a : Fin k) : ℂ[X] :=
  (Polynomial.C (d (.inl a)) * (X - Polynomial.C (x a)) + Polynomial.C (d (.inr a))) *
    (nodal (univ.erase a) x)^2

private theorem pencil_degree (x : Fin k → ℂ) (d : Blocks k → ℂ) (a : Fin k) :
    (pencil x d a).natDegree < 2*k := by
  have h : (nodal (univ.erase a) x).natDegree = k - 1 := by simp [natDegree_nodal]
  have ha := a.isLt
  refine natDegree_mul_le.trans_lt ?_
  rw [natDegree_pow, h]
  refine (Nat.add_le_add_right ((natDegree_add_le ..).trans (max_le_max
    (natDegree_C_mul_le _ _) le_rfl)) _).trans_lt ?_
  rw [natDegree_C, natDegree_X_sub_C]; omega


private theorem pencil_zero (e : Blocks k ≃ ι) (hz : Function.Injective z)
    (hz0 : ∀ i, z i ≠ 0) (hd : ∀ i a, z i - x a ≠ 0) {d : Blocks k → ℂ}
    (hker : (fromCols (E z x) (V z x)).submatrix e id *ᵥ d = 0) :
    ∑ a, pencil x d a = 0 := by
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero univ hz.injOn ?_ ?_
  · rw [card_univ, ← Fintype.card_congr e,
        show Fintype.card (Blocks k) = 2*k by simp [Blocks, two_mul], ← mem_degreeLT]
    exact Submodule.sum_mem _ fun a _ =>
      mem_degreeLT.mpr (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr
        (pencil_degree x d a)))
  intro i _
  obtain ⟨j, rfl⟩ := e.surjective i
  apply mul_left_cancel₀ (hz0 (e j))
  have h := congrArg (fun v : Blocks k → ℂ => (nodal univ x).eval (z (e j)) ^ 2 * v j) hker
  rw [Pi.zero_apply, mul_zero] at h
  rw [mul_zero]
  refine Eq.trans ?_ h
  rw [eval_finsetSum, Matrix.mulVec_apply_eq_sum, Fintype.sum_sum_type,
    ← sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [submatrix_apply, id_eq, fromCols_apply_inl, fromCols_apply_inr,
    V, E, C, diagonal_mul, Matrix.of_apply, pencil,
    nodal_eq_mul_nodal_erase (v := x) (mem_univ a), eval_mul, eval_add,
    eval_sub, eval_C, eval_X, eval_pow]
  have ha := hd (e j) a
  field_simp

/-- Clearing the poles gives a polynomial of degree below 2k. Its value
    and first derivative at each x_a recover the two coefficients at a. -/
theorem columns_ne_zero (e : Blocks k ≃ ι) (hz : Function.Injective z)
    (hz0 : ∀ i, z i ≠ 0) (hx : Function.Injective x) (hd : ∀ i a, z i - x a ≠ 0) :
    ((fromCols (E z x) (V z x)).submatrix e id).det ≠ 0 := by
  intro he
  obtain ⟨d, hdne, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have h := pencil_zero e hz hz0 hd hker
  have hu (a) : (nodal (univ.erase a) x).eval (x a) ≠ 0 :=
    eval_nodal_not_at_node fun j hj => hx.ne (mem_erase.mp hj).1.symm
  have hv (a : Fin k) : d (.inr a) = 0 := by
    have hh := congrArg (Polynomial.eval (x a)) h
    rw [eval_finsetSum, sum_eq_single a, eval_zero] at hh
    · simpa [pencil, hu a] using hh
    · intro b _ hba
      simp [pencil, eval_nodal_at_node (v := x) (mem_erase.mpr ⟨hba.symm, mem_univ a⟩)]
    · simp
  apply hdne
  funext j
  rcases j with a | a
  · have hh := congrArg (fun p : ℂ[X] => (derivative p).eval (x a)) h
    simp only [map_zero, map_sum, eval_finsetSum, eval_zero] at hh
    rw [sum_eq_single a] at hh
    · simpa [pencil, pow_two, derivative_mul, hv, hu a] using hh
    · intro b _ hba
      simp [pencil, pow_two, derivative_mul,
        eval_nodal_at_node (v := x) (mem_erase.mpr ⟨hba.symm, mem_univ a⟩)]
    · simp
  · exact hv a

private theorem determinant_off (A B H : Matrix (Fin k) (Fin k) ℂ) :
    (fromBlocks A B (-H) 0).det = B.det * H.det := by
  let U : Matrix (Blocks k) (Blocks k) ℂ := fromBlocks 1 (-1) 0 1
  let V : Matrix (Blocks k) (Blocks k) ℂ := fromBlocks 1 0 1 1
  have hu : U.det = 1 := by simp [U]
  have hv : V.det = 1 := by simp [V]
  have he : fromBlocks A B (-H) 0 * (U * V * U) = fromBlocks B (-A) 0 H := by
    simp [U, V, fromBlocks_multiply]
  have h := congrArg Matrix.det he
  simpa only [det_mul, hu, hv, mul_one, det_fromBlocks_zero₂₁] using h

private theorem off_eval (x : Fin k → ℂ) (W R : Matrix (Fin k) (Fin k) ℂ) :
    (fromBlocks W (-(diagonal x * R)) (diagonal x) 0).det =
      (nodal univ x).eval 0 ^ 2 * R.det := by
  have hx : (-diagonal x).det = (nodal univ x).eval 0 := by
    rw [diagonal_neg, det_diagonal]
    simp [eval_nodal]
  have h := determinant_off W (-(diagonal x * R)) (-diagonal x)
  rw [neg_neg, ← Matrix.neg_mul, det_mul, hx] at h
  rw [← Matrix.neg_mul, h]
  ring

/-- The determinant of the quadratic differential at a regular centre preimage. -/
theorem quadratic_residual (hn : Fintype.card ι = 2*k) (hz : Function.Injective z)
    (hz0 : ∀ i, z i ≠ 0) (hx : Function.Injective x) (hd : ∀ i a, z i - x a ≠ 0)
    (hf : centre (nodal univ x) S = nodal univ z) :
    (M z (u z x) (u z x)).det =
      (nodal univ x).eval 0 ^ 2 * (residualMatrix z x).det := by
  have hx0 : ∀ a, x a ≠ 0 := by
    intro a ha
    apply constant_ne_zero hz0 hf
    simpa only [ha] using eval_nodal_at_node (v := x) (mem_univ a)
  let e : Blocks k ≃ ι := Fintype.equivOfCardEq (by simp [Blocks, two_mul, hn])
  obtain ⟨W,hW⟩ := M_mul_E hz hx hd
  let J := fromCols (E z x) (V z x)
  let R := fromBlocks W (-(diagonal x * rootBlock x S)) (diagonal x) 0
  have he : M z (u z x) (u z x) * J = J * R := by
    unfold J R
    rw [mul_fromCols, fromCols_mul_fromBlocks, hW, M_mul_V hz hx hd hx0 hf,
      Matrix.mul_zero, add_zero]
  have h := congrArg (fun U : Matrix ι (Blocks k) ℂ => (U.submatrix e id).det) he
  rw [← Matrix.submatrix_mul_equiv _ J e e id,
    Matrix.submatrix_mul J R e id id Function.bijective_id, submatrix_id_id,
    det_mul, det_mul, det_submatrix_equiv_self] at h
  rw [← rootBlock_eq hx hd hx0 hf, ← off_eval x W]
  apply mul_right_cancel₀ (columns_ne_zero e hz hz0 hx hd)
  exact h.trans (mul_comm _ _)

/-- §7.3 on the open set of simple roots disjoint from the nodes.
    The Jacobians here are the actual coefficient and node derivatives. -/
theorem coefficient_quadratic_nodal (hn : Fintype.card ι = 2*k) (hz : Function.Injective z)
    (hz0 : ∀ i, z i ≠ 0) (hx : Function.Injective x) (hd : ∀ i a, z i - x a ≠ 0)
    (hs : S.natDegree ≤ k)
    (hf : centre (nodal univ x) S = nodal univ z) :
    ‖(coefficientJacobian (nodal univ x) S k).det‖ =
      ‖XXZ.Step65.Det.Isotropic.res (nodal univ x) S‖ *
        ‖(LinearMap.toMatrix' (fderiv ℂ (G z)
          (nodeValues z (nodal univ x) S)).toLinearMap).det‖ := by
  rw [nodeValues_eq_u hz hd hf, matrix_fderiv_G, quadratic_residual hn hz hz0 hx hd hf,
    norm_mul, norm_pow, ← mul_assoc]
  exact coefficient_residual hx hd hz0 hs hf

end XXZ.Paper93B.Centre
end
