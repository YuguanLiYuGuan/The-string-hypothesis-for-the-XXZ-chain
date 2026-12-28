import XXZ.PhaseThreeLinkSelect

/-! Step 60 values, §1 and step 61 fixed, §5. Assume an order basis with
integral exterior coordinates, without assuming that the basis matrices
themselves have integral entries. Specialize its minors and its trace
determinant. A bound on the leading coefficient of the latter suffices
for the normalization loss. -/

noncomputable section
open Matrix Polynomial
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37 Arithmetic

variable {n : ℕ}

abbrev OrderBasis (n : ℕ) := Module.Basis (Word n) ℚ[X] (order n)

def orderGram (a : OrderBasis n) : ℚ[X] :=
  traceGram fun j => (a j).val

def IntegralCoordinates (a : OrderBasis n) : Prop :=
  ∀ f g : Word n → Word n, ∃ p : ℤ[X],
    (Matrix.of fun i j => (a j).val (f i) (g i)).det = p.map (Int.castRingHom ℚ)

private def atOneHom : ℚ[X] →+* ℝ :=
  (Polynomial.evalRingHom (1 : ℝ)).comp realMap

private theorem atOneHom_int (p : ℤ[X]) :
    atOneHom (p.map (Int.castRingHom ℚ)) = ((p.eval 1 : ℤ) : ℝ) := by
  change ((p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ)).eval 1 = _
  rw [Polynomial.map_map, show (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) =
    Int.castRingHom ℝ from Subsingleton.elim _ _]
  have he : (p.map (Int.castRingHom ℝ)).eval ((1 : ℤ) : ℝ) = ((p.eval 1 : ℤ) : ℝ) := by
    rw [eval_map, eval₂_at_intCast]
    rfl
  simpa only [Int.cast_one] using he

theorem IntegralCoordinates.specialize {a : OrderBasis n} (h : IntegralCoordinates a) :
    IntegralMinors (fun j => orderAtOne (a j)) := by
  intro f g
  obtain ⟨p, hp⟩ := h f g
  refine ⟨p.eval 1, ?_⟩
  rw [← atOneHom_int p, ← hp, RingHom.map_det]
  rfl

/-- Two bases of the saturated order differ by a unimodular polynomial
change of basis. Its determinant contributes a nonzero constant. -/
theorem orderGram_multiple (a : OrderBasis n) :
    ∃ r : ℚ, r ≠ 0 ∧ orderGram a =
      C r * (xxzPoly n).map (Int.castRingHom ℚ) := by
  obtain ⟨u, hu, h⟩ := grm_traceGram_basis (jointAlgebra n) (orderBasis n).2 a
  obtain ⟨v, hv, _, _, he, _⟩ := paperPoly_spec n (coeffCommute_all n)
  change orderGram a = C (u^2) * tracePoly n at h
  refine ⟨u^2 / v, div_ne_zero (pow_ne_zero _ hu) hv, ?_⟩
  rw [xxzPoly, he, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hv, h]

theorem orderGram_specialize {a : OrderBasis n} {r : ℚ}
    (h : orderGram a = C r * (xxzPoly n).map (Int.castRingHom ℚ)) :
    traceGram (fun j => orderAtOne (a j)) =
      |(r:ℝ)| * ‖(polyC (xxzPoly n)).eval 1‖ := by
  have hg : traceGram (fun j => orderAtOne (a j)) = atOneHom (orderGram a) :=
    traceGram_map atOneHom (fun j => (a j).val)
  have hz : 0 ≤ traceGram (fun j => orderAtOne (a j)) := by
    obtain ⟨U, β, hU, _, _, hd⟩ := jnt_exists_joint_orthogonal_full
      (fun j => orderAtOne (a j)) (fun _ => orderAtOne_symm _)
      (fun _ _ => orderAtOne_commute _ _)
    rw [deg_traceGram_frame _ U β hU hd]
    exact sq_nonneg _
  have hr : atOneHom (C r) = (r:ℝ) := by
    change (realMap (C r)).eval 1 = _
    rw [rb_realMap_C, eval_C]
  have hi : (polyC (xxzPoly n)).eval ((1:ℤ):ℂ) = (((xxzPoly n).eval 1 : ℤ):ℂ) := by
    rw [polyC, eval_map, eval₂_at_intCast]
    rfl
  rw [Int.cast_one] at hi
  rw [← abs_of_nonneg hz, hg, h, map_mul, hr, atOneHom_int, abs_mul, hi, Complex.norm_intCast]

/-- The logarithmic cost of the scalar is at most the logarithm of the
absolute leading coefficient of the integral trace determinant. -/
theorem IntegralCoordinates.normalization {a : OrderBasis n} (h : IntegralCoordinates a) :
    ∃ c : ℝ, IntegralAtOne n ‖(polyC (xxzPoly n)).eval 1‖ c ∧
      Real.log c ≤ Real.log |((orderGram a).leadingCoeff : ℝ)| := by
  obtain ⟨r, hr, he⟩ := orderGram_multiple a
  have hr' : 0 < |(r:ℝ)| := abs_pos.mpr (by exact_mod_cast hr)
  refine ⟨|(r:ℝ)|, ⟨hr', a, h.specialize, orderGram_specialize he⟩, ?_⟩
  obtain ⟨_, _, _, hlead, _, _⟩ := paperPoly_spec n (coeffCommute_all n)
  have h1 : 1 ≤ ((xxzPoly n).leadingCoeff : ℝ) := by
    exact_mod_cast (show (1:ℤ) ≤ (paperPoly n (coeffCommute_all n)).leadingCoeff by omega)
  apply Real.log_le_log hr'
  rw [he, Polynomial.leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℚ)
      from Int.cast_injective), Int.coe_castRingHom, Rat.cast_mul, Rat.cast_intCast, abs_mul]
  exact le_mul_of_one_le_right hr'.le (h1.trans (le_abs_self _))

end XXZ.Step61.Fixed
