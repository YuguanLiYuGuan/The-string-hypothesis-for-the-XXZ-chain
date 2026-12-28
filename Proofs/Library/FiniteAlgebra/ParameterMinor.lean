import XXZ.PhaseThreeHeight
import XXZ.PhaseThreeUniformInput

/-! Step 61, fixed angle, §6. A single integral exterior coordinate,
with integer input rows and word output rows. Adapted from the real
specialization and determinant arguments of PhaseThreeLinkGram,
PhaseThreeWedgeRows and PhaseThreeWedgeRank. -/
noncomputable section
open Matrix Polynomial Finset Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Uniform
open Step22 Step33 Step34 Step36 Step37 Arithmetic
variable {n : ℕ}

def evalX (x : ℝ) : ℚ[X] →+* ℝ :=
  (Polynomial.evalRingHom x).comp realMap

theorem cast_eval (F : ℤ[X]) (x : ℝ) :
    (evalX x (F.map (Int.castRingHom ℚ)) : ℂ) = (polyC F).eval (x:ℂ) := by
  change Complex.ofRealHom (((F.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ)).eval x) = _
  rw [Polynomial.map_map,← eval₂_at_apply, ← eval_map, Polynomial.map_map,
    show Complex.ofRealHom.comp ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) =
      Int.castRingHom ℂ from Subsingleton.elim _ _]
  rfl

abbrev Minor (a : OrderBasis n) (f : Word n → Word n) (z : Word n → Word n → ℤ) (x : ℝ) :=
  (Matrix.of fun i j => ∑ s, orderAt x (a j) (f i) s * realVector (z i) s).det

theorem from_coords {a : OrderBasis n} (ha : IntegralCoordinates a)
    (f : Word n → Word n) (z : Word n → Word n → ℤ) :
    ∃ F : ℤ[X], ∀ x : ℝ, (Minor a f z x : ℂ) = (polyC F).eval (x:ℂ) := by
  choose w hw using ha f
  refine ⟨∑ g : Word n → Word n, C (∏ i, z i (g i)) * w g,?_⟩
  intro x
  rw [← cast_eval,Complex.ofReal_inj]
  have he := det_rows_sum (fun i => realVector (z i)) (fun i s j => orderAt x (a j) (f i) s)
  simp only [mul_comm (realVector _ _)] at he
  unfold Minor
  rw [he,Polynomial.map_sum, map_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [Polynomial.map_mul,Polynomial.map_C, map_mul,←hw, RingHom.map_det]
  congr 1
  change (∏ i, ((z i (g i):ℤ):ℝ)) = (realMap (C ((∏ i, z i (g i) : ℤ):ℚ))).eval x
  rw [rb_realMap_C,eval_C,Rat.cast_intCast,Int.cast_prod]

theorem coordinate {a : OrderBasis n} (x : ℝ) (U : Mat n) (β : Word n → Word n → ℝ)
    (hA : ∀ j, orderAt x (a j) = U * Matrix.diagonal (β j) * Uᵀ)
    (f : Word n → Word n) (z : Word n → Word n → ℤ) :
    Minor a f z x = (observation U f z).det * (Matrix.of β).det :=
  deg_obs_frame _ U β hA (fun i => realVector (z i)) f

theorem gram {a : OrderBasis n} {r : ℚ}
    (h : orderGram a = C r * (xxzPoly n).map (Int.castRingHom ℚ)) (x : ℝ) :
    |traceGram (fun j => orderAt x (a j))| =
      |(r:ℝ)| * ‖(polyC (xxzPoly n)).eval (x:ℂ)‖ := by
  have e : traceGram (fun j => orderAt x (a j)) = evalX x (orderGram a) :=
    traceGram_map (evalX x) (fun j => (a j).val)
  have hr : evalX x (C r) = (r:ℝ) := by
    change (realMap (C r)).eval x = _
    rw [rb_realMap_C,eval_C]
  rw [e,h,map_mul,hr,abs_mul,←cast_eval,Complex.norm_real,Real.norm_eq_abs]

theorem gram_ne {a : OrderBasis n} {r : ℚ} (hr : r ≠ 0)
    (h : orderGram a = C r * (xxzPoly n).map (Int.castRingHom ℚ)) (x : ℝ) :
    traceGram (fun j => orderAt x (a j)) ≠ 0 := by
  apply abs_ne_zero.mp
  rw [gram h]
  exact mul_ne_zero (abs_ne_zero.mpr (by exact_mod_cast hr)) (norm_ne_zero_iff.mpr (Near.center_ne n x))

theorem gram_log {a : OrderBasis n} {r : ℚ} (hr : r ≠ 0)
    (he : orderGram a = C r * (xxzPoly n).map (Int.castRingHom ℚ)) :
    Real.log |(r:ℝ)| ≤ Real.log |((orderGram a).leadingCoeff : ℝ)| := by
  have hr' : 0 < |(r:ℝ)| := abs_pos.mpr (by exact_mod_cast hr)
  obtain ⟨_, _, _, hlead, _, _⟩ := paperPoly_spec n (coeffCommute_all n)
  have h1 : 1 ≤ ((xxzPoly n).leadingCoeff : ℝ) := by
    exact_mod_cast (show (1:ℤ) ≤ (paperPoly n (coeffCommute_all n)).leadingCoeff by omega)
  apply Real.log_le_log hr'
  rw [he, Polynomial.leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℚ)
      from Int.cast_injective), Int.coe_castRingHom, Rat.cast_mul, Rat.cast_intCast, abs_mul]
  exact le_mul_of_one_le_right hr'.le (h1.trans (le_abs_self _))

end XXZ.Step61.Fixed.Uniform

