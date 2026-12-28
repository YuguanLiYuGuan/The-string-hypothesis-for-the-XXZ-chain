import XXZ.PhaseFourIntLimit

/-! The trace polynomial is even on the whole complex plane. Only the
comparison at nonreal points is needed: the real axis has no roots. -/
noncomputable section
open Polynomial Finset Filter Real
open scoped Topology
namespace XXZ.Step70.Reflect
open Step65 Arithmetic
variable {n : ℕ} {a x : ℝ}

theorem order (n : ℕ) (x : ℂ) :
    (polyC (xxzPoly n)).rootMultiplicity (-x) = (polyC (xxzPoly n)).rootMultiplicity x := by
  by_cases hx : x.im = 0
  · obtain ⟨y,rfl⟩ : ∃ y : ℝ, (y:ℂ) = x := ⟨x.re,Complex.ext rfl hx.symm⟩
    rw [←Complex.ofReal_neg,rootMultiplicity_eq_zero (show ¬(polyC (xxzPoly n)).IsRoot ((-y:ℝ):ℂ) from Near.center_ne n _),
      rootMultiplicity_eq_zero (show ¬(polyC (xxzPoly n)).IsRoot (y:ℂ) from Near.center_ne n _)]
  rw [←Det.nonreal_matches n (show (-x).im ≠ 0 by simp [hx]),
    ←Det.nonreal_matches n hx,Det.Reflection.multiplicity_neg]

theorem even (n : ℕ) :
    (polyC (xxzPoly n)).comp (C (-1)*X+C 0) = polyC (xxzPoly n) := by
  let P := polyC (xxzPoly n)
  let Q := P.comp (C (-1)*X+C 0)
  have hp : P.eval 0 ≠ 0 := by simpa [P] using Near.center_ne n 0
  have hq : Q.eval 0 = P.eval 0 := by simp [Q,eval_comp]
  have er : Q.roots = P.roots := by
    apply Multiset.ext.mpr
    intro z
    rw [count_roots,count_roots,show Q=P.comp (C (-1)*X+C 0) from rfl,
      rootMultiplicity_comp_C_mul_X_add_C P (-1) 0 z (by simp),neg_one_mul,add_zero]
    exact order n z
  have eh : P ≠ 0 := fun h => hp (by rw [h,eval_zero])
  let c := Q.leadingCoeff/P.leadingCoeff
  have he : Q = C c * P := by
    conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots,er]
    conv_rhs => rhs; rw [(IsAlgClosed.splits P).eq_prod_roots]
    rw [←mul_assoc,←map_mul,show c=Q.leadingCoeff/P.leadingCoeff from rfl,
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr eh)]
  rw [he,eval_mul,eval_C] at hq
  have hc := mul_right_cancel₀ hp (hq.trans (one_mul _).symm)
  rw [hc,map_one,one_mul] at he
  exact he

theorem value (n : ℕ) (x : ℝ) : Near.value n (-x) = Near.value n x := by
  apply Complex.ofReal_injective
  rw [Near.value_coe,Near.value_coe,Complex.ofReal_neg]
  simpa [eval_comp] using congrArg (eval (x:ℂ)) (even n)

theorem point_neg (a : ℝ) : point (1-a) = -point a := by
  rw [point,point,mul_sub,mul_one,cos_pi_sub]

theorem trace (n : ℕ) (a : ℝ) : Gfinite n (1-a) = Gfinite n a := by
  rw [Gfinite,Gfinite,traceValue,traceValue,point_neg,mul_neg,value]

end XXZ.Step70.Reflect
end
