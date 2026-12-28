import XXZ.PhaseThreeNearbyCompact
import XXZ.PhaseThreeChartRegular

/-! The moving top coefficient in (14). The input array and its missing
coefficient are exactly those of the centre equation (10). -/
noncomputable section
open Polynomial Complex
open scoped Real
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {m d n k r : ℕ} {u : ℂ}

def deform (m d : ℕ) (u : ℂ) (x : Values k r) :=
  second ordinary x + C (if r=0 then 0 else
    -(factor m d r u)⁻¹ - leadS ordinary (k-r) (k+r)) * X^(k+r)

def moveV (D m d : ℕ) (u : ℂ) (R : ℂ[X]) (x : Values k r) :=
  restore D d R (orbitLambda m d) (first x) (deform m d u x)

theorem factor_origin (hm : 0 < m) (d r : ℕ) : factor m d r (angle d m) = 2*r := by
  unfold Orbit.factor Orbit.U
  simp [angle_eq hm d,Chebyshev.U_eval_one]

theorem deform_origin (hm : 0 < m) (hr : r ≤ k) (x : Values k r) :
    deform m d (angle d m) x = second ordinary x := by
  by_cases h : r=0
  · simp [deform,h]
  rw [deform,ite_eq_right h,factor_origin hm,leadS,ordinary,Nat.cast_sub hr,Nat.cast_add,
    show ((k:ℂ)-r-(k+r)) = -(2*r:ℂ) by ring,inv_neg,sub_self,map_zero,zero_mul,add_zero]

theorem deform_bound (x : Values k r) : (deform m d u x).natDegree ≤ k+r :=
  (natDegree_add_le _ _).trans (max_le (natDegree_le_iff_coeff_eq_zero.mpr
    (second_high ordinary x)) ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])))

theorem deform_top (hr : 0 < r) (x : Values k r) :
    (deform m d u x).coeff (k+r) = -(factor m d r u)⁻¹ := by
  have hp : k+r ≠ k-r := by omega
  rw [deform,coeff_add,coeff_C_mul,coeff_X_pow_self]
  simp [second_coeff,S,hr.ne',hp]

theorem moveV_bound (D m d : ℕ) (u : ℂ) (R : ℂ[X]) (x : Values k r) :
    (moveV D m d u R x).natDegree ≤ k+r :=
  restore_bound (by omega) (Nearby.first_monic x).2 (deform_bound _) _ _ _ _

theorem moveV_top (D : ℕ) (hr : 0 < r) (R : ℂ[X]) (x : Values k r) :
    (moveV D m d u R x).coeff (k+r) = (-1:ℂ)^d * (factor m d r u)⁻¹ := by
  have h : (first x).coeff (k+r) = 0 := coeff_eq_zero_of_natDegree_lt
    ((Nearby.first_monic x).2.trans_lt (by omega))
  rw [moveV,restore,fixCoeff,coeff_sub,coeff_C_mul,coeff_C_mul,h,mul_zero,sub_zero,
    deform_top hr,neg_mul_neg]

namespace Family
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}
  {x : E → Values k r} {η : E → ℂ} {R : E → ℂ[X]}

theorem get {I : Type} [Fintype I] {a : E → I → ℂ} (hx : AnalyticAt ℂ a z) (i : I) :
    AnalyticAt ℂ (fun w => a w i) z :=
  ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : I => ℂ) i).analyticAt _).comp hx

theorem first_at (hx : AnalyticAt ℂ x z) : Family (fun w => first (x w)) z := by
  refine ⟨⟨k-r,fun w => (Nearby.first_monic (x w)).2.le⟩,fun i => ?_⟩
  by_cases hi : i < k-r
  · simp only [first_coeff,P,hi,↓reduceDIte,MvPolynomial.eval_X];exact get hx _
  · simp only [first_coeff,P,hi,↓reduceDIte]
    split <;> simp only [map_one,map_zero] <;> exact analyticAt_const

theorem second_at (hx : AnalyticAt ℂ x z) : Family (fun w => second ordinary (x w)) z := by
  refine ⟨⟨k+r,fun w => natDegree_le_iff_coeff_eq_zero.mpr (second_high _ _)⟩,fun i => ?_⟩
  by_cases he : i = k-r
  · simp only [second_coeff,S,he,↓reduceIte,map_zero];exact analyticAt_const
  by_cases hi : i < k+r
  · simp only [second_coeff,S,he,hi,↓reduceIte,↓reduceDIte,MvPolynomial.eval_X];exact get hx _
  simp only [second_coeff,S,he,hi,↓reduceIte,↓reduceDIte]
  split <;> simp only [MvPolynomial.eval_C,map_zero] <;> exact analyticAt_const

theorem scalar_at (hx : AnalyticAt ℂ x z) :
    AnalyticAt ℂ (fun w => Auxiliary.scalar (x w)) z := by
  by_cases h : k-r<k+r
  · simp only [Auxiliary.scalar,A,h,↓reduceDIte,MvPolynomial.eval_X];exact get hx _
  · simp only [Auxiliary.scalar,A,h,↓reduceDIte,map_one];exact analyticAt_const

theorem deform_at (hx : AnalyticAt ℂ x z) (hm : 0 < m)
    (h : AnalyticAt ℂ η z) (he : η z = angle d m) :
    Family (fun w => deform m d (η w) (x w)) z := by
  unfold deform
  refine (second_at hx).add (constMul ?_ (const _))
  by_cases hr : r=0
  · simp only [hr,↓reduceIte];exact analyticAt_const
  simp only [hr,↓reduceIte]
  have hg : AnalyticAt ℂ (fun w => factor m d r (η w)) z :=
    (const (U r)).value (a:=fun w => cosh (m*η w-d*π*I)) (by fun_prop)
  have hn : factor m d r (η z) ≠ 0 := by
    rw [he,factor_origin hm]
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hr)
  exact (hg.inv hn).neg.sub analyticAt_const

theorem moving (hx : AnalyticAt ℂ x z) (hm : 0 < m)
    (h : AnalyticAt ℂ η z) (he : η z = angle d m) (hR : Family R z) (D : ℕ) :
    Family (fun w => moveV D m d (η w) (R w) (x w)) z := by
  have hv := constMul (analyticAt_const (v:=-(-1:ℂ)^d)) (deform_at hx hm h he)
  exact hv.sub (constMul ((hR.mul (hv.comp (const (orbitLambda m d)))).coeff D) (first_at hx))

end Family
end XXZ.Step61.Chart

