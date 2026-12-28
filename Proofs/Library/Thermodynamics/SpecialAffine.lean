import XXZ.PhaseFourSpecialRegular

/-! At fixed residual R the auxiliary equations are jointly affine
in (f,H). In particular an isolated regular solution cannot have
another partner with the same residual. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}

open Finset
variable {x y : Limit.Point n}

private theorem along (u v : Limit.Point n) (z : ℂ) (i : ℕ) :
    MvPolynomial.eval (u+z • (v-u)) (Limit.variableAt n i) =
      MvPolynomial.eval u (Limit.variableAt n i) +
      z*(MvPolynomial.eval v (Limit.variableAt n i) -
        MvPolynomial.eval u (Limit.variableAt n i)) := by
  unfold Limit.variableAt
  split <;> simp

private theorem mono_along (u v : Limit.Point n) (z : ℂ) (b a i : ℕ) :
    MvPolynomial.eval (u+z • (v-u)) (Limit.monicVar n b a i) =
      MvPolynomial.eval u (Limit.monicVar n b a i) +
      z*(MvPolynomial.eval v (Limit.monicVar n b a i) -
        MvPolynomial.eval u (Limit.monicVar n b a i)) := by
  unfold Limit.monicVar
  split
  · exact along _ _ _ _
  · simp

private theorem remainder_along (u v : Limit.Point n) (z : ℂ) (m k i : ℕ) :
    MvPolynomial.eval (u+z • (v-u)) (Limit.hVar n m k i) =
      MvPolynomial.eval u (Limit.hVar n m k i) +
      z*(MvPolynomial.eval v (Limit.hVar n m k i) -
        MvPolynomial.eval u (Limit.hVar n m k i)) := by
  unfold Limit.hVar
  split
  · exact along _ _ _ _
  · simp

theorem affine (d : ℕ) (he : Glue.core m k x = Glue.core m k y) (z : ℂ) :
    siteMap n m k d (x + z • (y-x)) =
      siteMap n m k d x + z • (siteMap n m k d y - siteMap n m k d x) := by
  have he' (i : ℕ) : MvPolynomial.eval y (Limit.monicVar n (2*k) (n-k*m) i) =
      MvPolynomial.eval x (Limit.monicVar n (2*k) (n-k*m) i) := by
    rw [←Limit.monic_coeff,←Limit.monic_coeff]
    exact congrArg (fun p : ℂ[X] => p.coeff i) he.symm
  funext i
  simp only [siteMap,Limit.coeffs,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    map_add,map_sum,map_mul,MvPolynomial.eval_C,mono_along,remainder_along,he',sub_self,
    mul_zero,add_zero]
  rw [add_sub_add_comm,mul_add,add_add_add_comm]
  congr 1
  · simp only [←sum_sub_distrib,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => sum_congr rfl fun r _ => ?_
    ring
  · simp only [←sum_sub_distrib,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    ring

theorem unique_aux {d : ℕ} (hr : Function.Injective (fderiv ℂ (siteMap n m k d) x))
    (h : Glue.core m k x = Glue.core m k y)
    (h' : siteMap n m k d x = siteMap n m k d y) : x = y := by
  have hb : AnalyticAt ℂ (siteMap n m k d) x := Family.mv_map analyticAt_id _
  have hd := hb.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ)
    (line_has_deriv x (y-x)) (by simp)
  have he : siteMap n m k d ∘ (fun t : ℂ => x + t • (y-x)) =
      fun _ => siteMap n m k d x := by
    funext t
    rw [Function.comp_apply,affine d h,←h',sub_self,smul_zero,add_zero]
  rw [he] at hd
  exact (sub_eq_zero.mp (hr ((hd.unique (hasDerivAt_const _ _)).trans (map_zero _).symm))).symm

end XXZ.Step61.Specialize

