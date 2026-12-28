import XXZ.Paper93BIntegral
import XXZ.PhaseThreeAngleIntegral
import XXZ.PhaseFourSiteXXXActual

noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Paper93B.Integrality
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
open Step65 Step65.Integral Step65.Det
variable {n : ℕ}

open Step60.Fusion Step61.Orbit Step61.Specialize Step70.Poles PhaseThreeCount Arithmetic
open Step65.Ray

theorem powers {f : ℂ → ℂ} (hf : Integral.frac f) (m : ℕ) :
    Integral.frac (fun z => f z ^ m) := by
  induction m with
  | zero => simpa using Integral.frac.one
  | succ m ih => simp_rw [pow_succ]; exact ih.mul hf

theorem poly_int (p : ℤ[X]) : Integral.frac (fun z => Ray.val (polyC p) z) := by
  have h : Integral.frac (fun z => 2*cosh z) := by
    simp_rw [two_cosh]
    exact Integral.frac.q_inv.add Integral.frac.q
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Ray.val,polyC,Polynomial.map_add,eval_add] at *
    exact hp.add hq
  | monomial k a =>
    simp only [Ray.val,polyC,Polynomial.map_monomial,eval_monomial]
    exact (Integral.frac.const a).mul (powers h k)

theorem holes_int (n : ℕ) : Integral.frac (fun z => Ray.val (holes n) z) := by
  simp only [Ray.val,holes,eval_prod,eval_pow]
  refine Integral.frac.prod _ (F:=fun j z => (Angle.psi j).eval (2*cosh z) ^ kPole n j) ?_
  intro j hj
  obtain ⟨p,_,hp⟩ := Angle.integral (mem_Icc.mp hj).1
  rw [← hp]
  exact powers (poly_int p) _

theorem ends_int (n : ℕ) : Integral.frac (fun z => (Ray.val (ends n) z)⁻¹) := by
  simp only [Ray.val,ends,eval_pow,eval_sub,eval_X,eval_ofNat,←inv_pow]
  apply powers
  have hB : (1-X^2 : ℤ[X]).trailingCoeff = 1 := by
    rw [trailingCoeff_eq_coeff_zero (by simp)]
    simp
  refine ⟨X^2,(1-X^2)^2,by rw [pow_two (1-X^2 : ℤ[X]),trailingCoeff_mul,hB,one_mul],fun t ht => ?_⟩
  have hq := exp_ne_zero (-(t:ℂ))
  have hq1 : exp (-(t:ℂ)) ^ 2 ≠ 1 := by
    intro h
    have he := congrArg norm h
    rw [norm_pow,norm_exp,neg_re,ofReal_re,norm_one] at he
    have h' := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    nlinarith [Real.exp_pos (-t)]
  simp only [map_pow,map_sub,map_one,numericC_X]
  have hb := sub_ne_zero.mpr (Ne.symm hq1)
  refine ⟨pow_ne_zero _ hb,?_⟩
  rw [two_cosh,show exp (t:ℂ) = (exp (-(t:ℂ)))⁻¹ by rw [Complex.exp_neg,inv_inv]]
  rw [inv_eq_iff_eq_inv,inv_div]
  field_simp
  ring

theorem on_ray {f g : ℂ → ℂ} (hf : Integral.frac f)
    (hg : Continuous g) (he : ∀ z : ℂ, f =ᶠ[𝓝[≠] z] g) : Integral.frac g := by
  obtain ⟨a,b,hb,h⟩ := hf
  refine ⟨a,b,hb,fun x hx => ⟨(h x hx).1,?_⟩⟩
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] x) (𝓝[≠] (x:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨continuous_ofReal.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun he => (ne_of_gt (show x < t from ht)) (Complex.ofReal_injective he)
  have hu (p : ℤ[X]) : Continuous (fun t : ℝ => numericC (exp (-(t:ℂ))) p) := by
    change Continuous (fun t : ℝ => eval₂ (Int.castRingHom ℂ) (exp (-(t:ℂ))) p)
    simp_rw [←eval_map]
    exact (p.map (Int.castRingHom ℂ)).continuous.comp (by fun_prop)
  have hd := ((hu a).continuousAt.div (hu b).continuousAt (h x hx).1).continuousWithinAt
    (s:=Set.Ioi x)
  apply tendsto_nhds_unique_of_eventuallyEq
    ((hg.comp continuous_ofReal).continuousAt.continuousWithinAt (s:=Set.Ioi x)).tendsto hd.tendsto
  filter_upwards [ht.eventually (he x),self_mem_nhdsWithin] with t h₁ h₂
  exact h₁.symm.trans (h t (lt_trans hx h₂)).2

theorem cleared {N : ℂ → FcMat n} {b c : ℂ} {k l : ℕ}
    (hf : Integral.frac (fun z => b * (N z).det))
    (hg : ∀ z, ∀ᶠ w in 𝓝[≠] z,
      lhs N w * exp (-w)^k = c * (Ray.rhs n w * exp (-w)^l)) :
    Integral.frac (fun z => b*c * Ray.val (polyC (xxzPoly n)) z) := by
  apply on_ray ((((hf.mul (holes_int n)).mul (powers Integral.frac.q k)).mul
    (powers Integral.frac.q_inv l)).mul (ends_int n))
  · exact continuous_const.mul (continuous_iff_continuousAt.mpr
      (fun z => (val_an _ z).continuousAt))
  intro z
  have hz : ∀ᶠ w in 𝓝[≠] z, Ray.rhs n w ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (rhs_an n z).meromorphicAt).mp (rhs_nontop n z)
  filter_upwards [hg z,hz] with w hw hw'
  have hn : Ray.val (ends n) w ≠ 0 := right_ne_zero_of_mul hw'
  simp only [lhs,Ray.rhs,Pi.mul_apply,Complex.exp_neg,inv_pow] at hw ⊢
  field_simp [exp_ne_zero,hn] at hw ⊢
  linear_combination b * hw

end XXZ.Paper93B.Integrality
end
