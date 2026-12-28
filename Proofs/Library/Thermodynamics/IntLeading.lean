import XXZ.PhaseFourIntRay
import XXZ.PhaseFourRayProduct
/-! The first Laurent coefficient in q=exp(-η). We do not take any
limit of the spin eigenvectors at q=0. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Integral
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}

variable {f g : ℂ → ℂ} {a b : ℂ}

def first (f : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ A B : ℂ[X], A.trailingCoeff = a ∧ B.trailingCoeff = 1 ∧ ∀ t : ℝ, 0 < t →
    B.eval (exp (-(t:ℂ))) ≠ 0 ∧
    f t = A.eval (exp (-(t:ℂ))) / B.eval (exp (-(t:ℂ)))

theorem first.mul (ha : first f a) (hb : first g b) : first (f*g) (a*b) := by
  obtain ⟨A,B,hA,hB,he⟩ := ha
  obtain ⟨F,H,hF,hH,hh⟩ := hb
  refine ⟨A*F,B*H,by rw [trailingCoeff_mul,hA,hF],by rw [trailingCoeff_mul,hB,hH,one_mul],fun t ht => ?_⟩
  obtain ⟨hx,hy⟩ := he t ht
  obtain ⟨hu,hv⟩ := hh t ht
  simp only [eval_mul,Pi.mul_apply,hy,hv,div_mul_div_comm]
  exact ⟨mul_ne_zero hx hu,trivial⟩

theorem first.val (p : ℂ[X]) : first (Ray.val p) p.leadingCoeff := by
  refine ⟨Step61.Fixed.Comparison.lift p.natDegree p,X^p.natDegree,
    trailingCoeff_lift le_rfl,trailingCoeff_X_pow _,fun t _ => ?_⟩
  have he : exp (-(t:ℂ))+(exp (-(t:ℂ)))⁻¹=2*cosh t := by
    rw [exp_neg,inv_inv,two_cosh,exp_neg,add_comm]
  rw [lift_eval_complex le_rfl (exp_ne_zero _),eval_pow,eval_X,he]
  have h := pow_ne_zero p.natDegree (exp_ne_zero (-(t:ℂ)))
  exact ⟨h,by rw [mul_div_cancel_left₀ _ h];rfl⟩

theorem first.const (a : ℂ) : first (fun _ => a) a :=
  ⟨C a,X^0,by
    by_cases he : a=0
    · simp [he]
    rw [trailingCoeff_eq_coeff_zero (by simpa using he)];simp, trailingCoeff_X_pow _,fun t _ => by simp⟩

theorem first.frac_int (hf : frac f) : ∃ a : ℤ, first f (a:ℂ) := by
  obtain ⟨A,B,hB,he⟩ := hf
  let q := Int.castRingHom ℂ
  have hq : Function.Injective q := Int.cast_injective
  refine ⟨A.trailingCoeff,A.map q,B.map q,trailingCoeff_map q hq A,?_,fun t ht => ?_⟩
  · rw [trailingCoeff_map q hq,hB,map_one]
  rw [eval_map,eval_map]
  exact he t ht

end XXZ.Step65.Integral
end
