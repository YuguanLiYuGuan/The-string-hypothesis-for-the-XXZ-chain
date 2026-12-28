import XXZ.Paper93BCentreCoordinates
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.EuclideanDomain

/-! Distinguishing the eigenvalue functions of §5.3.
We use Mathlib's IsCoprime.wronskian_eq_zero_iff (Baek and Lee,
RingTheory/Polynomial/Wronskian) after cancelling the gcd by
isCoprime_div_gcd_div_gcd (Carneiro and Hughes, RingTheory/EuclideanDomain).
Both imports are from the pinned Mathlib v4.36.0, Apache-2.0. -/

noncomputable section
open Polynomial
namespace XXZ.Paper93B.Centre

variable {p q f : ℂ[X]} {k : ℕ}

/-- No simplicity hypothesis on either polynomial. -/
theorem proportional (hq : q ≠ 0) (h : wronskian p q = 0) :
    ∃ c : ℂ, p = Polynomial.C c * q := by
  let d := GCDMonoid.gcd p q
  let a := p/d
  let b := q/d
  have hd : d ≠ 0 := gcd_ne_zero_of_right hq
  have hp' : d * a = p := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left p q)
  have hq' : d * b = q := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right p q)
  have hc : IsCoprime a b := isCoprime_div_gcd_div_gcd hq
  have hw : wronskian a b = 0 := by
    apply (mul_eq_zero.mp (show d^2 * wronskian a b = 0 from ?_)).resolve_left (pow_ne_zero _ hd)
    calc
      d^2 * wronskian a b = wronskian (d*a) (d*b) := by
        simp only [wronskian, derivative_mul]
        ring
      _ = 0 := by rw [hp',hq',h]
  obtain ⟨ha,hb⟩ := hc.wronskian_eq_zero_iff.mp hw
  have ea := eq_C_of_derivative_eq_zero ha
  have eb := eq_C_of_derivative_eq_zero hb
  have hb0 : b.coeff 0 ≠ 0 := by
    intro hh
    rw [hh,map_zero] at eb
    exact hq (by rw [← hq',eb,mul_zero])
  refine ⟨a.coeff 0 / b.coeff 0, ?_⟩
  calc
    p = d * Polynomial.C (a.coeff 0) := hp'.symm.trans (congrArg (d * ·) ea)
    _ = Polynomial.C (a.coeff 0 / b.coeff 0) * (d * Polynomial.C (b.coeff 0)) := by
      rw [mul_left_comm, ← map_mul, div_mul_cancel₀ _ hb0]
    _ = _ := by rw [← eb,hq']

/-- The ODE implies that X times the Wronskian is proportional to f.
Evaluating at zero then allows us to remove that constant. -/
theorem equal_first {a b : polynomialFibre k f} (hf : f.eval 0 ≠ 0)
    (he : g a.val.1 a.val.2 = g b.val.1 b.val.2) : a.val.1 = b.val.1 := by
  have hA := centre_ode a.val.1 a.val.2
  have hB := centre_ode b.val.1 b.val.2
  rw [a.property.2.2,he] at hA
  rw [b.property.2.2] at hB
  have hw : wronskian (X * wronskian a.val.1 b.val.1) f = 0 := by
    simp only [wronskian,derivative_mul,derivative_sub,derivative_X]
    linear_combination b.val.1 * hA - a.val.1 * hB
  have hf' : f ≠ 0 := by intro h; exact hf (by rw [h,eval_zero])
  obtain ⟨c,hc⟩ := proportional hf' hw
  have ec := congrArg (eval 0) hc
  simp only [eval_mul,eval_X,zero_mul,eval_C] at ec
  have cz := (mul_eq_zero.mp ec.symm).resolve_right hf
  rw [cz,map_zero,zero_mul] at hc
  obtain ⟨t,ht⟩ := proportional b.property.1.monic.ne_zero
    ((mul_eq_zero.mp hc).resolve_left X_ne_zero)
  exact eq_of_monic_of_dvd_of_natDegree_le b.property.1.monic a.property.1.monic
    ⟨Polynomial.C t, ht.trans (mul_comm _ _)⟩
    (by rw [a.property.1.natDegree_eq,b.property.1.natDegree_eq])

theorem first_injective :
    Function.Injective (fun a : polynomialFibre k f => a.val.1) := by
  rintro ⟨⟨p,s⟩,hp,hs,hps⟩ ⟨⟨q,t⟩,_,ht,hqt⟩ h
  change p = q at h
  change centre p s = f at hps
  change centre q t = f at hqt
  subst q
  have hw : wronskian (s-t) p = 0 := by
    have hh : X * wronskian (s-t) p = 0 := by
      unfold centre at hps hqt
      rw [wronskian,derivative_sub]
      linear_combination hps - hqt
    exact (mul_eq_zero.mp hh).resolve_left X_ne_zero
  obtain ⟨c,hc⟩ := proportional hp.monic.ne_zero hw
  have hd : (s-t).degree < (k : WithBot ℕ) := degree_sub_le _ _ |>.trans_lt (max_lt hs ht)
  have hz : s-t = 0 := by
    by_contra hne
    have le := degree_le_of_dvd (show p ∣ s-t from ⟨Polynomial.C c, hc.trans (mul_comm _ _)⟩) hne
    rw [degree_eq_natDegree hp.monic.ne_zero,hp.natDegree_eq] at le
    exact not_le_of_gt hd le
  exact Subtype.ext (Prod.ext rfl (sub_eq_zero.mp hz))

/-- Equality of the polynomial numerators of the eigenvalue corrections
forces equality of both centre polynomials, even at a special fibre. -/
theorem g_injective (hf : f.eval 0 ≠ 0) :
    Function.Injective (fun a : polynomialFibre k f => g a.val.1 a.val.2) :=
  fun _ _ h => first_injective (equal_first hf h)

end XXZ.Paper93B.Centre

