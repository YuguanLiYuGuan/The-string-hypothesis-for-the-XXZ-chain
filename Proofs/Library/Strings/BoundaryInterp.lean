import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! §5, boundary perturbation. Differentiate an interpolation polynomial
of fixed degree, with nodes independent of the matrix dimension.
Uses mathlib's Lagrange.eq_interpolate and Polynomial.hasDerivAt. -/
noncomputable section
namespace XXZ.StringsIX.Boundary
open Filter Polynomial Finset
open scoped Topology
variable {J : Type} [Fintype J] [DecidableEq J]
  {x : J → ℂ} {D f : ℂ[X]} {a : ℂ} {E : ℂ → ℂ}

def coefficient (x : J → ℂ) (D : ℂ[X]) (a : ℂ) (i : J) : ℂ :=
  (Lagrange.basis univ x i).derivative.eval a * D.eval (x i) / D.eval a

theorem derivative_at_zero (hx : Function.Injective x)
    (hf : f.natDegree < Fintype.card J) (hn : D.eval a ≠ 0)
    (h : ∀ᶠ z in 𝓝 a, f.eval z = D.eval z * E z) (he : E a = 0)
    (hs : ∀ i, f.eval (x i) = D.eval (x i) * E (x i)) :
    HasDerivAt E (∑ i, coefficient x D a i * E (x i)) a := by
  have hi := Lagrange.eq_interpolate (f:=f) (hx.injOn (s:= (univ : Finset J)))
    (by rw [card_univ]; exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hf))
  have hd : HasDerivAt (fun z => f.eval z)
      (∑ i, f.eval (x i) * (Lagrange.basis univ x i).derivative.eval a) a := by
    apply (HasDerivAt.fun_sum (u:=univ) fun i _ =>
      ((Lagrange.basis univ x i).hasDerivAt a).const_mul (f.eval (x i))).congr_of_eventuallyEq
    exact Eventually.of_forall fun z => by
      conv_lhs => rw [hi]
      simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]
  have hd' := hd.div (D.hasDerivAt a) hn
  apply (hd'.congr_of_eventuallyEq (f₁:=E) ?_).congr_deriv
  · simp only [h.self_of_nhds,he,mul_zero,zero_mul,sub_zero,sq]
    rw [mul_div_mul_right _ _ hn,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs,coefficient]
    ring
  filter_upwards [h,(D.hasDerivAt a).continuousAt.eventually_ne hn] with z hz hnz
  rw [Pi.div_apply,hz,mul_div_cancel_left₀ _ hnz]

theorem matrix_derivative {ι : Type} {A : ℂ → Matrix ι ι ℂ}
    (hx : Function.Injective x) (hn : D.eval a ≠ 0) (he : A a = 0)
    (h : ∀ u v, ∃ f : ℂ[X], f.natDegree < Fintype.card J ∧
      (∀ᶠ z in 𝓝 a, f.eval z = D.eval z * A z u v) ∧
      ∀ i, f.eval (x i) = D.eval (x i) * A (x i) u v) :
    (fun u v => deriv (fun z => A z u v) a : Matrix ι ι ℂ) =
      ∑ i, coefficient x D a i • A (x i) := by
  ext u v
  obtain ⟨f,hf,hg,hv⟩ := h u v
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using
    (derivative_at_zero (E:=fun z => A z u v) hx hf hn hg (by simp [he]) hv).deriv

#print axioms derivative_at_zero
#print axioms matrix_derivative
end XXZ.StringsIX.Boundary
end
