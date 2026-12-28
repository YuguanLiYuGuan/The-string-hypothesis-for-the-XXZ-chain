import XXZ.FcPairingJacobian

/-! Nonvanishing of the expression for the mixed scalar product in
finite.tex. Its equality to the pairing of Bethe vectors is a separate
input from the algebraic Bethe ansatz. -/

noncomputable section
open Polynomial Complex
namespace XXZ.Step37.FcPairing
open FcWronskian
variable {n : ℕ}

/-- The product over ordered pairs j ≠ k in the denominator. -/
def differences (v : Fin n → ℂ) : ℂ :=
  ∏ j, ∏ k ∈ Finset.univ.erase j, (s (v j) - s (v k))

/-- Right hand side of the mixed scalar product before removing the
scalar factors of the vectors, with γ² = 1. -/
def mixed (P : ℂ[X]) (η : ℂ) (θ : Fin (2*n) → ℂ) (v : Fin n → ℂ) : ℂ :=
  ((sinh η)^n * ∏ j, (bulk θ η (v j) * bulk θ η (-v j) * Y P (-η) v j)) /
    differences v *
    (∏ j, (sinh (2*v j - η) * sinh (2*v j + η) / sinh (2*v j)^2)) *
    (gaudin P η v).det

namespace Regular

variable {η : ℂ} {θ : Fin (2*n) → ℂ} {x : Index n → ℂ} {v : Fin n → ℂ}
variable (h : Regular η θ x v)
include h

theorem differences_ne : differences v ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun k hk => ?_
  exact sub_ne_zero.mpr (h.simple.ne (Finset.mem_erase.mp hk).1.symm)

theorem mixed_ne
    (hj : (jointJacobian (site n (cosh η) x) η v (values x v)).det ≠ 0) :
    mixed (site n (cosh η) x) η θ v ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ h.eta) ?_)
    h.differences_ne) ?_) (h.gaudin_det_ne hj)
  · exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      mul_ne_zero (mul_ne_zero (h.bulk_ne j _ (Or.inl rfl)) (h.bulk_ne j _ (Or.inr rfl)))
        (h.Y_ne (Or.inr rfl) j)
  · refine Finset.prod_ne_zero_iff.mpr fun j _ => div_ne_zero (mul_ne_zero ?_
      (h.shifted η (Or.inl rfl) j).1) (pow_ne_zero _ (h.middle j))
    rw [sub_eq_add_neg]
    exact (h.shifted (-η) (Or.inr rfl) j).1

/-- Nonzero pairing with a linear functional suffices for nonvanishing
of the right vector, without a positivity or reality assumption. -/
theorem vector_ne {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hj : (jointJacobian (site n (cosh η) x) η v (values x v)).det ≠ 0)
    (l : V →ₗ[ℂ] ℂ) (ψ : V)
    (he : l ψ = mixed (site n (cosh η) x) η θ v) : ψ ≠ 0 := by
  intro hz
  exact h.mixed_ne hj (he.symm.trans (by rw [hz, map_zero]))

end Regular
end XXZ.Step37.FcPairing
