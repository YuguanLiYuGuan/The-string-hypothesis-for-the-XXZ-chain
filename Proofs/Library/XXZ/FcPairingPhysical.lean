import XXZ.FcPairing
import XXZ.FcRealization

/-! The two physical identities, namely the mixed scalar product and
the transfer action, are hypotheses. The determinant argument proves
that the vector in the action is a nonzero common eigenvector. -/

noncomputable section
open Polynomial Complex Matrix
namespace XXZ.Step37.FcPairing
open FcWronskian Step33

theorem Regular.physical {n : ℕ} {η : ℝ} {θ : Fin (2*n) → ℂ}
    {x : Index n → ℂ} {v : Fin n → ℂ} (h : Regular η θ x v)
    (hj : (jointJacobian (site n (cosh η) x) η v (values x v)).det ≠ 0)
    (τ : FcParameter → ℂ) (l : (Word n → ℂ) →ₗ[ℂ] ℂ) (ψ : Word n → ℂ)
    (pairing : l ψ = mixed (site n (cosh η) x) η θ v)
    (action : ∀ u : FcParameter,
      Bethe.inhomogeneousSectorTransfer (2*n) n η θ u.val *ᵥ ψ = τ u • ψ) :
    ∃ w : Word n → ℂ, w ≠ 0 ∧ ∀ u : FcParameter,
      Bethe.inhomogeneousSectorTransfer (2*n) n η θ u.val *ᵥ w = τ u • w :=
  ⟨ψ, h.vector_ne hj l ψ pairing, action⟩

end XXZ.Step37.FcPairing
