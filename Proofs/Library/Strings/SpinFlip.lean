import StringsIX.SpinComplement

/-! Spin reversal as a bijection between the two sector bases,
including both diagonal boundaries of the open transfer matrix. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Reversal
open Matrix Complex
variable {L M N : ℕ}
set_option maxHeartbeats 950000

def flip (h : N + M = L) : Sector L M ≃ Sector L N where
  toFun x := ⟨x.1ᶜ, by rw [Finset.card_compl,Fintype.card_fin,x.2]; omega⟩
  invFun x := ⟨x.1ᶜ, by rw [Finset.card_compl,Fintype.card_fin,x.2]; omega⟩
  left_inv _ := Subtype.ext (compl_compl _)
  right_inv _ := Subtype.ext (compl_compl _)

theorem periodic (h : N+M=L) (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) {z : ℂ} (hz : z ≠ 0)
    (u : ℂ) (x y : Sector L M) :
    transfer N l η θ z⁻¹ u (flip h x) (flip h y) =
      z⁻¹ * transfer M l η θ z u x y := by
  have hd : (U l η θ u).D x.1ᶜ y.1ᶜ = (U l η θ u).A x.1 y.1 :=
    mirror l η θ u false false x.1 y.1
  have ha : (U l η θ u).A x.1ᶜ y.1ᶜ = (U l η θ u).D x.1 y.1 :=
    mirror l η θ u true true x.1 y.1
  simp only [transfer,submatrix_apply,flip,Equiv.coe_fn_mk,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,ha,hd]
  field_simp
  <;> ring

open Open

theorem swap (q u : ℂ) : b (-q) u = b q (-u) := by simp [b]

theorem boundary (η q u : ℂ) : Paired (K L η q u) (K L η (-q) u) := by
  intro a b s t
  cases a <;> cases b <;> by_cases he : s = t <;>
    simp [K,Block.ends,Block.full,swap,he,Matrix.one_apply]

theorem double (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (q u : ℂ) :
    Paired (monodromy l η θ q u) (monodromy l η θ (-q) u) := by
  rw [factor,factor]
  exact ((mirror l η θ u).mul (boundary η q u)).mul (mirror _ _ _ _)

theorem ends (h : N+M=L) (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ)
    (p q u : ℂ) (x y : Sector L M) :
    Open.transfer N l η θ (-p) (-q) u (flip h x) (flip h y) =
      Open.transfer M l η θ p q u x y := by
  have hd : D (monodromy l η θ (-q) u) x.1ᶜ y.1ᶜ = A (monodromy l η θ q u) x.1 y.1 :=
    double l η θ q u false false x.1 y.1
  have ha : A (monodromy l η θ (-q) u) x.1ᶜ y.1ᶜ = D (monodromy l η θ q u) x.1 y.1 :=
    double l η θ q u true true x.1 y.1
  simp only [Open.transfer,tau,submatrix_apply,flip,Equiv.coe_fn_mk,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,ha,hd,swap,show -u-η = -(u+η) by ring,neg_neg]
  ring

#print axioms periodic
#print axioms ends
end XXZ.AnnalsGibbs.Q.Generic.ABA.Reversal
end
