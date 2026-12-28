import AnnalsGibbs.OpEqEigen
import AnnalsGibbs.OpBasisRegular

/-! The open-chain equation belongs to the same finite coefficient
system as in the continuation argument. No quotient by Q is used. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L M : ℕ}

theorem product_TQ {I : Type} [Fintype I] (hM : Fintype.card I = M)
    (v : I → ℂ) (η : ℂ) (θ : Fin L → ℂ) (p q : ℂ) {τ : ℂ → ℂ}
    (hn : ∀ u, t η u * τ u * poly η v Finset.univ u = numerator η θ p q v u) :
    let D := equation M η θ p q
    ∃ c : Fin (M+1) → ℂ, c (Fin.last M) = 1 ∧
      (∀ u, D.eval c (2*u+η) = poly η v Finset.univ u) ∧
      (D.withEigenvalue (fun u => t η u * τ u)).TQ (D.eval c) := by
  intro D
  obtain ⟨c,hc,h⟩ := equation_product hM v η θ p q
  refine ⟨c,hc,h,fun u => ?_⟩
  change t η u * τ u * D.eval c (2*u+η) =
    D.a u * D.eval c (2*u-η) + D.d u * D.eval c (2*u+3*η)
  dsimp only [D]
  rw [show 2*u-η = 2*(u-η)+η by ring,show 2*u+3*η = 2*(u+η)+η by ring,
    h,h,h]
  exact hn u

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {x : Z} {P : Chain Z L}

theorem action_open (M : ℕ) (h : P.Conditions x) (hs : P.reflected = true)
    (p q : Z → ℂ) (hk : P.k = fun z => b (q z.1) z.2) :
    Handoff.Action P (fun z => ends (p z.1) (q z.1) z.2)
      (fun z => ends (p z.1) (q z.1) (-z.2))
      (fun z => equation M (P.η z) (P.θ z) (p z) (q z))
      (fun z => cleared M P.sites (P.η z) (P.θ z) (p z) (q z)) x := by
  intro s
  filter_upwards [regular_near h hs s] with z hz hn hb _ hw
  rw [creation_open hs q hk] at hw ⊢
  obtain ⟨τ,_,hτ,he⟩ := eigenvalue (P.θ z.1) (p z.1) (q z.1) s (P.argument s z)
    h.nodup h.all hn hz.1 ((reflected_sides hs p q s z).mp hb) hz.2.1 hz.2.2 hw
  obtain ⟨c,hc,_,ht⟩ := product_TQ (M:=M) (I:=s.val)
    (by rw [Fintype.card_coe]; exact s.property) (P.argument s z)
    (P.η z.1) (P.θ z.1) (p z.1) (q z.1) he
  refine ⟨fun u => t (P.η z.1) u * τ u,c,fun u => ?_,?_,ht⟩
  · rw [cleared,smul_mulVec,hτ,smul_smul]
  intro heq
  exact one_ne_zero (hc.symm.trans (congrFun heq (Fin.last M)))

#print axioms product_TQ
#print axioms action_open
end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
