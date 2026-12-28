import AnnalsGibbs.FactorSites
import AnnalsGibbs.FactorProduct
import AnnalsGibbs.ActionAnalytic
import AnnalsGibbs.ActionResult

/-! Lemma 2.1 for the periodic chain. From the Bethe vector to a
nonzero Q in the centered basis, including all spectral parameters.
No eigenvector or functional equation is assumed for the Bethe vector. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
set_option maxHeartbeats 950000
variable {L M : ℕ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {P : Chain X L}

theorem action_periodic (M : ℕ) (h : P.Conditions x) (hs : P.reflected = false)
    (hk : P.k = fun _ => 1) (z : X → ℂ) :
    Handoff.Action P (fun _ => 1) (fun q => z q.1)
      (fun t => equation M (P.η t) (P.θ t) (z t))
      (fun t => transfer M P.sites (P.η t) (P.θ t) (z t)) x := by
  intro s
  filter_upwards [separated h s] with p hp hn hb _ hw
  have hh := periodic_sides hs z s p hb
  let w := vector s (P.B s p)
  let r := P.argument s p
  let η := P.η p.1
  let θ := P.θ p.1
  let F := fun u => transfer M P.sites η θ (z p.1) u *ᵥ w
  let R := fun u => (∏ j, sinh (u + η - θ j)) * (∏ i, sinh (u - r i - η)) +
       z p.1 * (∏ j, sinh (u - θ j)) * (∏ i, sinh (u - r i + η))
  have he (u) (hu : ∀ i, sinh (u - r i) ≠ 0) : (∏ i, sinh (u-r i)) • F u = R u • w := by
    unfold F w
    rw [creation_periodic hs hk]
    exact periodic h.nodup h.all hn θ (z p.1) s r hp hh u hu
  obtain ⟨τ,hτ,hR⟩ := through_zeros hw r F R (transfer_cont _ _ _ _ w)
    (by unfold R;fun_prop) he
  obtain ⟨q,hq,heq⟩ := factor_product (I:=s.val) (M:=M)
    (by rw [Fintype.card_coe]; exact s.property) (fun i => P.v s i p)
  refine ⟨τ,q,hτ,hq,?_⟩
  intro u
  have h₁ (i) : (2*u+η)/2-P.v s i p = u-r i := by unfold r Chain.argument Chain.v η;ring
  have h₂ (i) : (2*u-η)/2-P.v s i p = u-r i-η := by unfold r Chain.argument Chain.v η;ring
  have h₃ (i) : (2*u+3*η)/2-P.v s i p = u-r i+η := by unfold r Chain.argument Chain.v η;ring
  let D := equation M η θ (z p.1)
  have hqval (y) : D.eval q y = ∏ i, sinh (y/2-P.v s i p) := heq y
  change τ u * D.eval q (2*u+η) = D.a u * D.eval q (2*u-η) + D.d u * D.eval q (2*u+3*η)
  simp only [hqval,h₁,h₂,h₃]
  exact hR u

#print axioms action_periodic
end XXZ.AnnalsGibbs.Q.Generic.ABA
end
