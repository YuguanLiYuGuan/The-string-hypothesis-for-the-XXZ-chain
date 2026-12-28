import XXZ.Paper93BCTGroups
import XXZ.PhaseThreeFreeResolved

/-! The centre fibre on the special (homogeneous) line. Distinct
    pairs exhaust the whole fibre by freeness, even without an
    assumption about the discriminant of the target. -/
noncomputable section
open Polynomial
open XXZ.Step61 XXZ.Step61.Auxiliary
open XXZ.Step37.WeightedMap
namespace XXZ.Paper93B.CT

variable {k n : ℕ} {f : ℂ[X]}

theorem all_points (w : Fin k.centralBinom → Values k 0)
    (hi : Function.Injective w) (he : ∀ i, centerPolynomial (w i) = f) :
    ∃ e : Fin k.centralBinom ≃ Centre.auxiliaryFibre k f, ∀ i, (e i).val = w i := by
  let a : Fin k.centralBinom → Centre.auxiliaryFibre k f :=
    fun i => ⟨w i, Nat.zero_le _, Chart.member (Nat.zero_le k) (w i) (he i)⟩
  haveI : Module.Finite (ring (atCenter k 0)) (MvPolynomial (Var k 0) ℂ) :=
    (center_free (show k-0 ≤ k+0 by omega)).1
  haveI : Module.Free (ring (atCenter k 0)) (MvPolynomial (Var k 0) ℂ) :=
    (center_free (show k-0 ≤ k+0 by omega)).2
  have hg : General (atCenter k 0) k.centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact center_count (Nat.zero_le k)
  have hs : Function.Bijective a := by
    refine ⟨fun i j h => hi (congrArg Subtype.val h), ?_⟩
    intro z
    obtain ⟨i,h⟩ := free_exhausts _ hg _ w hi (fun i => (a i).property.2) z.val z.property.2
    exact ⟨i, Subtype.ext h⟩
  exact ⟨Equiv.ofBijective a hs, fun _ => rfl⟩

variable {Γ Ω : Type} [Fintype Ω] {f P : Ω → ℂ[X]}

/-- Partition the *sampled lines* by the residual polynomial. -/
theorem enumerate (π : Ω → Γ) (K : Γ → ℕ) (hk : ∀ g, K g ≤ n)
    (hu : ∀ g, Nat.card {i // π i = g} = (K g).centralBinom)
    (F : Γ → ℂ[X]) (hh : ∀ g, (F g).IsMonicOfDegree (2*K g))
    (x : ∀ g, {i // π i = g} → Values (K g) 0)
    (hi : ∀ g, Function.Injective (x g))
    (he : ∀ g i, centerPolynomial (x g i) = F g)
    (hp : ∀ g i, P i.val = first (x g i))
    (hf : ∀ i, f i = F (π i)) :
    ∃ a : AuxiliaryGroups n Γ Ω f P, a.k = K ∧ a.output = F ∧
      ∀ g w, π (a.index ⟨g,w⟩) = g := by
  classical
  let b (g : Γ) : Fin (K g).centralBinom ≃ {i // π i = g} :=
    (Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card (α := {i // π i = g})).symm.trans
      (hu g))).symm
  choose e ee using fun g => all_points (x g ∘ b g) ((hi g).comp (b g).injective)
      (fun j => he g (b g j))
  let a : AuxiliaryGroups n Γ Ω f P := {
    k := K
    bound := hk
    output := F
    monic := hh
    fibre := e
    index := (Equiv.sigmaCongrRight b).trans (Equiv.sigmaFiberEquiv π)
    target := fun g w => (hf (b g w).val).trans (congrArg F (b g w).property)
    solution := by
      intro g w
      rw [ee g w]
      exact hp g (b g w) }
  exact ⟨a,rfl,rfl,fun g w => (b g w).property⟩

end XXZ.Paper93B.CT

