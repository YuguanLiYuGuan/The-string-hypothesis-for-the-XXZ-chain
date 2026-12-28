import AnnalsGibbs.PVIIIPhysical
import AnnalsGibbs.PVIIICycle

/-! Proposition 3.2 for the twisted periodic chain with hyperbolic weights.
The basis is chosen before the compact set. At a root of unity use
the exact cycle to take the same rate for the two errors. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion.Spin.MetricForm.Line
open WithLp
open Product.PassNorm Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

variable {α φ δ γ : ℝ} {m : ℕ → ℕ} {M : ℕ} {b : Bool} {U : Set ℂ}

theorem terminal {q : ℕ} (hq : (M+2:ℝ)*α = q*Real.pi)
    {B : Ends.Bases m} {τ : Ends.Values m} (hB : Realization α φ B τ)
    (ho : IsOpen U) (hv : ∀ v ∈ U, v.re ≠ 0)
    {C coupling : ℝ} (hC : ∀ v ∈ U, ∀ L θ, ‖pMatrix L (M+1) (anisotropy α) v θ‖ ≤ C)
    (hX : Control (prob α φ coupling B) (fun L i => X α φ L M (τ L i)) U γ) :
    Control (prob α φ coupling B) (fun L i v => P α φ L (M+2) (τ L i) v - 1) U γ := by
  refine last_level (C:=C) (T:=1) ho (fun L => boltzmann_nonneg _) ?_ hX ?_
  · exact Eventually.of_forall fun L i => P_holomorphic α φ hv (hB.1 L i).2.1 L (M+2)
  refine Eventually.of_forall fun L v hU i => ?_
  obtain ⟨c,hc⟩ := (hB.1 L i).2.2
  have hp : ((M+2:ℕ):ℝ)*α = q*Real.pi := by simpa using hq
  have hw : ‖(-1:ℂ)^(q*m L)‖ = 1 := by simp
  have hr : ‖Q.twist φ ^ (M+2) / ((-1:ℂ)^q)^L‖ ≤ 1 := by simp [norm_twist]
  exact ⟨eigen_bound (lift_unit (B L) i) (hB.2.2 L i v (hv v hU) (M+1))
    ((norm_op _).trans_le (hC v hU L φ)),_,_,hw,hr,
    cycle hp ho hv (hB.1 L i).2.1 hc ⟨v,hU⟩⟩

theorem on_compact {J : ℝ} (hJ : J ≠ 0) (φ h β : ℝ)
    (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (phase b) * Real.sin (k*α) * Real.sin (((M+2-k:ℕ):ℝ)*α))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*α-j*Real.pi|) :
    ∃ B : Ends.Bases m, ∃ τ : Ends.Values m, Realization α φ B τ ∧
      (∀ᶠ L in atTop, ∀ i,
        hamiltonian J h 0 0 (Real.cos α) φ true L *ᵥ (liftVector (B L i)).ofLp =
          (physicalEnergy α φ J h B L i : ℂ) • (liftVector (B L i)).ofLp) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ domain b δ →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ domain b δ ∧
        (∃ C : ℝ, ∀ ζ ∈ V, ∀ L θ, ‖pMatrix L (M+1) (anisotropy α) (start M α ζ) θ‖ ≤ C) ∧
        ∃ γ : ℝ, Control (probabilityH α φ J h β B)
          (fun L i ζ => P α φ L (M+2) (τ L i) (start M α ζ) - 1) V γ ∧
        ∀ q : ℕ, (M+2:ℝ)*α = q*Real.pi →
          Control (probabilityH α φ J h β B)
            (fun L i ζ => X α φ L M (τ L i) (start M α ζ)) V γ := by
  obtain ⟨B,τ,hB,hall⟩ := on_strip φ (-J*β/2) hm hint hp hd
  refine ⟨B,τ,hB,physical_action hB hJ h,?_⟩
  intro K hk hs
  have hg := start_continuous M α
  obtain ⟨U,ho,hku,hu,⟨C,hC⟩,⟨γ,hγ⟩,hx⟩ := hall _ (hk.image hg)
    (Set.image_subset_iff.mpr fun ζ hz => (in_strip M α).mpr (hs hz))
  refine ⟨start M α ⁻¹' U,ho.preimage hg,Set.image_subset_iff.mp hku,
    fun ζ hz => (in_strip M α).mp (hu hz),⟨C,fun _ hz => hC _ hz⟩,?_⟩
  rw [probabilityH_eq]
  by_cases hroot : ∃ q : ℕ, (M+2:ℝ)*α = q*Real.pi
  · obtain ⟨q,hq⟩ := hroot
    obtain ⟨κ,hκ⟩ := hx q hq
    have hterm := terminal (M:=M) (coupling:=-J*β/2) hq hB ho (fun _ hv => (hu hv).1) hC hκ
    have hprod := pullback (f:=fun L i v => P α φ L (M+2) (τ L i) v - 1) hg hterm
    have hshort := pullback (f:=fun L i => X α φ L M (τ L i)) hg hκ
    exact ⟨κ,hprod,fun _ _ => hshort⟩
  have hprod := pullback (f:=fun L i v => P α φ L (M+2) (τ L i) v - 1) hg hγ
  exact ⟨γ,hprod,fun q hq => (hroot ⟨q,hq⟩).elim⟩

/-- The original finite sums, for the very same line that receives
the Gibbs weight. The equality is asserted on simultaneous nonzeros. -/
theorem sums {B : Ends.Bases m} {τ : Ends.Values m} (hB : Realization α φ B τ)
    (ho : IsOpen U) (hv : ∀ v ∈ U, v.re ≠ 0) (L : ℕ) (i : Sector L (m L)) (M : ℕ) :
    let E := Q.periodic L (m L) sinh cosh (τ L i) (grid α).η (Q.twist φ)
    ∃ c, E.RealSolution c ∧ Dense {v : U |
      let f := (grid α).sample (E.eval c) v
      let h := edge α φ L v
      (∀ j ≤ M+3, f j ≠ 0) ∧
      P α φ L (M+2) (τ L i) v = Inversion.normalized f h (M+2) ∧
      X α φ L M (τ L i) v = F f h 1 (M+2) / h 0 ∧
      op (pMatrix L (M+1) (anisotropy α) v φ) (liftVector (B L i)) =
        Inversion.normalized f h (M+2) • liftVector (B L i)} := by
  obtain ⟨c,hc⟩ := (hB.1 L i).2.2
  refine ⟨c,hc,(dense_samples ho (M+2) hc).mono ?_⟩
  intro v hn
  have hr := hv v v.property
  have he := spec_eq hr hc.2.1 hn
  refine ⟨hn,?_,?_,?_⟩
  · rw [P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
    rfl
  · rw [X,he 1 (M+1) (by omega),Nat.one_add]
  rw [hB.2.2 L i v hr,P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
  rfl

#print axioms sums
#print axioms terminal
#print axioms on_compact
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
end
