import AnnalsGibbs.PVIIIResult

/-! The joint sector basis can be fixed before J, h, β, D, the phase
and the choice of compact set. In particular the short observable at
a terminal level lives on the same sample space as all ordinary levels. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion.Spin.MetricForm.Line
open WithLp
open Product.PassNorm Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

variable {α φ δ : ℝ} {m : ℕ → ℕ} {M : ℕ} {b : Bool}

theorem on_strip_for_basis {B : Ends.Bases m} {τ : Ends.Values m} (hB : Realization α φ B τ)
    (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (phase b) * Real.sin (k*α) * Real.sin (((M+2-k:ℕ):ℝ)*α))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*α-j*Real.pi|) :
      ∀ K : Set ℂ, IsCompact K → K ⊆ strip M b α δ →
      ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ U ⊆ strip M b α δ ∧
        (∃ C : ℝ, ∀ v ∈ U, ∀ L θ, ‖pMatrix L (M+1) (anisotropy α) v θ‖ ≤ C) ∧
        (∃ γ : ℝ, Control (prob α φ coupling B)
          (fun L i v => P α φ L (M+2) (τ L i) v - 1) U γ) ∧
        ∀ q : ℕ, (M+2:ℝ)*α = q*Real.pi → ∃ γ : ℝ,
          Control (prob α φ coupling B) (fun L i => X α φ L M (τ L i)) U γ := by
  have hη := sinh_ne hp
  intro K hk hs
  obtain ⟨W,hw,hk',hs',hc⟩ := compact_cover hk hs
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let r := fun s : W => 2*s.val.re
  let y := fun s : W => height M b α s.val
  have hr : Continuous r := by unfold r; fun_prop
  have hy : Continuous y := by unfold y height; fun_prop
  have hne (s : W) : r s ≠ 0 := mul_ne_zero two_ne_zero (hs' s.property).1
  have had (s : W) : Admissible (M+1) b α (y s) :=
    admissible_width (Nat.succ_pos M) hp hd (hs' s.property).2
  obtain ⟨C,hC⟩ := operator_bound (continuous_const (y:=α)) hr hy had hne
  refine ⟨interior W,isOpen_interior,hk',interior_subset.trans hs',⟨C,?_⟩,
    probability coupling hm hint hη hr hy had hne isOpen_interior hc hB.1,?_⟩
  · intro v hv
    obtain ⟨s,rfl⟩ := hc v hv
    exact hC s
  intro q hq
  exact short_probability hq coupling hm hint hη hr hy had hne isOpen_interior hc hB.1

theorem on_compact_for_basis {B : Ends.Bases m} {τ : Ends.Values m} (hB : Realization α φ B τ)
    {J : ℝ} (hJ : J ≠ 0) (h β : ℝ)
    (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (phase b) * Real.sin (k*α) * Real.sin (((M+2-k:ℕ):ℝ)*α))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*α-j*Real.pi|) :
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
  have hall := on_strip_for_basis hB (-J*β/2) hm hint hp hd
  refine ⟨physical_action hB hJ h,?_⟩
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

theorem all_strips (α φ : ℝ) (m : ℕ → ℕ) (hc : sinh (grid α).η ≠ 0)
    (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m) :
    ∃ B : Ends.Bases m, ∃ τ : Ends.Values m, Realization α φ B τ ∧
      ∀ (J h β : ℝ), J ≠ 0 →
        (∀ᶠ L in atTop, ∀ i,
          hamiltonian J h 0 0 (Real.cos α) φ true L *ᵥ (liftVector (B L i)).ofLp =
            (physicalEnergy α φ J h B L i : ℂ) • (liftVector (B L i)).ofLp) ∧
      ∀ (M : ℕ) (b : Bool) (δ : ℝ),
        (∀ k : ℕ, 0 < k → k ≤ M+1 →
          0 < Real.cos (phase b) * Real.sin (k*α) * Real.sin (((M+2-k:ℕ):ℝ)*α)) →
        (∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*α-j*Real.pi|) →
      ∀ K : Set ℂ, IsCompact K → K ⊆ domain b δ →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ domain b δ ∧
        (∃ C : ℝ, ∀ ζ ∈ V, ∀ L θ, ‖pMatrix L (M+1) (anisotropy α) (start M α ζ) θ‖ ≤ C) ∧
        ∃ γ : ℝ, Control (probabilityH α φ J h β B)
          (fun L i ζ => P α φ L (M+2) (τ L i) (start M α ζ) - 1) V γ ∧
        ∀ q : ℕ, (M+2:ℝ)*α = q*Real.pi →
          Control (probabilityH α φ J h β B)
            (fun L i ζ => X α φ L M (τ L i) (start M α ζ)) V γ := by
  obtain ⟨B,τ,hB⟩ := realization α φ m hc
  refine ⟨B,τ,hB,fun J h β hJ => ⟨physical_action hB hJ h,?_⟩⟩
  intro M b δ hp hd
  exact (on_compact_for_basis hB hJ h β hm hint hp hd).2

#print axioms on_strip_for_basis
#print axioms on_compact_for_basis
#print axioms all_strips
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
end
