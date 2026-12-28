import AnnalsGibbs.OVIIIUniform
import AnnalsGibbs.PVIIIPhysical

/-! Proposition 3.2 in ζ. On the ascending list the first physical site
carries J e.plus and the last one J e.minus. The scalar TQ equation
contains the symmetric product of the end factors. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy Filter WithLp Matrix
open Step61.Site.Fusion.Spin.MetricForm.Line Product.PassNorm
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1350000
variable (e : Ends) {M : ℕ} {m : ℕ → ℕ} {b : Bool} {δ : ℝ}

theorem exchange_fields (L m : ℕ) (τ : ℂ → ℂ) :
    Q.openEnds L m Complex.sinh Complex.cosh τ e.η e.plus e.minus =
    Q.openEnds L m Complex.sinh Complex.cosh τ e.η e.minus e.plus := by
  have h : Q.ends Complex.sinh Complex.cosh e.η e.plus e.minus =
      Q.ends Complex.sinh Complex.cosh e.η e.minus e.plus := by
    funext z
    exact mul_comm _ _
  unfold Q.openEnds
  rw [h]

def trueEnergy (J h : ℝ) (B : Bases m) (L : ℕ) (i : Sector L (m L)) :=
  -(J/2) * meanEnergy e.α e.plus e.minus (liftVector (B L i)) + h*((m L:ℝ)-L/2)

def probabilityH (J h β : ℝ) (B : Bases m) (L : ℕ) :=
  boltzmann (fun i => -β * e.trueEnergy J h B L i)

theorem probabilityH_eq (J h β : ℝ) (B : Bases m) :
    e.probabilityH J h β B = e.prob (-J*β/2) B := by
  funext L
  rw [probabilityH,prob,← boltzmann_shift _ (β*h*((m L:ℝ)-L/2))]
  congr 1
  funext i
  unfold trueEnergy
  ring

theorem physical_action {B : Bases m} {τ : Values m}
    (hr : e.AllLevels B τ) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) :
    ∀ᶠ L in atTop, ∀ i,
      hamiltonian J h (J*e.plus) (J*e.minus) (Real.cos e.α) 0 false L *ᵥ
        (liftVector (B L i)).ofLp =
      (e.trueEnergy J h B L i : ℂ) • (liftVector (B L i)).ofLp := by
  filter_upwards [hr.2.1] with L hL i
  exact actual_action J h (J*e.plus) (J*e.minus) (Real.cos e.α) 0 false hJ (B L) i
    (meanEnergy e.α e.plus e.minus (liftVector (B L i))) (by simpa [hJ] using hL i)

theorem compact_basis {B : Bases m} {τ : Values m} (hB : e.AllLevels B τ)
    (J h β : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m) (hα : 0 ≤ e.α)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (phase b) * Real.sin (k*e.α) * Real.sin (((M+2-k:ℕ):ℝ)*e.α))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*e.α-j*Real.pi|) :
      ∀ K : Set ℂ, IsCompact K → K ⊆ Twisted.domain b δ →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ Twisted.domain b δ ∧
        (∃ C : ℝ, ∀ ζ ∈ V, ∀ L, ‖e.pMatrix L M (Twisted.start M e.α ζ)‖ ≤ C) ∧
        ∃ γ : ℝ, Control (e.probabilityH J h β B)
          (fun L i ζ => e.P L (M+2) (τ L i) (Twisted.start M e.α ζ) - 1) V γ ∧
        ∀ q : ℕ, (M+2:ℝ)*e.α = q*Real.pi →
          Control (e.probabilityH J h β B)
            (fun L i ζ => e.X L M (τ L i) (Twisted.start M e.α ζ)) V γ := by
  rw [e.probabilityH_eq J h β B]
  intro K hk hs
  have hg := Twisted.start_continuous M e.α
  obtain ⟨U,ho,hku,hu,⟨C,hC⟩,γ,hγ,hx⟩ :=
    e.strip_control (M:=M) (b:=b) (δ:=δ) hB (-J*β/2) hm hint hα hp hd (hk.image hg)
      (Set.image_subset_iff.mpr fun ζ hz => (Twisted.in_strip M e.α).mpr (hs hz))
  refine ⟨Twisted.start M e.α ⁻¹' U,ho.preimage hg,Set.image_subset_iff.mp hku,
    fun ζ hz => (Twisted.in_strip M e.α).mp (hu hz),⟨C,fun _ hz => hC _ hz⟩,?_⟩
  have ha := Twisted.pullback (p:=e.prob (-J*β/2) B)
    (f:=fun L i v => e.P L (M+2) (τ L i) v - 1) hg hγ
  refine ⟨γ,ha,?_⟩
  intro q hq
  have hxa := Twisted.pullback (p:=e.prob (-J*β/2) B)
    (f:=fun L i => e.X L M (τ L i)) hg (hx q hq)
  exact hxa

theorem on_compact (hc : Complex.sinh e.η ≠ 0) (m : ℕ → ℕ) :
    ∃ B : Bases m, ∃ τ : Values m, e.AllLevels B τ ∧
      ∀ J h β : ℝ, J ≠ 0 →
      (∀ᶠ L in atTop, ∀ i,
        hamiltonian J h (J*e.plus) (J*e.minus) (Real.cos e.α) 0 false L *ᵥ
          (liftVector (B L i)).ofLp =
        (e.trueEnergy J h B L i : ℂ) • (liftVector (B L i)).ofLp) ∧
      ∀ (M : ℕ) (b : Bool) (δ : ℝ), (∀ L, m L ≤ L) → Gibbs.Bond.Interior m → 0 ≤ e.α →
      (∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (phase b) * Real.sin (k*e.α) * Real.sin (((M+2-k:ℕ):ℝ)*e.α)) →
      (∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*e.α-j*Real.pi|) →
      ∀ K : Set ℂ, IsCompact K → K ⊆ Twisted.domain b δ →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ Twisted.domain b δ ∧
        (∃ C : ℝ, ∀ ζ ∈ V, ∀ L, ‖e.pMatrix L M (Twisted.start M e.α ζ)‖ ≤ C) ∧
        ∃ γ : ℝ, Control (e.probabilityH J h β B)
          (fun L i ζ => e.P L (M+2) (τ L i) (Twisted.start M e.α ζ) - 1) V γ ∧
        ∀ q : ℕ, (M+2:ℝ)*e.α = q*Real.pi →
          Control (e.probabilityH J h β B)
            (fun L i ζ => e.X L M (τ L i) (Twisted.start M e.α ζ)) V γ := by
  obtain ⟨B,τ,hB⟩ := e.all_levels m hc
  refine ⟨B,τ,hB,fun J h β hJ => ⟨e.physical_action hB hJ h,?_⟩⟩
  intro M b δ hm hint hα hp hd
  exact e.compact_basis (M:=M) (b:=b) (δ:=δ) hB J h β hm hint hα hp hd

#print axioms compact_basis
#print axioms exchange_fields
#print axioms probabilityH_eq
#print axioms physical_action
#print axioms on_compact
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
