import StringsIX.SelectResonance

/-! The same prescribed family for every admissible strip, the long
and short observables, and every temperature. At t = kπ/s use k,s
in lowest terms. No number theoretic assumption on k,s is needed
for selection at fixed length itself. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Step61.Site.Fusion.Spin.MetricForm.Line
open Product.PassNorm Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator

variable {t : ℝ} {s : ℕ} {m : ℕ → ℕ}

/-- All choices are made separately at each length. -/
theorem all_lengths (hr : ∀ L, Rellich (Sector L (m L))) (hn : sinh (I*t) ≠ 0)
    (hs : 0 < s) (per : Bool) (k : ℕ) (b d : ℝ) :
    ∃ (W : ∀ L, Frame L (m L)) (f : Ends.Values m) (q : ∀ L, Coeff L (m L)),
      (∀ L, Prescribed per L (m L) k s t b d (W L) (f L) (q L)) ∧
      ∀ L, Fixed per L (m L) t b d (W L) (f L) (q L) := by
  choose W f q h using fun L => prescribe (hr L) hn hs per k b d
  exact ⟨W,f,q,h,fun L => (h L).fixed hn⟩

open Twisted

theorem periodic_result (hr : ∀ L, Rellich (Sector L (m L)))
    (hn : sinh (I*t) ≠ 0) (hs : 0 < s) (k : ℕ) (φ : ℝ) :
    ∃ (W : ∀ L, Frame L (m L)) (τ : Ends.Values m) (q : ∀ L, Coeff L (m L)),
      (∀ L, Prescribed true L (m L) k s t φ 0 (W L) (τ L) (q L)) ∧
      (∀ L, Fixed true L (m L) t φ 0 (W L) (τ L) (q L)) ∧
      let B := lifted W
      Realization t φ B τ ∧
      ∀ (J h β : ℝ), J ≠ 0 →
        (∀ᶠ L in atTop, ∀ i,
          hamiltonian J h 0 0 (Real.cos t) φ true L *ᵥ (liftVector (B L i)).ofLp =
            (physicalEnergy t φ J h B L i : ℂ) • (liftVector (B L i)).ofLp) ∧
      ∀ (M : ℕ) (b : Bool) (δ : ℝ), (∀ L, m L ≤ L) → Interior m →
        (∀ j : ℕ, 0 < j → j ≤ M+1 →
          0 < Real.cos (phase b) * Real.sin (j*t) * Real.sin (((M+2-j:ℕ):ℝ)*t)) →
        (∀ j : ℕ, 0 < j → j ≤ M+1 → ∀ l : ℤ, δ ≤ |j*t-l*Real.pi|) →
      ∀ K : Set ℂ, IsCompact K → K ⊆ domain b δ →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ domain b δ ∧
        (∃ C : ℝ, ∀ ζ ∈ V, ∀ L θ, ‖pMatrix L (M+1) (anisotropy t) (start M t ζ) θ‖ ≤ C) ∧
        ∃ γ : ℝ, Control (probabilityH t φ J h β B)
          (fun L i ζ => P t φ L (M+2) (τ L i) (start M t ζ) - 1) V γ ∧
        ∀ r : ℕ, (M+2:ℝ)*t = r*Real.pi →
          Control (probabilityH t φ J h β B)
            (fun L i ζ => X t φ L M (τ L i) (start M t ζ)) V γ := by
  obtain ⟨W,τ,q,hp,hf⟩ := all_lengths hr hn hs true k φ 0
  have hB := periodic_levels hn hf
  refine ⟨W,τ,q,hp,hf,hB,fun J h β hJ => ⟨physical_action hB hJ h,?_⟩⟩
  intro M b δ hm hint hsign hδ
  exact (on_compact_for_basis hB hJ h β hm hint hsign hδ).2

theorem open_result (hr : ∀ L, Rellich (Sector L (m L)))
    (hn : sinh (I*t) ≠ 0) (hs : 0 < s) (k : ℕ) (g d : ℝ) :
    ∃ (W : ∀ L, Frame L (m L)) (τ : Ends.Values m) (q : ∀ L, Coeff L (m L)),
      (∀ L, Prescribed false L (m L) k s t g d (W L) (τ L) (q L)) ∧
      (∀ L, Fixed false L (m L) t g d (W L) (τ L) (q L)) ∧
      let e := Ends.mk t g d
      let B := lifted W
      e.AllLevels B τ ∧
      ∀ J h β : ℝ, J ≠ 0 →
      (∀ᶠ L in atTop, ∀ i,
        hamiltonian J h (J*g) (J*d) (Real.cos t) 0 false L *ᵥ (liftVector (B L i)).ofLp =
        (e.trueEnergy J h B L i : ℂ) • (liftVector (B L i)).ofLp) ∧
      ∀ (M : ℕ) (b : Bool) (δ : ℝ), (∀ L, m L ≤ L) → Interior m → 0 ≤ t →
      (∀ j : ℕ, 0 < j → j ≤ M+1 →
      0 < Real.cos (phase b) * Real.sin (j*t) * Real.sin (((M+2-j:ℕ):ℝ)*t)) →
      (∀ j : ℕ, 0 < j → j ≤ M+1 → ∀ l : ℤ, δ ≤ |j*t-l*Real.pi|) →
      ∀ K : Set ℂ, IsCompact K → K ⊆ domain b δ →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ domain b δ ∧
        (∃ C : ℝ, ∀ ζ ∈ V, ∀ L, ‖e.pMatrix L M (start M t ζ)‖ ≤ C) ∧
        ∃ γ : ℝ, Control (e.probabilityH J h β B)
          (fun L i ζ => e.P L (M+2) (τ L i) (start M t ζ) - 1) V γ ∧
        ∀ r : ℕ, (M+2:ℝ)*t = r*Real.pi →
          Control (e.probabilityH J h β B)
            (fun L i ζ => e.X L M (τ L i) (start M t ζ)) V γ := by
  obtain ⟨W,τ,q,hp,hf⟩ := all_lengths hr hn hs false k g d
  have hB := open_levels hn hf
  let e := Ends.mk t g d
  refine ⟨W,τ,q,hp,hf,hB,fun J h β hJ => ⟨e.physical_action hB hJ h,?_⟩⟩
  intro M b δ hm hint ht hsign hδ
  exact e.compact_basis (M:=M) (b:=b) (δ:=δ) hB J h β hm hint ht hsign hδ

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.all_lengths
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.periodic_result
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.open_result
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
