import ReadDet
import Bridge.SixChainGood
/-! Abstract of the annals_final text at cb0a034f.
Use the selected list of Theorem 1.2(2) and the same eigenvectors as
in Corollary 1.3. The latter may use its own subfamily of strings. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main
set_option maxHeartbeats 900000

/-- The two assertions hold simultaneously on a proportion tending to one
of the 2^(n+2) vectors. The length n+2 is used both for h and for the tolerance.
No identification of the two selections of strings is needed. -/
theorem uniform_both {J h' Δ : ℝ} {e : Boundary}
    {B : ∀ n, JointBasis J h' Δ e n} {R : Regime} {d : Bdry}
    {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {ρ : ι → ℝ → ℝ}
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E}
    {A : ∀ n, Spins (n+2) → ι → Set ℝ}
    {S : ∀ n i, Choice u (e.r * (B n).minority i)} {h : ℕ → ℝ}
    {δ c : ℝ}
    (hs : DeterministicStrings R (fun n => (B n).gibbs 0 0) d w u θ ρ A h S)
    (hf : R.FractionCovered (fun n => (B n).gibbs 0 0) d w u θ δ c) :
    ∃ ε : ℕ → ℝ, (∀ L, 0 < ε L) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n => ({i |
        (omissions R d (w n i) (S n i) : ℝ) ≤ ε (n+2) * (n+2 : ℕ) ∧
        Within R d θ (w n i) (S n i) (Real.exp (-h (n+2))) ∧
        ∃ T : Choice u (e.r * (B n).minority i),
          Within R d θ (w n i) T (Real.exp (-(c * (n+2 : ℕ)))) ∧
          (1 - δ) * (((e.r * (B n).minority i : ℕ) : ℝ) / d.r) ≤ ∑ s, (u (T.typ s) : ℝ)}.ncard : ℝ)
          / 2^(n+2)) atTop (𝓝 1) := by
  obtain ⟨ε, hpos, hlim, G, hg, hcov, -⟩ := hs.threshold
  refine ⟨ε, hpos, hlim, ?_⟩
  have hp (n : ℕ) (i : Spins (n+2)) : Within R d θ (w n i) (S n i) (Real.exp (-h (n+2))) := by
    intro s
    obtain ⟨hc, -, hx, ht⟩ := hs.precision n i s
    refine ⟨hc, fun k => ?_⟩
    obtain ⟨x,hx,hpx⟩ := hx k
    obtain ⟨y,hy,hly⟩ := ht k
    obtain rfl : x = y := Sum.inl_injective (hx.symm.trans hy)
    exact ⟨x,hx,hpx,hly⟩
  suffices key : ∀ T : ∀ n, Set (Spins (n+2)),
      Tendsto (fun n => (B n).gibbs 0 0 (T n)ᶜ) atTop (𝓝 0) →
      Tendsto (fun n => ((T n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 1) by
    apply key
    have hub := hg.add hf
    rw [add_zero] at hub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub (fun _ => zero_le)
      fun n => (measure_mono fun i hi => ?_).trans (measure_union_le _ _)
    exact or_iff_not_imp_left.mpr fun hn ha => hi ⟨(hcov n i (not_not.mp hn)).2, hp n i, ha⟩
  intro T ht
  have hc := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).const_sub 1
  rw [ENNReal.toReal_zero, sub_zero] at hc
  refine hc.congr fun n => ?_
  rw [← Chain.law_zero (B n).toLib, ← JointBasis.gibbs_eq]
  have hm : MeasurableSet (T n) := .of_discrete
  have hprob := probReal_add_probReal_compl (μ := (B n).gibbs 0 0) hm
  change 1 - ((B n).gibbs 0 0).real (T n)ᶜ = ((B n).gibbs 0 0).real (T n)
  linarith

#print axioms uniform_both
end XXZ.AnnalsGibbs.TBA.Bridge.Six
