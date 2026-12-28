import StringsIX.VertXiActual
import Bridge.Final

/-!
Events of probability tending to one, the laws of the joint eigenvectors along a family of parameters (b(τ), z(τ)), and
given joint eigenbases in the sectors N = m_L as a member of such a family (09_segments.tex:32-45, 131-132).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original.Sel
open Bridge Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed)
open Gibbs.Bond (pressure)
open XXZ.StringsIX (Prob.Weights Prob.large)
open XXZ.StringsIX.Resonance.Opp
open XXZ.StringsIX.Resonance.Model (BergamaschiChen linkTemperature linkTemperature_pos)
open XXZ.StringsIX.Segment.Plane (Schedule Index spectral)
open Step61.Site.Fusion.Spin.MetricForm
open Product.ScalarQuotient (Interior)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩


section Api
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {A B : ∀ L, Ω L → Prop}

/-- The event A_L has probability tending to one for the laws P_L. -/
def Likely {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) (A : ∀ L, Ω L → Prop) : Prop :=
  Tendsto (fun L => P L {ω | ¬ A L ω}) atTop (𝓝 0)

theorem Likely.mono (h : Likely P A) (hAB : ∀ᶠ L in atTop, ∀ ω, A L ω → B L ω) : Likely P B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun L => zero_le)
    (hAB.mono fun L hL => measure_mono fun ω hω => show ¬ A L ω from fun hA => (show ¬ B L ω from hω) (hL ω hA))

theorem Likely.and (h1 : Likely P A) (h2 : Likely P B) : Likely P fun L ω => A L ω ∧ B L ω := by
  have h3 : Tendsto (fun L => P L {ω | ¬ A L ω} + P L {ω | ¬ B L ω}) atTop (𝓝 (0 + 0)) := Filter.Tendsto.add h1 h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun L => zero_le) fun L => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le {ω | ¬ A L ω} {ω | ¬ B L ω})
  exact not_and_or.1 (show ¬ (A L ω ∧ B L ω) from hω)

theorem Likely.of_eventually (h : ∀ᶠ L in atTop, ∀ ω, A L ω) : Likely P A := by
  refine tendsto_const_nhds.congr' (h.mono fun L hL => ?_)
  show (0 : ℝ≥0∞) = P L {ω | ¬ A L ω}
  rw [show {ω | ¬ A L ω} = ∅ from eq_empty_iff_forall_notMem.2 fun ω hω => (show ¬ A L ω from hω) (hL ω), measure_empty]

theorem Likely.finset {κ : Type*} (s : Finset κ) {F : κ → ∀ L, Ω L → Prop} (h : ∀ u ∈ s, Likely P (F u)) :
    Likely P fun L ω => ∀ u ∈ s, F u L ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Likely.of_eventually (Eventually.of_forall fun L ω u hu => absurd hu (Finset.notMem_empty u))
  | insert u s hu ih =>
    refine ((h u (Finset.mem_insert_self u s)).and (ih fun v hv => h v (Finset.mem_insert_of_mem hv))).mono
      (Eventually.of_forall fun L ω hω v hv => ?_)
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hω.1
    · exact hω.2 v hv

/-- Events S_L whose probability does not tend to zero contain samples of a likely event. -/
theorem Likely.exists_mem (h : Likely P A) {S : ∀ L, Set (Ω L)} (hS : ¬ Likely P fun L ω => ω ∉ S L) :
    ∃ L, ∃ ω ∈ S L, A L ω := by
  by_contra hc
  exact hS (h.mono (Eventually.of_forall fun L ω hA hω => hc ⟨L, ω, hω, hA⟩))

theorem tendsto_of_near {u : ℕ → ℝ} {x : ℝ} (h : ∀ n : ℕ, |u n - x| < 1/((n:ℝ)+1)) : Tendsto u atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (h n).le) tendsto_one_div_add_atTop_nhds_zero_nat

end Api

/-- The parameter interval [0,1] of the path of the text, its origin and its end. -/
abbrev Iv : Type := General.Route.Interval

abbrev o0 : Iv := General.Route.first

abbrev o1 : Iv := General.Route.last

/-- The sectors N = m_L ≤ L as elements of Fin (L+1). -/
abbrev secF (m : ℕ → ℕ) (hm : ∀ L, m L ≤ L) (L : ℕ) : Fin (L+1) := ⟨m L, Nat.lt_succ_of_le (hm L)⟩

instance secNe {L : ℕ} (k : Fin (L+1)) : Nonempty (XXZ.Sector L k) :=
  Q.Generic.sector_index_nonempty (Nat.le_of_lt_succ k.isLt)

section Frames
variable {per : Bool} {t a g : ℝ} {T : Type}

/-- The law e^{-b(τ)E} on the joint eigenvectors of the sector N = M_L(τ) at the point τ of a family of parameters. -/
def pathLaw (G : General.Frames per t a g) (d : Schedule T) (τ : T) (L : ℕ) : Measure (XXZ.Sector L (d.m τ L)) :=
  gibbs (m := fun L => (d.m τ L : ℕ)) per t a g (fun L => G.V L (d.m τ L)) (d.coupling τ) L

theorem frames_of {m : ℕ → ℕ} (hm : ∀ L, m L ≤ L) {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m}
    {q : ∀ L, Coeff L (m L)} (hF : ∀ L, Fixed per L (m L) t a g (V L) (f L) (q L)) :
    ∃ G : General.Frames per t a g, ∀ L,
      G.V L (secF m hm L) = V L ∧ G.F L (secF m hm L) = f L ∧ G.Q L (secF m hm L) = q L := by
  obtain ⟨G₀⟩ := General.fixed_frames per t a g
  refine ⟨⟨fun L => Function.update (G₀.V L) (secF m hm L) (V L), fun L => Function.update (G₀.F L) (secF m hm L) (f L),
    fun L => Function.update (G₀.Q L) (secF m hm L) (q L), fun L k => ?_⟩, fun L => ⟨?_, ?_, ?_⟩⟩
  · by_cases h : k = secF m hm L
    · subst h
      rw [Function.update_self, Function.update_self, Function.update_self]
      exact hF L
    · rw [Function.update_of_ne h, Function.update_of_ne h, Function.update_of_ne h]
      exact G₀.fixed L k
  · exact Function.update_self _ _ _
  · exact Function.update_self _ _ _
  · exact Function.update_self _ _ _

theorem likely_iff (G : General.Frames per t a g) (d : Schedule T) (τ : T) {P : Sigma Index → Prop} :
    (∀ᶠ y in Prob.large (G.activeWeights d τ), P y) ↔ Likely (pathLaw G d τ) fun L ω => P ⟨L, d.m τ L, ω⟩ := by
  rw [General.Frames.large_eq, Filter.eventually_map]
  exact Rows.large_iff (G.chosen d τ) {j | P (General.Frames.inject d τ j)}

/-- A law on the eigenvectors V_L(k_L) is a given law if the sectors, the bases and the Baxter coefficients agree. -/
theorem likely_sub {m : ℕ → ℕ} [∀ L, Nonempty (XXZ.Sector L (m L))] (hm : ∀ L, m L ≤ L) {V : ∀ L, Frame L (m L)}
    {q : ∀ L, Coeff L (m L)} (G : General.Frames per t a g) (hV : ∀ L, G.V L (secF m hm L) = V L)
    (hQ : ∀ L, G.Q L (secF m hm L) = q L) (b : ℝ) (P : ∀ L n : ℕ, (Fin (n+1) → ℂ) → Prop) {k : ∀ L, Fin (L+1)}
    (hk : k = secF m hm) :
    (Likely (fun L => gibbs (m := fun L => (k L : ℕ)) per t a g (fun L => G.V L (k L)) b L) fun L ω =>
      P L (k L) (G.Q L (k L) ω)) ↔ Likely (gibbs per t a g V b) fun L ω => P L (m L) (q L ω) := by
  subst hk
  obtain rfl : (fun L => G.V L (secF m hm L)) = V := funext hV
  obtain rfl : (fun L => G.Q L (secF m hm L)) = q := funext hQ
  exact Iff.rfl

/-- The law at the point τ is a given law if the sectors, the bases and the Baxter coefficients agree. -/
theorem likely_end {m : ℕ → ℕ} [∀ L, Nonempty (XXZ.Sector L (m L))] (hm : ∀ L, m L ≤ L) {V : ∀ L, Frame L (m L)}
    {q : ∀ L, Coeff L (m L)} (G : General.Frames per t a g) (hV : ∀ L, G.V L (secF m hm L) = V L)
    (hQ : ∀ L, G.Q L (secF m hm L) = q L) {d : Schedule T} {τ : T} (hd : d.m τ = secF m hm)
    {P : ∀ L n : ℕ, (Fin (n+1) → ℂ) → Prop} :
    (Likely (pathLaw G d τ) fun L ω => P L (d.m τ L) (G.Q L (d.m τ L) ω)) ↔
      Likely (gibbs per t a g V (d.coupling τ)) fun L ω => P L (m L) (q L ω) :=
  likely_sub hm G hV hQ (d.coupling τ) P hd

end Frames

theorem seg_eq (q h : ℕ → ℂ) (i k j : ℕ) :
    StringsIX.Segment.xi q h i k j = Seg.xi h q i k j ∧ StringsIX.Segment.aL q h i k j = Seg.aL h q i k j ∧
    StringsIX.Segment.aR q h i k j = Seg.aR h q i k j ∧ StringsIX.Segment.p q h i j = Seg.p h q i j ∧
    StringsIX.Segment.A q h i j = Fu h q i j ∧ StringsIX.Segment.B q h i j = Fu h q (i+1) (j+1) ∧
    StringsIX.Segment.C q h i j = Fu h q (i+1) j := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end XXZ.AnnalsGibbs.TBA.Original.Sel
end
