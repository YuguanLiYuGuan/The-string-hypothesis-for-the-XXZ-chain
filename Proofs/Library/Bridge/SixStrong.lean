import Bridge.SixGlue

/-!
Theorem 6.1 (13b_precision.tex, l. 5-15; proof, l. 324-353) from the strings over intervals of centres.

* `exists_strings_with`: the diagonal choice, for a sequence of additional properties of the strings;
* `Strong`: the conclusion of the first part of Theorem 6.1: strings as in Theorem A(ii) such that, with probability tending to
  one, the largest deviation is at most e^{-h_L}, every centre is an available position of its row, and strings of one type have
  different centres;
* `strong_of_pieces`: the first part of Theorem 6.1 from the strings over the pieces.

The second part and Theorem 6.2, with exponents chosen before h, are in `SixRates`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Function ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw

variable {X Z ι : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {lam : Measure X} [SFinite lam]
  {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G : Set X}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)}
  {w : ∀ L ω, Fin (n L ω) → Option (X × Z)}

/-- **The diagonal choice** (13b_precision.tex, l. 324-327).  If for every k and every ε > 0, with probability tending to one,
there are strings with the error ε in the sense of Theorem A(ii) and with the property Q k, where Q k is decreasing in k, then
strings can be chosen for each length and each sample such that Theorem A(ii) holds and every Q k holds with probability tending
to one. -/
theorem exists_strings_with {r : ℕ} (hr : 0 < r) (hD : Dn lam len ρ) {Q : ℕ → ∀ L ω, Strings len X (n L ω) → Prop}
    (hQ : ∀ k k' L ω S, k ≤ k' → Q k' L ω S → Q k L ω S)
    (h : ∀ (k : ℕ) (ε : ℝ), 0 < ε → Tendsto (fun L => P L {ω | ¬ ∃ S,
      Fits lam len hgt ρ G (r * L) (w L ω) ε S ∧ Q k L ω S}) atTop (𝓝 0)) :
    ∃ S : ∀ L ω, Strings len X (n L ω), CoveredBy P r lam len hgt ρ G w S ∧
      ∀ k, Tendsto (fun L => P L {ω | ¬ Q k L ω (S L ω)}) atTop (𝓝 0) := by
  classical
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨κ, h1, h2⟩ := diagonal fun k : ℕ => h k (1/((k:ℝ)+1)) (by positivity)
  let e : ℕ → ℝ := fun L => 1/((κ L:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp h1
  let S : ∀ L ω, Strings len X (n L ω) := fun L ω =>
    if h : ∃ S, Fits lam len hgt ρ G (r * L) (w L ω) (e L) S ∧ Q (κ L) L ω S then h.choose else noStrings len X _
  have hS : ∀ L ω, (∃ S, Fits lam len hgt ρ G (r * L) (w L ω) (e L) S ∧ Q (κ L) L ω S) →
      Fits lam len hgt ρ G (r * L) (w L ω) (e L) (S L ω) ∧ Q (κ L) L ω (S L ω) := fun L ω h => by
    change Fits lam len hgt ρ G (r * L) (w L ω) (e L) (if h : _ then _ else _) ∧ Q (κ L) L ω (if h : _ then _ else _)
    rw [dite_eq_left h]
    exact h.choose_spec
  have hbad : ∀ A : ∀ L, Set (Ω L), (∀ᶠ L in atTop, ∀ ω ∈ A L,
      ¬ (Fits lam len hgt ρ G (r * L) (w L ω) (e L) (S L ω) ∧ Q (κ L) L ω (S L ω))) →
      Tendsto (fun L => P L (A L)) atTop (𝓝 0) := fun A hA =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun L => zero_le)
      (hA.mono fun L hL => measure_mono fun ω hω h3 => hL ω hω (hS L ω h3))
  refine ⟨S, ⟨fun ε hε => hbad _ ?_, fun ε hε => hbad _ ?_, fun i hi f ε hε => hbad _ ?_⟩, fun k => hbad _ ?_⟩
  · filter_upwards [he.eventually (Iic_mem_nhds hε)] with L hL ω hω h3
    exact hω (h3.1.near.mono hL)
  · filter_upwards [he.eventually (gt_mem_nhds (show 0 < ε / r by positivity)), eventually_gt_atTop 0] with L hL hL0 ω hω h3
    have hL' : (0:ℝ) < L := by exact_mod_cast hL0
    have h4 := h3.1.rest
    rw [le_div_iff₀ hL'] at hω
    push_cast at h4
    rw [lt_div_iff₀ hr'] at hL
    nlinarith
  · obtain ⟨ε₁, h3, h4⟩ := cen_all (Z := Z) (hgt := hgt) (G := G) hD hi f (show 0 < ε / (2*r) by positivity)
    filter_upwards [he.eventually (Iic_mem_nhds h3), eventually_gt_atTop 0] with L hL hL0 ω hω h5
    have hL' : (0:ℝ) < L := by exact_mod_cast hL0
    have h6 := h4 _ _ _ _ _ hL h5.1
    have h7 : (S L ω).sum i f / L - r * ∫ x in G, f x * ρ i x ∂lam =
        r * ((S L ω).sum i f / ((r * L : ℕ) : ℝ) - ∫ x in G, f x * ρ i x ∂lam) := by
      push_cast; field_simp
    rw [h7, abs_mul, abs_of_pos hr'] at hω
    have h8 := mul_le_mul_of_nonneg_left h6 hr'.le
    have h9 : (r:ℝ) * (ε / (2*r)) = ε/2 := by field_simp
    linarith
  · filter_upwards [h1.eventually_ge_atTop k] with L hL ω hω h3
    exact hω (hQ k (κ L) L ω _ hL h3.2)

/-- **The conclusion of Theorem 6.1, first part.**  The strings S satisfy Theorem A(ii); with probability tending to one, every
member of a string has a distance at most e^{-h_L} from its ideal position, every centre is an available position of the row of
its string, and strings of one type have different centres.  (Strings of the two terminal types may have the same centre.) -/
structure Strong (P : ∀ L, Measure (Ω L)) (r : ℕ) (lam : Measure X) (len : ι → ℕ) (hgt : ι → ℕ → Z) (ρ : ι → X → ℝ) (G : Set X)
    (w : ∀ L ω, Fin (n L ω) → Option (X × Z)) (Pos : ∀ L, Ω L → ι → X → Prop) (h : ℕ → ℝ) (S : ∀ L ω, Strings len X (n L ω)) :
    Prop where
  cover : CoveredBy P r lam len hgt ρ G w S
  dev : Tendsto (fun L => P L {ω | ¬ (S L ω).Near hgt G (w L ω) (Real.exp (-h L))}) atTop (𝓝 0)
  pos : Tendsto (fun L => P L {ω | ¬ ∀ s, Pos L ω ((S L ω).t s) ((S L ω).c s)}) atTop (𝓝 0)
  sep : Tendsto (fun L => P L {ω | ¬ Sep (S L ω)}) atTop (𝓝 0)

theorem tendsto_sub {A B : ∀ L, Set (Ω L)} (h : Tendsto (fun L => P L (B L)) atTop (𝓝 0))
    (hAB : ∀ᶠ L in atTop, A L ⊆ B L) :
    Tendsto (fun L => P L (A L)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun _ => zero_le)
    (hAB.mono fun _ hL => measure_mono hL)

variable {r : ℕ} {Pos : ∀ L, Ω L → ι → X → Prop} {h : ℕ → ℝ}

/-- Theorem 6.1, first part, from the statement for each ε. -/
theorem strong_of_fits (hr : 0 < r) (hD : Dn lam len ρ) (hS : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ ∃ S,
      Fits lam len hgt ρ G (r * L) (w L ω) ε S ∧ S.Near hgt G (w L ω) (Real.exp (-h L)) ∧ (∀ s, Pos L ω (S.t s) (S.c s)) ∧
        Sep S}) atTop (𝓝 0)) :
    ∃ S : ∀ L ω, Strings len X (n L ω), Strong P r lam len hgt ρ G w Pos h S := by
  obtain ⟨S, h1, h2⟩ := exists_strings_with (Q := fun _ L ω S => S.Near hgt G (w L ω) (Real.exp (-h L)) ∧
    (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S) hr hD (fun _ _ _ _ _ _ h => h) fun _ ε hε => hS ε hε
  exact ⟨S, h1, tendsto_sub (h2 0) (Eventually.of_forall fun L ω hω h3 => hω h3.1),
    tendsto_sub (h2 0) (Eventually.of_forall fun L ω hω h3 => hω h3.2.1),
    tendsto_sub (h2 0) (Eventually.of_forall fun L ω hω h3 => hω h3.2.2)⟩

/-- **Theorem 6.1, first part, from the strings over the pieces.** -/
theorem strong_of_pieces (hr : 0 < r) (hw : RootsTo P (fun L => r * L) w (strP lam len hgt ρ)) (hD : Dn lam len ρ)
    (hG0 : lam (frontier G) = 0) {𝒥 : Set (Set X)} (h𝒥 : Exhausts lam len ρ G 𝒥) (hh : Tendsto h atTop atTop)
    (hP : ∀ J ∈ 𝒥, ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) → ∀ δ : ℝ, 0 < δ → Tendsto (fun L => P L {ω | ¬ ∃ S,
      OnPiece lam len hgt ρ T J (r * L) (w L ω) (Real.exp (-h L)) δ S ∧ (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0)) :
    ∃ S : ∀ L ω, Strings len X (n L ω), Strong P r lam len hgt ρ G w Pos h S :=
  strong_of_fits hr hD fun _ hε => fits_of_pieces (tendsto_id.const_mul_atTop' hr) hw hD hG0 h𝒥
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh) (Φ := fun L ω i x _ => Pos L ω i x) hP hε

#print axioms exists_strings_with
#print axioms strong_of_pieces
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
