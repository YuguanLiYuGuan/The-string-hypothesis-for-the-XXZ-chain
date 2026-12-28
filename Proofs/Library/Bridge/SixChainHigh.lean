import Bridge.SixChainUnif3

/-!
Densities 1/2 < ν < 1 (01_introduction.tex, l. 81-83; 01_statement.tex, l. 30-32 and 126-129): the conclusions of Theorems A, 6.1,
6.2 and of Corollary 1.2 for the chain with reversed spins imply those for the given joint eigenbases themselves.

For M_i > L/2 the roots w_i are those of the vector with reversed spins, which has L - M_i < L/2 down spins.  By `laws_reversed`
there are joint eigenbases of the chain with the reversed boundary terms that have the same roots for these i, and their laws at
the field -z and the density 1-ν agree with those of the given bases at z and ν on all sets of such i.  Hence every assertion on
the roots, the strings and the available positions that holds for the reversed chain with probability tending to one also holds
for the given bases.

* `event_transfer`: probabilities under laws that agree on events with probability tending to one;
* `exists_strings`: the strings are those of the reversed chain for M_i > L/2;
* `Reversed`, `Reversed.apply`: the relation between the two sequences of bases, and the passage for all conclusions;
* `Reversed.axis_pos`, `Reversed.plane_pos`, `Reversed.large_pos`: the available positions are the same for M_i > L/2;
* `reversed_axis`, `reversed_plane`, `reversed_large`: such bases exist in the four regimes.  At rational angles their roots are
  those of the prescription 02_spectrum.tex, l. 197-211, if those of the given bases are.

The theorems are in `Bridge.SixChainHigh2` (Theorems 6.1, 6.2) and `Bridge.SixChainHigh3` (Corollary 1.2, Theorem A(i), (ii)).
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Plane
open Gibbs.Bond (pressure)

/-! ### Laws that agree on events with probability tending to one -/

section Events
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P P' : ∀ n, Measure (Ω n)} {G : ∀ n, Set (Ω n)}
  (h0 : Tendsto (fun n => P n {ω | ω ∉ G n}) atTop (𝓝 0)) (h1 : ∀ᶠ n in atTop, ∀ S ⊆ G n, P n S = P' n S)
include h0 h1

/-- If P_n and P'_n agree on the subsets of G_n, and G_n has probability tending to one under P_n, then the probability of E_n
tends to zero under P_n if that of E'_n does under P'_n and E_n ⊆ E'_n on G_n. -/
theorem event_transfer {E E' : ∀ n, Set (Ω n)} (hE : ∀ n, ∀ ω ∈ G n, ω ∈ E n → ω ∈ E' n)
    (h : Tendsto (fun n => P' n (E' n)) atTop (𝓝 0)) : Tendsto (fun n => P n (E n)) atTop (𝓝 0) := by
  have h2 := h.add h0
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (.of_forall fun _ => zero_le) (h1.mono fun n hn => ?_)
  calc P n (E n) ≤ P n (E n ∩ G n ∪ {ω | ω ∉ G n}) := measure_mono fun ω hω => (em (ω ∈ G n)).imp (fun h3 => ⟨hω, h3⟩) id
    _ ≤ P n (E n ∩ G n) + P n {ω | ω ∉ G n} := measure_union_le _ _
    _ ≤ P' n (E' n) + P n {ω | ω ∉ G n} := by
        rw [hn _ inter_subset_right]
        exact add_le_add (measure_mono fun ω hω => hE n ω hω.2 hω.1) le_rfl

/-! ### The conclusions for the roots -/

variable {R : Regime} {d : Bdry} {m m' : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {w' : ∀ n ω, Fin (m' n ω) → ℂ ⊕ R.E}
  (hw : ∀ n, ∀ ω ∈ G n, (⟨_, w' n ω⟩ : RootList R) = ⟨_, w n ω⟩) {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ}

include hw in
/-- A property of the list of roots. -/
theorem list_event (p : ℕ → RootList R → Prop) (h : Tendsto (fun n => P' n {ω | p n ⟨_, w' n ω⟩}) atTop (𝓝 0)) :
    Tendsto (fun n => P n {ω | p n ⟨_, w n ω⟩}) atTop (𝓝 0) :=
  event_transfer h0 h1 (fun n ω hω h2 => (congrArg (p n) (hw n ω hω)).mpr h2) h

include hw in
/-- Theorem A(i). -/
theorem roots_transfer {μ : Measure ℂ} (H : R.RootsConverge P' d w' μ) : R.RootsConverge P d w μ where
  weak F hF hb hp ε hε := list_event h0 h1 hw
    (fun n x => ε ≤ |∫ y, F y ∂(R.rootMeasure (d.r * (n+2)) x.2) - ∫ y, F y ∂μ|) (H.weak F hF hb hp ε hε)
  ends ε hε := list_event h0 h1 hw
    (fun n x => ε ≤ ({i | ∃ a, x.2 i = .inr a}.ncard : ℝ) / (d.r * (n+2) : ℕ)) (H.ends ε hε)

include hw in
/-- Corollary 1.2. -/
theorem fraction_transfer {ε c : ℝ} (H : R.FractionCovered P' d w' u θ ε c) : R.FractionCovered P d w u θ ε c :=
  list_event h0 h1 hw (fun n x => ¬ ∃ S : Choice u x.1, (∀ s, S.cen s ∈ R.centres d ∧ ∀ k, ∃ y, x.2 (S.mem s k) = .inl y ∧
    R.Phys d y ∧ ∃ l : ℤ, ‖y - (S.cen s + (θ (S.typ s) (k+1) : ℂ) * Complex.I) - l * R.p‖ ≤ Real.exp (-(c * (n+2 : ℕ)))) ∧
    (1 - ε) * ((x.1 : ℝ) / d.r) ≤ ∑ s, (u (S.typ s) : ℝ)) H

/-! ### The conclusions for the strings -/

/-- A list of roots with strings among them. -/
abbrev StringList (R : Regime) {ι : Type*} (u : ι → ℕ) := Σ k : ℕ, (Fin k → ℂ ⊕ R.E) × Choice u k

omit h0 h1 in
include hw in
/-- Strings among the roots w' are strings among the roots w where the two lists agree. -/
theorem exists_strings (S' : ∀ n ω, Choice u (m' n ω)) : ∃ S : ∀ n ω, Choice u (m n ω), ∀ n, ∀ ω ∈ G n,
    (⟨_, w' n ω, S' n ω⟩ : StringList R u) = ⟨_, w n ω, S n ω⟩ := by
  classical
  have h2 : ∀ (x y : RootList R) (S : Choice u x.1), x = y →
      ∃ T : Choice u y.1, (⟨x.1, x.2, S⟩ : StringList R u) = ⟨y.1, y.2, T⟩ := by
    rintro x _ S rfl
    exact ⟨S, rfl⟩
  have h3 : ∀ n ω, ∃ T : Choice u (m n ω), ω ∈ G n → (⟨_, w' n ω, S' n ω⟩ : StringList R u) = ⟨_, w n ω, T⟩ := fun n ω => by
    by_cases hω : ω ∈ G n
    · obtain ⟨T, hT⟩ := h2 _ _ (S' n ω) (hw n ω hω)
      exact ⟨T, fun _ => hT⟩
    · exact ⟨⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun s => s.elim0, fun q => q.1.elim0⟩, fun h => absurd h hω⟩
  choose S hS using h3
  exact ⟨S, fun n ω hω => hS n ω hω⟩

variable {S : ∀ n ω, Choice u (m n ω)} {S' : ∀ n ω, Choice u (m' n ω)}
  (hS : ∀ n, ∀ ω ∈ G n, (⟨_, w' n ω, S' n ω⟩ : StringList R u) = ⟨_, w n ω, S n ω⟩)

include hS in
/-- A property of the list of roots and of the strings. -/
theorem string_event (p : ℕ → StringList R u → Prop) (h : Tendsto (fun n => P' n {ω | p n ⟨_, w' n ω, S' n ω⟩}) atTop (𝓝 0)) :
    Tendsto (fun n => P n {ω | p n ⟨_, w n ω, S n ω⟩}) atTop (𝓝 0) :=
  event_transfer h0 h1 (fun n ω hω h2 => (congrArg (p n) (hS n ω hω)).mpr h2) h

open Classical in
include hS in
/-- Theorem A(ii). -/
theorem cover_transfer {ρ : ι → ℝ → ℝ} (H : R.StringsCover P' d w' u θ ρ S') : R.StringsCover P d w u θ ρ S where
  dev ε hε := string_event h0 h1 hS (fun _ x => ¬ ∀ s, x.2.2.cen s ∈ R.centres d ∧ ∀ k, ∃ y, x.2.1 (x.2.2.mem s k) = .inl y ∧
    R.Phys d y ∧ ∃ l : ℤ, ‖y - (x.2.2.cen s + (θ (x.2.2.typ s) (k+1) : ℂ) * Complex.I) - l * R.p‖ ≤ ε) (H.dev ε hε)
  rest ε hε := string_event h0 h1 hS (fun n x => ε ≤ ({i | (∀ s k, x.2.2.mem s k ≠ i) ∧
    ¬ ∃ y, x.2.1 i = .inl y ∧ d.r = 2 ∧ R.Phys d (-y)}.ncard : ℝ) / (n+2 : ℕ)) (H.rest ε hε)
  cen j hj g hg hb hp ε hε := string_event h0 h1 hS (fun n x =>
    ε ≤ |(∑ s, if x.2.2.typ s = j then g (x.2.2.cen s) else 0) / (n+2 : ℕ) - d.r * ∫ y in R.centres d, g y * ρ j y|)
    (H.cen j hj g hg hb hp ε hε)

include hS in
/-- Theorem 6.1, first sentence, if the sets of the available positions agree. -/
theorem strong_transfer {ρ : ι → ℝ → ℝ} {A A' : ∀ n, Ω n → ι → Set ℝ} (hA : ∀ n, ∀ ω ∈ G n, A' n ω = A n ω) {h : ℕ → ℝ}
    (H : StrongStrings R P' d w' u θ ρ A' h S') : StrongStrings R P d w u θ ρ A h S where
  cover := cover_transfer h0 h1 hS H.cover
  dev := string_event h0 h1 hS (fun n x => ¬ ∀ s, R.Tight θ x.2.1 x.2.2 (Real.exp (-h (n+2))) s) H.dev
  pos := event_transfer h0 h1 (fun n ω hω h2 => (congrArg (fun x : StringList R u =>
    ¬ ∀ s, x.2.2.cen s ∈ A' n ω (x.2.2.typ s)) (hS n ω hω)).mpr (by rw [hA n ω hω]; exact h2)) H.pos
  sep := string_event h0 h1 hS (fun _ x => ¬ ∀ s s', x.2.2.typ s = x.2.2.typ s' → x.2.2.cen s = x.2.2.cen s' → s = s') H.sep

include hS in
/-- Theorem 6.2. -/
theorem fixed_transfer {c : ι → ℝ → ℝ → ℝ} (H : FixedWith R P' d w' u θ c S') : FixedWith R P d w u θ c S :=
  fun j hj a₁ a₂ ha => string_event h0 h1 hS (fun n x => ¬ ∀ s, x.2.2.typ s = j → x.2.2.cen s ∈ Icc a₁ a₂ →
    R.Tight θ x.2.1 x.2.2 (Real.exp (-(c j a₁ a₂ * (n+2 : ℕ)))) s) (H j hj a₁ a₂ ha)

include hS in
/-- Theorem 6.1, second sentence. -/
theorem exp_transfer {c : ℝ → ℝ → ℝ} (H : ExpWith R P' d w' u θ c S') : ExpWith R P d w u θ c S := fun a₁ a₂ ha =>
  string_event h0 h1 hS (fun n x => ¬ ∀ s, x.2.2.cen s ∈ Icc a₁ a₂ →
    R.Tight θ x.2.1 x.2.2 (Real.exp (-(c a₁ a₂ * (n+2 : ℕ)))) s) (H a₁ a₂ ha)

/-- Theorem 6.1, third sentence. -/
theorem density_transfer {A A' : ∀ n, Ω n → Set ℝ} (hA : ∀ n, ∀ ω ∈ G n, A' n ω = A n ω) {T : ℝ → ℝ}
    (H : HasDensity R P' d A' T) : HasDensity R P d A T := fun a₁ a₂ h12 ha ε hε =>
  event_transfer h0 h1 (fun n ω hω h2 => by
    rw [mem_ofPred_eq] at h2 ⊢
    rw [hA n ω hω]
    exact h2) (H a₁ a₂ h12 ha ε hε)

end Events

/-! ### The kind of the ends -/

section Kind
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {R : Regime} {d d' : Bdry} (hd : d'.r = d.r)
  {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {S : ∀ n ω, Choice u (m n ω)}
include hd

/-! The conclusions depend on the ends only through their kind and, for the available positions, through the sets A. -/

theorem roots_kind {μ : Measure ℂ} (H : R.RootsConverge P d' w μ) : R.RootsConverge P d w μ := by
  cases d <;> cases d' <;> first | (simp [Bdry.r] at hd; done) | exact ⟨H.weak, H.ends⟩

theorem fraction_kind {ε c : ℝ} (H : R.FractionCovered P d' w u θ ε c) : R.FractionCovered P d w u θ ε c := by
  cases d <;> cases d' <;> first | (simp [Bdry.r] at hd; done) | exact H

theorem cover_kind {ρ : ι → ℝ → ℝ} (H : R.StringsCover P d' w u θ ρ S) : R.StringsCover P d w u θ ρ S := by
  cases d <;> cases d' <;> first | (simp [Bdry.r] at hd; done) | exact ⟨H.dev, H.rest, H.cen⟩

theorem strong_kind {ρ : ι → ℝ → ℝ} {A : ∀ n, Ω n → ι → Set ℝ} {h : ℕ → ℝ} (H : StrongStrings R P d' w u θ ρ A h S) :
    StrongStrings R P d w u θ ρ A h S := ⟨cover_kind hd H.cover, H.dev, H.pos, H.sep⟩

theorem fixed_kind {c : ι → ℝ → ℝ → ℝ} (H : FixedWith R P d' w u θ c S) : FixedWith R P d w u θ c S := by
  cases d <;> cases d' <;> first | (simp [Bdry.r] at hd; done) | exact H

theorem exp_kind {c : ℝ → ℝ → ℝ} (H : ExpWith R P d' w u θ c S) : ExpWith R P d w u θ c S := by
  cases d <;> cases d' <;> first | (simp [Bdry.r] at hd; done) | exact H

theorem density_kind {A : ∀ n, Ω n → Set ℝ} {T : ℝ → ℝ} (H : HasDensity R P d' A T) : HasDensity R P d A T := by
  cases d <;> cases d' <;> first | (simp [Bdry.r] at hd; done) | exact H

end Kind

/-! ### The reversed chain -/

section Reversed
variable {R : Regime} {J h' Δ : ℝ} {e : Boundary}

/-- The bases B' for the reversed boundary terms, with the roots w', belong to the bases B with the roots w: for all i with
M_i > L/2 one has M'_i = L - M_i and w'_i = w_i, and for every law P in `Laws` at (z,ν) these i have probability tending to one,
and there is a law P' in `Laws` at (-z,1-ν) for B' that agrees with P on all sets of such i for large L. -/
structure Reversed (B : ∀ n, JointBasis J h' Δ e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E) (b z ν : ℝ)
    (B' : ∀ n, JointBasis J h' Δ e.rvs n) (w' : ∀ n i, Fin (e.rvs.r * (B' n).minority i) → ℂ ⊕ R.E) : Prop where
  number : ∀ n i, n+2 < 2 * (B n).M i → (B' n).M i = n+2 - (B n).M i
  roots : ∀ n i, n+2 < 2 * (B n).M i → (⟨_, w' n i⟩ : RootList R) = ⟨_, w n i⟩
  laws : ∀ P ∈ Laws B b z ν, Tendsto (fun n => P n {i | ¬ n+2 < 2 * (B n).M i}) atTop (𝓝 0) ∧
    ∃ P' ∈ Laws B' b (-z) (1-ν), ∀ᶠ n in atTop, ∀ S ⊆ {i | n+2 < 2 * (B n).M i}, P n S = P' n S

variable {B : ∀ n, JointBasis J h' Δ e n} {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E} {b z ν : ℝ}
  {B' : ∀ n, JointBasis J h' Δ e.rvs n} {w' : ∀ n i, Fin (e.rvs.r * (B' n).minority i) → ℂ ⊕ R.E}

theorem rvs_r (e : Boundary) : e.rvs.r = e.r := by cases e <;> rfl

theorem conv_rvs_r (J : ℝ) (neg : Bool) (M M' : ℕ → ℕ) (e : Boundary) : (e.rvs.conv J neg M').r = (e.conv J neg M).r := by
  rw [Boundary.conv_r, Boundary.conv_r, rvs_r]

/-- For M > L/2 a function of the boundary terms of the transformed chain and of the roots has the same value for the reversed
chain. -/
theorem Reversed.same (H : Reversed B w b z ν B' w') {X : Type*} (F : Lim.Ends → RootList R → X) (neg : Bool) (n : ℕ)
    (i : Spins (n+2)) (hi : n+2 < 2 * (B n).M i) :
    F ((e.rvs.conv J neg fun _ => (B' n).M i).toEnds (n+2)) ⟨_, w' n i⟩ =
      F ((e.conv J neg fun _ => (B n).M i).toEnds (n+2)) ⟨_, w n i⟩ := by
  rw [H.roots n i hi, H.number n i hi, toEnds_eq, toEnds_eq, ends_same (same_rvs J neg e hi)]

/-- **The conclusions for the reversed chain imply those for the chain itself.**  Let P be a law in `Laws` at (z,ν) for B.  There
is a law P' in `Laws` at (-z,1-ν) for B' such that the convergence of the root measures, Corollary 1.2, the densities of positions
that agree for M_i > L/2, and, for strings S that depend only on those for B', Theorem A(ii) and the three assertions of
Theorems 6.1 and 6.2 hold for P if they hold for P'. -/
theorem Reversed.apply (H : Reversed B w b z ν B' w') {P : ∀ n, Measure (Spins (n+2))} (hP : P ∈ Laws B b z ν) {ι : Type*}
    (u : ι → ℕ) (θ : ι → ℕ → ℝ) : ∃ P' ∈ Laws B' b (-z) (1-ν), ∀ {d d' : Bdry}, d'.r = d.r →
    (∀ μ, R.RootsConverge P' d' w' μ → R.RootsConverge P d w μ) ∧
    (∀ ε c, R.FractionCovered P' d' w' u θ ε c → R.FractionCovered P d w u θ ε c) ∧
    (∀ (A A' : ∀ n, Spins (n+2) → Set ℝ) T, (∀ n i, n+2 < 2 * (B n).M i → A' n i = A n i) →
      HasDensity R P' d' A' T → HasDensity R P d A T) ∧
    ∀ S' : ∀ n i, Choice u (e.rvs.r * (B' n).minority i), ∃ S : ∀ n i, Choice u (e.r * (B n).minority i),
      (∀ ρ, R.StringsCover P' d' w' u θ ρ S' → R.StringsCover P d w u θ ρ S) ∧
      (∀ ρ (A A' : ∀ n, Spins (n+2) → ι → Set ℝ) h, (∀ n i, n+2 < 2 * (B n).M i → A' n i = A n i) →
        StrongStrings R P' d' w' u θ ρ A' h S' → StrongStrings R P d w u θ ρ A h S) ∧
      (∀ c, FixedWith R P' d' w' u θ c S' → FixedWith R P d w u θ c S) ∧
      (∀ c, ExpWith R P' d' w' u θ c S' → ExpWith R P d w u θ c S) ∧
      ∀ j T, HasDensity R P' d' (occupiedBy S' j) T → HasDensity R P d (occupiedBy S j) T := by
  obtain ⟨h0, P', hP', h1⟩ := H.laws P hP
  refine ⟨P', hP', fun {d d'} hd => ⟨fun μ h => roots_transfer h0 h1 H.roots (roots_kind hd h),
    fun ε c h => fraction_transfer h0 h1 H.roots (fraction_kind hd h),
    fun A A' T hA h => density_transfer h0 h1 hA (density_kind hd h), fun S' => ?_⟩⟩
  obtain ⟨S, hS⟩ := exists_strings (G := fun n => {i | n+2 < 2 * (B n).M i}) H.roots S'
  exact ⟨S, fun ρ h => cover_transfer h0 h1 hS (cover_kind hd h),
    fun ρ A A' x hA h => strong_transfer h0 h1 hS hA (strong_kind hd h), fun c h => fixed_transfer h0 h1 hS (fixed_kind hd h),
    fun c h => exp_transfer h0 h1 hS (exp_kind hd h), fun j T h => density_transfer h0 h1 (fun n i hi =>
      congrArg (fun x : StringList R u => {y | ∃ s, x.2.2.typ s = j ∧ x.2.2.cen s = y}) (hS n i hi)) (density_kind hd h)⟩

/-- The available positions for |Δ| ≥ 1. -/
theorem Reversed.axis_pos (H : Reversed B w b z ν B' w') (neg : Bool) (n : ℕ) (i : Spins (n+2)) (hi : n+2 < 2 * (B n).M i)
    (j : ℕ) :
    posAxis R (e.rvs.conv J neg fun _ => (B' n).M i) (n+2) (R.Q (w' n i)) j =
      posAxis R (e.conv J neg fun _ => (B n).M i) (n+2) (R.Q (w n i)) j := by
  rw [posAxis_eq, posAxis_eq]
  exact H.same (fun E x => posE R E (n+2) (R.Q x.2) j) neg n i hi

end Reversed

section Positions
variable {J h' Δ α : ℝ} {e : Boundary} {B : ∀ n, JointBasis J h' Δ e n} {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
  {b z ν : ℝ} {B' : ∀ n, JointBasis J h' Δ e.rvs n} {w' : ∀ n i, Fin (e.rvs.r * (B' n).minority i) → ℂ ⊕ Bool}
  (H : Reversed (R := hyperbolic α) B w b z ν B' w') (neg : Bool) (n : ℕ) (i : Spins (n+2)) (hi : n+2 < 2 * (B n).M i) (j : ℕ)
include H hi

/-- The available positions for 0 < α ≤ 1/2. -/
theorem Reversed.plane_pos : posPlane α (e.rvs.conv J neg fun _ => (B' n).M i) (n+2) ((hyperbolic α).Q (w' n i))
      (e.rvs.r * (B' n).minority i) j =
    posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j := by
  rw [posPlane_eq, posPlane_eq]
  exact H.same (fun E x => planeE α E (n+2) ((hyperbolic α).Q x.2) x.1 j) neg n i hi

/-- The available positions for 1/2 < α < 1. -/
theorem Reversed.large_pos : posLarge α (e.rvs.conv J neg fun _ => (B' n).M i) (n+2) ((hyperbolic α).Q (w' n i))
      (e.rvs.r * (B' n).minority i) j =
    posLarge α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j := by
  have h1 : ∀ d : Bdry, d.r = (d.toEnds (n+2)).r := fun d => by cases d <;> rfl
  unfold posLarge
  rw [h1 (e.rvs.conv J neg _), h1 (e.conv J neg _), posPlane_eq, posPlane_eq]
  exact H.same (fun E x => {y : ℝ | (if E.r = 1 then -y else y) ∈
    planeE (1-α) E (n+2) (fun v => (hyperbolic α).Q x.2 (π * Complex.I - v)) x.1 j}) neg n i hi

end Positions

/-! ### The four regimes -/

/-- p_z(b,-z) = (1-ν) - 1/2 if p_z(b,z) = ν - 1/2, because the pressure is even in z. -/
theorem deriv_reversed {b Δ z ν : ℝ} (hz : HasDerivAt (pressure b Δ) (ν - 1/2) z) :
    HasDerivAt (pressure b Δ) ((1-ν) - 1/2) (-z) := by
  convert deriv_neg hz using 1; ring

/-- The field z ≥ 0 for the density ν from the field -z ≤ 0 for the density 1-ν. -/
theorem unique_reversed {b Δ ν : ℝ} (h : ∃! z, z ≤ 0 ∧ HasDerivAt (pressure b Δ) ((1-ν) - 1/2) z) :
    ∃! z, 0 ≤ z ∧ HasDerivAt (pressure b Δ) (ν - 1/2) z := by
  obtain ⟨z, ⟨h1, h2⟩, h3⟩ := h
  refine ⟨-z, ⟨neg_nonneg.2 h1, by convert deriv_neg h2 using 1; ring⟩, fun y hy => ?_⟩
  rw [← h3 (-y) ⟨neg_nonpos.2 hy.1, deriv_reversed hy.2⟩, neg_neg]

/-- p(-b,z) at the angle 1-α is p(b,z) at the angle α. -/
theorem pressure_large (α b : ℝ) : pressure (-b) (Real.cos (π * (1-α))) = pressure b (Real.cos (π * α)) := funext fun z => by
  have h1 := partZ_limit (h := 0) one_ne_zero true (Real.cos (π * (1-α))) (.twisted 0) (-b) z
  rw [← large_angle α, show Main.turn true (-b) = b from neg_neg b] at h1
  exact tendsto_nhds_unique h1 (partZ_limit (h := 0) one_ne_zero false (Real.cos (π * α)) (.twisted 0) b z)

/-- The laws for the same basis at an equal value of the anisotropy. -/
theorem recast_laws {J h' Δ Δ' : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h' Δ e n) (hΔ : Δ = Δ') (b z ν : ℝ) :
    Laws (fun n => recast (B n) hΔ) b z ν = Laws B b z ν := by subst hΔ; rfl

section Regimes
variable {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} {b z ν : ℝ} (hν : 1/2 < ν)
include hJ hν

/-- |Δ| ≥ 1: for every sequence of joint eigenbases with the roots of their real Baxter polynomials. -/
theorem reversed_axis {R : Regime} {z₀ : ℂ} {Δ : ℝ} (W : LinesAxis.Model z₀ R Δ) (hz : HasDerivAt (pressure b Δ) (ν - 1/2) z)
    (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E}
    (hw : ∀ n, RootsZ z₀ R (B n) (w n)) : ∃ (B' : ∀ n, JointBasis J h' (Main.turn neg Δ) e.rvs n)
      (w' : ∀ n i, Fin (e.rvs.r * (B' n).minority i) → ℂ ⊕ R.E), (∀ n, RootsZ z₀ R (B' n) (w' n)) ∧
      Reversed B w (Main.turn neg b) z ν B' w' := by
  obtain ⟨-, B', w', h1, h2, h3⟩ := laws_reversed (ruleZ W) hJ
    (fun n => let ⟨A, a, ha⟩ := exists_basisZ W hJ h' neg e.rvs n; ⟨A, a, ruleZ_admits W A ha⟩) B
    (fun n => ruleZ_admits W (B n) (hw n)) hν hz
  exact ⟨B', w', fun n => ruleZ_roots W (h1 n), fun n i hi => (h2 n i hi).1, fun n i hi => (h2 n i hi).2.2, h3⟩

omit hJ hν in
/-- For 0 < α ≤ 1/2 there is a rule that admits exactly the bases and roots of the theorems: all of them at irrational angles,
those of the prescription 02_spectrum.tex, l. 197-211, at α = q/s. -/
theorem plane_rule {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) : ∃ K : Rules (hyperbolic α),
    (∀ {J : ℝ} (_ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) (n : ℕ),
      ∃ (A : JointBasis J h' (Main.turn neg (Real.cos (π * α))) e n) (a : ∀ i, Fin (e.r * A.minority i) → ℂ ⊕ Bool),
        K.Admits A a) ∧
    ∀ {J h' : ℝ} {neg : Bool} {e : Boundary} {n : ℕ} (A : JointBasis J h' (Main.turn neg (Real.cos (π * α))) e n)
      (a : ∀ i, Fin (e.r * A.minority i) → ℂ ⊕ Bool),
      K.Admits A a ↔ Roots A a ∧ ∀ q s : ℕ, q.Coprime s → α = q / s → PresetRoots q s A a := by
  have hn := Lines.sinh_ne h0 (by linarith : α < 1)
  by_cases hi : Irrational α
  · refine ⟨rulePlane (anyRule (π*α)), fun hJ h' neg e n => ?_, fun A a =>
      ⟨fun ha => ⟨Rule.Admits.roots (R := anyRule (π*α)) ha, fun q s _ e1 => (FieldZ.not_irrational e1 hi).elim⟩,
        fun ha => rulePlane_admits _ A (any_admits A ha.1)⟩⟩
    obtain ⟨A, a, ha⟩ := (anyRule (π*α)).exists_admits hJ hn h' neg e n
    exact ⟨A, a, rulePlane_admits _ A ha⟩
  · obtain ⟨q, s, -, hc, hα⟩ := FieldZ.lowest_terms h0 hi
    obtain ⟨K, m, hK, hs, hm, hsK, rfl, rfl⟩ := Rational.model_of hc hα h0 h
    let P := presetRule m.p m.hs hn Rel.rellich_sector
    refine ⟨rulePlane P, fun hJ h' neg e n => ?_, fun A a => ⟨fun ha => ⟨Rule.Admits.roots (R := P) ha, fun q' s' hc' hα' => ?_⟩,
      fun ha => rulePlane_admits P A (ha.2 _ _ hc hα)⟩⟩
    · obtain ⟨A, a, ha⟩ := P.exists_admits hJ hn h' neg e n
      exact ⟨A, a, rulePlane_admits _ A ha⟩
    · obtain ⟨rfl, rfl⟩ := FieldZ.lowest_unique h0 hc hα hc' hα'
      exact ha

/-- ±cos πα, 0 < α ≤ 1/2: the bases and roots of the prescription at rational angles, all of them at irrational angles. -/
theorem reversed_plane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π * α))) (ν - 1/2) z)
    (B : ∀ n, JointBasis J h' (Main.turn neg (Real.cos (π * α))) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, Roots (B n) (w n)) (hw' : ∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n)) :
    ∃ (B' : ∀ n, JointBasis J h' (Main.turn neg (Real.cos (π * α))) e.rvs n)
      (w' : ∀ n i, Fin (e.rvs.r * (B' n).minority i) → ℂ ⊕ Bool), (∀ n, Roots (B' n) (w' n)) ∧
      (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B' n) (w' n)) ∧
      Reversed (R := hyperbolic α) B w (Main.turn neg b) z ν B' w' := by
  obtain ⟨K, k1, k2⟩ := plane_rule h0 h
  obtain ⟨-, B', w', h1, h2, h3⟩ := laws_reversed K hJ (fun n => k1 hJ h' neg e.rvs n) B
    (fun n => (k2 (B n) (w n)).2 ⟨hw n, fun q s a a' => hw' q s a a' n⟩) hν hz
  exact ⟨B', w', fun n => ((k2 _ _).1 (h1 n)).1, fun q s a a' n => ((k2 _ _).1 (h1 n)).2 q s a a',
    fun n i hi => (h2 n i hi).1, fun n i hi => (h2 n i hi).2.2, h3⟩

/-- cos πα, 1/2 < α < 1, in the parameters and the rapidities of the chain itself. -/
theorem reversed_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) (hz : HasDerivAt (pressure b (Real.cos (π * α))) (ν - 1/2) z)
    (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, Roots (neg := false) (α := α) (B n) (w n)) (hw' : ∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
      PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k)) :
    ∃ (B' : ∀ n, JointBasis J h' (Real.cos (π * α)) e.rvs n) (w' : ∀ n i, Fin (e.rvs.r * (B' n).minority i) → ℂ ⊕ Bool),
      (∀ n, Roots (neg := false) (α := α) (B' n) (w' n)) ∧ (∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
        PresetRoots q s (neg := true) (recast (B' n) (large_angle α)) fun i k => mirror (w' n i k)) ∧
      Reversed (R := hyperbolic α) B w b z ν B' w' := by
  rw [← pressure_large] at hz
  obtain ⟨B₁, w₁, a1, a2, a3⟩ := reversed_plane hJ hν (neg := true) (by linarith : 0 < 1 - α) (by linarith) hz
    (fun n => recast (B n) (large_angle α)) (w := fun n i k => mirror (w n i k)) (fun n i => (line_mirror (B n) i).1 (hw n i)) hw'
  rw [show Main.turn true (-b) = b from neg_neg b] at a3
  refine ⟨fun n => recast (B₁ n) (large_angle α).symm, fun n i k => mirror (w₁ n i k), fun n i => (line_mirror _ i).2 ?_,
    fun q s h3 h4 n => ?_, a3.number, fun n i hi => ?_, fun P hP => ?_⟩
  · simp only [mirror_mirror]
    exact a1 n i
  · simp only [mirror_mirror]
    exact a2 q s h3 h4 n
  · have h5 := congrArg (fun x : RootList (hyperbolic (1-α)) => (⟨x.1, fun k => mirror (x.2 k)⟩ : RootList (hyperbolic α)))
      (a3.roots n i hi)
    simp only [mirror_mirror] at h5
    exact h5
  · rw [← recast_laws B (large_angle α)] at hP
    obtain ⟨h5, P', h6, h7⟩ := a3.laws P hP
    exact ⟨h5, P', by rw [recast_laws]; exact h6, h7⟩

end Regimes

#print axioms Reversed.apply
#print axioms reversed_axis
#print axioms reversed_plane
#print axioms reversed_large
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
