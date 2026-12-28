import Bridge.SixChainCover
import Bridge.SixChainLaw
import Bridge.SixRates
import Bridge.SixDensity

/-!
Theorems 6.1 and 6.2 (13b_precision.tex, l. 5-15; 13c_distinct.tex, l. 2-7) for the laws of Theorem A: the inputs of
`Bridge.SixRates` and `Bridge.SixDensity` for all laws in `Laws`, from the same statements for all chains with fixed boundary
terms (`Chains`).

* `piece_pos`, `far_pos`, `numLim_pos`: the same statements for another property of the centres;
* `on_roots`, `on_piece`, `on_expPiece`, `on_far`: the convergence of the roots, the strings over one set of centres, and the loss
  of few strings on the second scale, with one exponent for all laws;
* `run_density`: the density of the available positions.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Asg Trunc
open Raw (Dn likely)

/-! ### Another property of the centres -/

section Transfer
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {n : ∀ L, Ω L → ℕ} {N : ℕ → ℕ} {X Z ι : Type*}
  [MetricSpace X] [MeasurableSpace X] [MetricSpace Z] {lam : Measure X} {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ}
  {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {Pos Pos' : ∀ L, Ω L → ι → X → Prop}

/-- Strings over the set U with a property of the centres that follows from the given one with probability tending to one. -/
theorem piece_pos {T : Finset ι} {U : Set X} {η : ℕ → ℝ} {δ : ℝ}
    (h' : ∀ i ∈ T, ∀ᶠ a : Σ L, Ω L in likely P, ∀ x ∈ U, Pos a.1 a.2 i x → Pos' a.1 a.2 i x)
    (h : Tendsto (fun L => P L {ω | ¬ ∃ S, OnPiece lam len hgt ρ T U (N L) (w L ω) (η L) δ S ∧
      (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0)) :
    Tendsto (fun L => P L {ω | ¬ ∃ S, OnPiece lam len hgt ρ T U (N L) (w L ω) (η L) δ S ∧
      (∀ s, Pos' L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0) := by
  have h1 : ∀ᶠ a : Σ L, Ω L in likely P, ∀ i ∈ T, ∀ x ∈ U, Pos a.1 a.2 i x → Pos' a.1 a.2 i x :=
    (Filter.eventually_all_finset T).2 h'
  have h2 : ∀ᶠ a : Σ L, Ω L in likely P, ∃ S, OnPiece lam len hgt ρ T U (N a.1) (w a.1 a.2) (η a.1) δ S ∧
    (∀ s, Pos a.1 a.2 (S.t s) (S.c s)) ∧ Sep S := h
  have h3 : ∀ᶠ a : Σ L, Ω L in likely P, ∃ S, OnPiece lam len hgt ρ T U (N a.1) (w a.1 a.2) (η a.1) δ S ∧
      (∀ s, Pos' a.1 a.2 (S.t s) (S.c s)) ∧ Sep S := by
    filter_upwards [h1, h2] with a h4 ⟨S, h5, h6, h7⟩
    exact ⟨S, h5, fun s => h4 _ (h5.typ s).1 _ (h5.typ s).2 (h6 s), h7⟩
  exact h3

/-- The loss of few strings, with a property of the centres that implies the given one. -/
theorem far_pos {G : Set X} {ε κ : ℝ} {η η' : ℕ → ℝ} {i₀ : ι} {U : Set X} (h' : ∀ L ω i x, Pos' L ω i x → Pos L ω i x)
    (h : Tendsto (fun L => P L {ω | ¬ ∀ S, Fits lam len hgt ρ G (N L) (w L ω) ε S → S.Near hgt G (w L ω) (η L) →
      (∀ s, Pos L ω (S.t s) (S.c s)) → Sep S → ((far S hgt (w L ω) i₀ U (η' L)).ncard : ℝ) ≤ κ * N L}) atTop (𝓝 0)) :
    Tendsto (fun L => P L {ω | ¬ ∀ S, Fits lam len hgt ρ G (N L) (w L ω) ε S → S.Near hgt G (w L ω) (η L) →
      (∀ s, Pos' L ω (S.t s) (S.c s)) → Sep S → ((far S hgt (w L ω) i₀ U (η' L)).ncard : ℝ) ≤ κ * N L}) atTop (𝓝 0) :=
  tendsto_sub h (Eventually.of_forall fun _ _ h1 h2 => h1 fun S h3 h4 h5 h6 => h2 S h3 h4 (fun s => h' _ _ _ _ (h5 s)) h6)

/-- The number of points in an interval for two properties that are equivalent there with probability tending to one. -/
theorem numLim_pos {x₁ x₂ m : ℝ} {p p' : ∀ L, Ω L → ℝ → Prop}
    (h' : ∀ᶠ a : Σ L, Ω L in likely P, ∀ x ∈ Icc x₁ x₂, p' a.1 a.2 x ↔ p a.1 a.2 x)
    (h : NumLim P N (fun L ω => {x ∈ Icc x₁ x₂ | p L ω x}) m) : NumLim P N (fun L ω => {x ∈ Icc x₁ x₂ | p' L ω x}) m :=
  h.congr (h'.mono fun a h1 h2 => by
    have e : {x ∈ Icc x₁ x₂ | p' a.1 a.2 x} = {x ∈ Icc x₁ x₂ | p a.1 a.2 x} := by
      ext x
      exact and_congr_right fun hx => h1 x hx
    rw [e]
    exact ⟨h2, rfl⟩)

theorem halfR_congr {d d' : Lim.Ends} (h : d.r = d'.r) : halfR d = halfR d' := by
  cases d <;> cases d' <;> first | rfl | exact absurd h (by simp [Lim.Ends.r])

theorem halfC_congr {d d' : Lim.Ends} (h : d.r = d'.r) : halfC d = halfC d' := by
  cases d <;> cases d' <;> first | rfl | exact absurd h (by simp [Lim.Ends.r])

theorem conv_ends_r (J : ℝ) (neg : Bool) (M : ℕ → ℕ) (L : ℕ) (e : Boundary) : ((e.conv J neg M).toEnds L).r = e.r := by
  cases e <;> rfl

end Transfer

/-! ### The laws of Theorem A -/

section Samples
variable {R : Regime} {J h' Δ : ℝ} {neg : Bool} {e : Boundary}

omit J h' Δ neg e in
theorem rowNumber_pos (e : Boundary) : 0 < e.r := by cases e <;> simp [Boundary.r]

/-- The laws of `Laws` as laws of the samples at the lengths L = n+2. -/
def Shifted (B : ∀ n, JointBasis J h' Δ e n) (b z ν : ℝ) : Set (∀ L, Measure (Spins (L-2+2))) :=
  (fun (P : ∀ n, Measure (Spins (n+2))) L => P (L-2)) '' Laws B b z ν

/-- The boundary terms of the transformed chain for the i-th eigenvector at the length L. -/
def bdryOf (B : ∀ n, JointBasis J h' (turn neg Δ) e n) (L : ℕ) (i : Spins (L-2+2)) : Lim.Ends :=
  (e.conv J neg fun _ => (B (L-2)).M i).toEnds L

/-- The roots of the i-th eigenvector at the length L. -/
def rootsOf {B : ∀ n, JointBasis J h' (turn neg Δ) e n} (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E) (L : ℕ)
    (i : Spins (L-2+2)) : RootList R := ⟨_, w (L-2) i⟩

end Samples

section Run
variable {R : Regime} {K : Rules R} {J h' Δ b z ν : ℝ} {neg : Bool} {e : Boundary} (hJ : J ≠ 0)
  (B : ∀ n, JointBasis J h' (turn neg Δ) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E}
  (hw : ∀ n, K.Admits (B n) (w n)) (h0 : 0 ≤ ν) (h1 : ν ≤ 1/2)
  (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs (turn neg b) z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
include hJ hw h0 h1 hc

/-- One event, for the samples at the lengths L. -/
theorem on_event {G : Lim.Ends → ℕ → Set (RootList R)}
    (hG : ∀ C : Chains K ν, C.e.r = e.r → Tendsto (fun L => C.law Δ b L {i | C.list L i ∈ G C.e L}) atTop (𝓝 0)) :
    ∀ P ∈ Shifted B (turn neg b) z ν, Tendsto (fun L => P L {i | rootsOf w L i ∈ G (bdryOf B L i) L}) atTop (𝓝 0) := by
  rintro _ ⟨P, hP, rfl⟩
  exact (tendsto_add_atTop_iff_nat 2).1 (on_tendsto hJ B hw h0 h1 hc hG P hP)

/-- Events with nested exponents, for the samples at the lengths L. -/
theorem on_events {β : Type*} {G : ℕ → β → ℕ → Lim.Ends → ℕ → Set (RootList R)}
    (mono : ∀ {k k' : ℕ} (a : β) {l l' : ℕ}, k ≤ k' → l ≤ l' → ∀ d L, G k' a l' d L ⊆ G k a l d L)
    (hG : ∀ C : Chains K ν, C.e.r = e.r → ∃ k, ∀ a, ∃ l,
      Tendsto (fun L => C.law Δ b L {i | C.list L i ∈ G k a l C.e L}) atTop (𝓝 0)) :
    ∃ k, ∀ a, ∃ l, ∀ P ∈ Shifted B (turn neg b) z ν,
      Tendsto (fun L => P L {i | rootsOf w L i ∈ G k a l (bdryOf B L i) L}) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := on_nested hJ B hw h0 h1 hc mono hG
  refine ⟨k, fun a => ?_⟩
  obtain ⟨l, hl⟩ := hk a
  refine ⟨l, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact (tendsto_add_atTop_iff_nat 2).1 (hl P hP)

variable {X Z ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [Countable ι] {lam : Measure X} {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G E : Set X}
  {pos : ℂ ⊕ R.E → Option (X × Z)} {Av : Lim.Ends → ℕ → RootList R → ι → X → Prop}

/-- The hypothesis on the roots. -/
theorem on_roots {μ : Measure (X × Z)} (hR : ∀ C : Chains K ν, C.e.r = e.r →
      RootsTo (C.law Δ b) (fun L => e.r * L) (fun L i k => pos (C.r L i k)) μ) :
    ∀ P ∈ Shifted B (turn neg b) z ν, RootsTo P (fun L => e.r * L) (fun L i k => pos ((rootsOf w L i).2 k)) μ :=
  fun P hP => ⟨fun U hU ε hε => on_event hJ B hw h0 h1 hc
      (G := fun _ L => {x | (hits (fun k => pos (x.2 k)) U : ℝ) / (e.r * L : ℕ) < μ.real U - ε})
      (fun C hC => (hR C hC).lower U hU ε hε) P hP,
    fun ε hε => on_event hJ B hw h0 h1 hc (G := fun _ L => {x | ε ≤ |(x.1 : ℝ) / (e.r * L : ℕ) - μ.real univ|})
      (fun C hC => (hR C hC).total ε hε) P hP⟩

/-- The strings over one set of centres. -/
theorem on_piece {T : Finset ι} {U : Set X} {η : ℕ → ℝ} {δ : ℝ} (hP : ∀ C : Chains K ν, C.e.r = e.r →
      Tendsto (fun L => C.law Δ b L {i | ¬ ∃ S, OnPiece lam len hgt ρ T U (e.r * L) (fun k => pos (C.r L i k)) (η L) δ S ∧
        (∀ s, Av C.e L (C.list L i) (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0)) :
    ∀ P ∈ Shifted B (turn neg b) z ν, Tendsto (fun L => P L {i | ¬ ∃ S,
      OnPiece lam len hgt ρ T U (e.r * L) (fun k => pos ((rootsOf w L i).2 k)) (η L) δ S ∧
        (∀ s, Av (bdryOf B L i) L (rootsOf w L i) (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0) :=
  on_event hJ B hw h0 h1 hc (G := fun d L => {x | ¬ ∃ S, OnPiece lam len hgt ρ T U (e.r * L) (fun k => pos (x.2 k)) (η L) δ S ∧
    (∀ s, Av d L x (S.t s) (S.c s)) ∧ Sep S}) hP

/-- The strings with an exponential deviation over a family of sets of centres: one exponent for all these sets and laws. -/
theorem on_expPiece {β : Type*} {T : β → Finset ι} {U : β → Set X} {δ : β → ℝ} (hP : ∀ C : Chains K ν, C.e.r = e.r →
      ∃ c : ℝ, 0 < c ∧ ∀ a, Tendsto (fun L => C.law Δ b L {i | ¬ ∃ S, OnPiece lam len hgt ρ (T a) (U a) (e.r * L)
        (fun k => pos (C.r L i k)) (Real.exp (-c * L)) (δ a) S ∧ (∀ s, Av C.e L (C.list L i) (S.t s) (S.c s)) ∧ Sep S})
          atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ P ∈ Shifted B (turn neg b) z ν, ∀ a, Tendsto (fun L => P L {i | ¬ ∃ S,
      OnPiece lam len hgt ρ (T a) (U a) (e.r * L) (fun k => pos ((rootsOf w L i).2 k)) (Real.exp (-c * L)) (δ a) S ∧
        (∀ s, Av (bdryOf B L i) L (rootsOf w L i) (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0) := by
  have expo : ∀ {c c' : ℝ} (L : ℕ), c ≤ c' → Real.exp (-c' * L) ≤ Real.exp (-c * L) := fun L h => by
    have h5 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    exact Real.exp_le_exp.2 (by nlinarith)
  obtain ⟨k, hk⟩ := on_events hJ B hw h0 h1 hc (β := β) (G := fun k a _ d L => {x | ¬ ∃ S, OnPiece lam len hgt ρ (T a) (U a)
    (e.r * L) (fun k => pos (x.2 k)) (Real.exp (-(1 / ((k:ℝ)+1)) * L)) (δ a) S ∧ (∀ s, Av d L x (S.t s) (S.c s)) ∧ Sep S})
    (fun a _ _ hk _ d L x hx => fun ⟨S, h2, h3⟩ => hx ⟨S, h2.mono (expo L (Nat.one_div_le_one_div hk)) le_rfl, h3⟩)
    fun C hC => by
      obtain ⟨c, h2, h3⟩ := hP C hC
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt h2
      exact ⟨k, fun a => ⟨0, tendsto_sub (h3 a) (Eventually.of_forall fun L i hi => fun ⟨S, h4, h5⟩ =>
        hi ⟨S, h4.mono (expo L hk.le) le_rfl, h5⟩)⟩⟩
  exact ⟨_, Nat.one_div_pos_of_nat (n := k), fun P hP a => let ⟨_, hl⟩ := hk a; hl P hP⟩

/-- The loss of few strings of the type i over the set U on the second scale: one exponent for all laws. -/
theorem on_far {i₀ : ι} {U : Set X} {η : ℕ → ℝ} (hF : ∀ C : Chains K ν, C.e.r = e.r → ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ →
      ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => C.law Δ b L {i | ¬ ∀ S, Fits lam len hgt ρ G (e.r * L) (fun k => pos (C.r L i k)) ε S →
        S.Near hgt G (fun k => pos (C.r L i k)) (η L) → (∀ s, Av C.e L (C.list L i) (S.t s) (S.c s)) → Sep S →
        ((far S hgt (fun k => pos (C.r L i k)) i₀ U (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (e.r * L : ℕ)}) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ P ∈ Shifted B (turn neg b) z ν, ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧
      Tendsto (fun L => P L {i | ¬ ∀ S, Fits lam len hgt ρ G (e.r * L) (fun k => pos ((rootsOf w L i).2 k)) ε S →
        S.Near hgt G (fun k => pos ((rootsOf w L i).2 k)) (η L) →
        (∀ s, Av (bdryOf B L i) L (rootsOf w L i) (S.t s) (S.c s)) → Sep S →
        ((far S hgt (fun k => pos ((rootsOf w L i).2 k)) i₀ U (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (e.r * L : ℕ)})
          atTop (𝓝 0) := by
  have far_le : ∀ {n : ℕ} (S : Strings len X n) (y : Fin n → Option (X × Z)) {δ δ' : ℝ}, δ ≤ δ' →
      ((far S hgt y i₀ U δ').ncard : ℝ) ≤ (far S hgt y i₀ U δ).ncard := fun S y δ δ' h => by
    refine Nat.cast_le.2 (ncard_le_ncard (fun s hs => ⟨hs.1, hs.2.1, fun h2 => hs.2.2 fun k => ?_⟩) (toFinite _))
    obtain ⟨q, h3, h4⟩ := h2 k
    exact ⟨q, h3, h4.trans h⟩
  have expo : ∀ {c c' : ℝ} (L : ℕ), c ≤ c' → Real.exp (-c' * L) ≤ Real.exp (-c * L) := fun L h => by
    have h5 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    exact Real.exp_le_exp.2 (by nlinarith)
  obtain ⟨k, hk⟩ := on_events hJ B hw h0 h1 hc (β := {κ : ℝ // 0 < κ}) (G := fun k κ l d L => {x | ¬ ∀ S,
    Fits lam len hgt ρ G (e.r * L) (fun k => pos (x.2 k)) (1 / ((l:ℝ)+1)) S → S.Near hgt G (fun k => pos (x.2 k)) (η L) →
      (∀ s, Av d L x (S.t s) (S.c s)) → Sep S →
      ((far S hgt (fun k => pos (x.2 k)) i₀ U (Real.exp (-(1 / ((k:ℝ)+1)) * L))).ncard : ℝ) ≤ κ.1 * (e.r * L : ℕ)})
    (fun a _ _ hk hl d L x hx => fun h2 => hx fun S h3 h4 h5 h6 => (far_le S _ (expo L (Nat.one_div_le_one_div hk))).trans
      (h2 S (fits_mono h3 (Nat.one_div_le_one_div hl)) h4 h5 h6)) fun C hC => by
      obtain ⟨c, h2, h3⟩ := hF C hC
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt h2
      refine ⟨k, fun κ => ?_⟩
      obtain ⟨ε, h4, h5⟩ := h3 κ.1 κ.2
      obtain ⟨l, hl⟩ := exists_nat_one_div_lt h4
      exact ⟨l, tendsto_sub h5 (Eventually.of_forall fun L i hi => fun h6 => hi fun S h7 h8 h9 h10 =>
        (far_le S _ (expo L hk.le)).trans (h6 S (fits_mono h7 hl.le) h8 h9 h10))⟩
  refine ⟨_, Nat.one_div_pos_of_nat (n := k), fun P hP κ hκ => ?_⟩
  obtain ⟨l, hl⟩ := hk ⟨κ, hκ⟩
  exact ⟨_, Nat.one_div_pos_of_nat (n := l), hl P hP⟩

/-- The density of random sets of positions. -/
theorem run_density {A : Lim.Ends → ℕ → RootList R → Set ℝ} {T : ℝ → ℝ} (hN : ∀ C : Chains K ν, C.e.r = e.r → ∀ a₁ a₂ : ℝ,
      a₁ ≤ a₂ → Icc a₁ a₂ ⊆ R.inner (e.conv J neg 0) → NumLim (C.law Δ b) (fun L => e.r * L)
        (fun L i => {x ∈ Icc a₁ a₂ | x ∈ A C.e L (C.list L i)}) (∫ x in Icc a₁ a₂, T x)) :
    ∀ P ∈ Laws B (turn neg b) z ν, HasDensity R P (e.conv J neg 0)
      (fun n i => A ((e.conv J neg fun _ => (B n).M i).toEnds (n+2)) (n+2) ⟨_, w n i⟩) T := fun P hP =>
  hasDensity_of (A' := fun L i => A (bdryOf B L i) L (rootsOf w L i)) (fun _ _ _ _ => Iff.rfl) fun a₁ a₂ h2 h3 ε hε => by
    rw [e.conv_r J neg 0]
    exact on_event hJ B hw h0 h1 hc (G := fun d L => {x | ¬ ({y ∈ Icc a₁ a₂ | y ∈ A d L x}.Finite ∧
      |(({y ∈ Icc a₁ a₂ | y ∈ A d L x}).ncard : ℝ) / (e.r * L : ℕ) - ∫ y in Icc a₁ a₂, T y| ≤ ε)})
      (fun C hC => hN C hC a₁ a₂ h2 h3 ε hε) _ ⟨P, hP, rfl⟩

end Run

#print axioms on_roots
#print axioms on_piece
#print axioms on_expPiece
#print axioms on_far
#print axioms run_density
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
