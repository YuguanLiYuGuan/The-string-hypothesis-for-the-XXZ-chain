import Bridge.SixChainUnif

/-!
The strings of Theorems 6.1 and 6.2 (13b_precision.tex, l. 5-14; 13c_distinct.tex, l. 2-7) with exponents that serve for all joint
eigenbases and all choices of their roots.

In `Bridge.SixChainRun` the joint eigenbases at all lengths and the roots are given, and the exponents are chosen then.  Here the
exponents are chosen first.  The argument is that of 14_limits.tex, l. 12-25, with the joint eigenbases in place of the sectors
(`one_index`).

* `Rooted`: a joint eigenbasis at one length with admitted roots;
* `unif_events`: probabilities that tend to zero for all laws in `Laws`, with one exponent for all joint eigenbases and roots;
* `unif_expPiece`, `unif_far`: `on_expPiece` and `on_far` with one exponent for all joint eigenbases and roots;
* `Tagged`, `tag`, `AllLaws`: the samples of all joint eigenbases with their roots as one sample space.  The theorems `*_family`
  of `Bridge.SixRates`, for a set of laws on one sample space, give exponents that do not depend on the joint eigenbases;
* `run_line_unif`, `run_exp_unif`, `run_circle_unif`: `run_line`, `run_exp`, `run_circle` with the exponents before the joint
  eigenbases and the roots.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Asg Trunc
open Raw (Dn)

/-! ### One exponent for all joint eigenbases -/

/-- A joint eigenbasis of the chain with n+2 sites and, for each of its vectors, a list of roots admitted by the rule K. -/
structure Rooted {R : Regime} (K : Rules R) (J h' Δ : ℝ) (neg : Bool) (e : Boundary) (n : ℕ) where
  B : JointBasis J h' (Main.turn neg Δ) e n
  w : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ R.E
  adm : K.Admits B w

theorem expo_mono {c c' : ℝ} (L : ℕ) (h : c ≤ c') : Real.exp (-c' * L) ≤ Real.exp (-c * L) :=
  Real.exp_le_exp.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) L])

section Events
variable {R : Regime} {K : Rules R} {J h' Δ b z ν : ℝ} {neg : Bool} {e : Boundary} (hJ : J ≠ 0) (h0 : 0 ≤ ν) (h1 : ν ≤ 1/2)
  (hc : ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) (ε : ℝ), 0 < ε →
    Tendsto (fun n => (B n).gibbs (Main.turn neg b) z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
include hJ h0 h1 hc

/-- **One exponent for all joint eigenbases and all roots.**  The events G_{c,a,ε} increase in c and ε.  If for every chain with
fixed boundary terms there is c > 0 such that for every a there is ε > 0 for which the probability of G_{c,a,ε} tends to zero,
then c and the function a ↦ ε can be chosen for all joint eigenbases, all admitted roots and all laws in `Laws` in common. -/
theorem unif_events {β : Type*} {G : ℝ → β → ℝ → Lim.Ends → ℕ → Set (RootList R)}
    (mono : ∀ {c c' : ℝ} (a : β) {ε ε' : ℝ}, c ≤ c' → ε ≤ ε' → ∀ d L, G c a ε d L ⊆ G c' a ε' d L)
    (hG : ∀ C : Chains K ν, C.e.r = e.r → ∃ c : ℝ, 0 < c ∧ ∀ a, ∃ ε : ℝ, 0 < ε ∧
      Tendsto (fun L => C.law Δ b L {i | C.list L i ∈ G c a ε C.e L}) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ a, ∃ ε : ℝ, 0 < ε ∧ ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n)
      (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E), (∀ n, K.Admits (B n) (w n)) → ∀ P ∈ Shifted B (Main.turn neg b) z ν,
        Tendsto (fun L => P L {i | rootsOf w L i ∈ G c a ε (bdryOf B L i) L}) atTop (𝓝 0) := by
  let q : ℕ → ℝ := fun k => 1 / ((k:ℝ)+1)
  have hq : ∀ k, 0 < q k := fun k => Nat.one_div_pos_of_nat
  have hq' : ∀ {k l : ℕ}, k ≤ l → q l ≤ q k := fun h => Nat.one_div_le_one_div h
  -- the statement for one joint eigenbasis at every length
  have h2 : ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E),
      (∀ n, K.Admits (B n) (w n)) → ∃ k, ∀ a, ∃ l, ∀ P ∈ Laws B (Main.turn neg b) z ν,
        Tendsto (fun n => P n (On B w (G (q k) a (q l)) n)) atTop (𝓝 0) := fun B w hw =>
    on_nested hJ B hw h0 h1 (hc B) (G := fun k a l => G (q k) a (q l)) (fun a _ _ hk hl => mono a (hq' hk) (hq' hl))
    fun C hC => by
      obtain ⟨c, h3, h4⟩ := hG C hC
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt h3
      refine ⟨k, fun a => ?_⟩
      obtain ⟨ε, h5, h6⟩ := h4 a
      obtain ⟨l, hl⟩ := exists_nat_one_div_lt h5
      exact ⟨l, tendsto_sub h6 (Eventually.of_forall fun L i hi => mono a hk.le hl.le _ _ hi)⟩
  -- the diagonal argument for the sectors of all joint eigenbases
  have h3 : ∃ k, ∀ a, ∃ l, ∀ y : ∀ n, Rooted K J h' Δ neg e n × Fin (n+3),
      Tendsto (fun n => (((y n).2 : ℕ) : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      Tendsto (fun n => (y n).1.B.sector (Main.turn neg b) z (y n).2 {i | (⟨_, (y n).1.w i⟩ : RootList R) ∈
        G (q k) a (q l) ((e.conv J neg fun _ => (y n).1.B.M i).toEnds (n+2)) (n+2)}) atTop (𝓝 0) := by
    by_contra hn
    push Not at hn
    choose a ha using hn
    obtain ⟨j, hj⟩ := one_index (Y := fun n => Rooted K J h' Δ neg e n × Fin (n+3)) (ν := ν) (fun n y => (y.2 : ℕ) / (n+2 : ℕ))
      (fun j n y => y.1.B.sector (Main.turn neg b) z y.2 {i | (⟨_, y.1.w i⟩ : RootList R) ∈
        G (q j.unpair.1) (a j.unpair.1) (q j.unpair.2) ((e.conv J neg fun _ => y.1.B.M i).toEnds (n+2)) (n+2)}) fun y hy => by
          obtain ⟨k, hk⟩ := h2 (fun n => (y n).1.B) (fun n => (y n).1.w) fun n => (y n).1.adm
          obtain ⟨l, hl⟩ := hk (a k)
          refine ⟨Nat.pair k l, ?_⟩
          simp only [Nat.unpair_pair]
          exact hl _ (Or.inl ⟨fun n => (y n).2, fun n => Nat.lt_succ_iff.1 (y n).2.2, hy, rfl⟩)
    obtain ⟨y, hy, h4⟩ := ha j.unpair.1 j.unpair.2
    exact h4 (hj y hy)
  obtain ⟨k, hk⟩ := h3
  refine ⟨q k, hq k, fun a => ?_⟩
  obtain ⟨l, hl⟩ := hk a
  refine ⟨q l, hq l, fun B w hw => ?_⟩
  -- the full Gibbs law
  obtain ⟨-, h4⟩ := laws_common B (hc B) h0 (by linarith) (F := fun _ n => On B w (G (q k) a (q l)) n) fun M h5 h6 =>
    ⟨0, hl (fun n => (⟨B n, w n, hw n⟩, ⟨M n, Nat.lt_succ_iff.2 (h5 n)⟩)) h6⟩
  rintro _ ⟨P, hP, rfl⟩
  exact (tendsto_add_atTop_iff_nat 2).1 (h4 P hP)

variable {X Z ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [Countable ι] {lam : Measure X} {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G : Set X}
  {pos : ℂ ⊕ R.E → Option (X × Z)} {Av : Lim.Ends → ℕ → RootList R → ι → X → Prop}

/-- `on_expPiece` with one exponent for all joint eigenbases and all roots. -/
theorem unif_expPiece {β : Type*} {T : β → Finset ι} {U : β → Set X} {δ : β → ℝ} (hP : ∀ C : Chains K ν, C.e.r = e.r →
      ∃ c : ℝ, 0 < c ∧ ∀ a, Tendsto (fun L => C.law Δ b L {i | ¬ ∃ S, OnPiece lam len hgt ρ (T a) (U a) (e.r * L)
        (fun k => pos (C.r L i k)) (Real.exp (-c * L)) (δ a) S ∧ (∀ s, Av C.e L (C.list L i) (S.t s) (S.c s)) ∧ Sep S})
          atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E),
      (∀ n, K.Admits (B n) (w n)) → ∀ P ∈ Shifted B (Main.turn neg b) z ν, ∀ a, Tendsto (fun L => P L {i | ¬ ∃ S,
        OnPiece lam len hgt ρ (T a) (U a) (e.r * L) (fun k => pos ((rootsOf w L i).2 k)) (Real.exp (-c * L)) (δ a) S ∧
          (∀ s, Av (bdryOf B L i) L (rootsOf w L i) (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0) := by
  obtain ⟨c, h2, h3⟩ := unif_events hJ h0 h1 hc (β := β) (G := fun c a _ d L => {x | ¬ ∃ S, OnPiece lam len hgt ρ (T a) (U a)
    (e.r * L) (fun k => pos (x.2 k)) (Real.exp (-c * L)) (δ a) S ∧ (∀ s, Av d L x (S.t s) (S.c s)) ∧ Sep S})
    (fun a _ _ hk _ d L x hx => fun ⟨S, h2, h3⟩ => hx ⟨S, h2.mono (expo_mono L hk) le_rfl, h3⟩)
    fun C hC => let ⟨c, h2, h3⟩ := hP C hC; ⟨c, h2, fun a => ⟨1, one_pos, h3 a⟩⟩
  exact ⟨c, h2, fun B w hw P hP a => let ⟨_, _, hl⟩ := h3 a; hl B w hw P hP⟩

/-- `on_far` with one exponent for all joint eigenbases and all roots. -/
theorem unif_far {i₀ : ι} {U : Set X} {η : ℕ → ℝ} (hF : ∀ C : Chains K ν, C.e.r = e.r → ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ →
      ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => C.law Δ b L {i | ¬ ∀ S, Fits lam len hgt ρ G (e.r * L) (fun k => pos (C.r L i k)) ε S →
        S.Near hgt G (fun k => pos (C.r L i k)) (η L) → (∀ s, Av C.e L (C.list L i) (S.t s) (S.c s)) → Sep S →
        ((far S hgt (fun k => pos (C.r L i k)) i₀ U (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (e.r * L : ℕ)}) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E),
      (∀ n, K.Admits (B n) (w n)) → ∀ P ∈ Shifted B (Main.turn neg b) z ν, ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧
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
  obtain ⟨c, h2, h3⟩ := unif_events hJ h0 h1 hc (β := {κ : ℝ // 0 < κ}) (G := fun c κ ε d L => {x | ¬ ∀ S,
    Fits lam len hgt ρ G (e.r * L) (fun k => pos (x.2 k)) ε S → S.Near hgt G (fun k => pos (x.2 k)) (η L) →
      (∀ s, Av d L x (S.t s) (S.c s)) → Sep S →
      ((far S hgt (fun k => pos (x.2 k)) i₀ U (Real.exp (-c * L))).ncard : ℝ) ≤ κ.1 * (e.r * L : ℕ)})
    (fun a _ _ hk hl d L x hx => fun h2 => hx fun S h3 h4 h5 h6 => (far_le S _ (expo_mono L hk)).trans
      (h2 S (fits_mono h3 hl) h4 h5 h6)) fun C hC => let ⟨c, h2, h3⟩ := hF C hC; ⟨c, h2, fun κ => h3 κ.1 κ.2⟩
  exact ⟨c, h2, fun B w hw P hP κ hκ => let ⟨ε, h4, hl⟩ := h3 ⟨κ, hκ⟩; ⟨ε, h4, hl B w hw P hP⟩⟩

end Events

/-! ### The samples of all joint eigenbases -/

section Tags
variable {I : Type*} {Ω : ℕ → Type*}

/-- The samples of the length L with a label x ∈ I.  The labels are the joint eigenbases at all lengths with their roots. -/
def Tagged (I : Type*) (Ω : ℕ → Type*) (L : ℕ) : Type _ := I × Ω L

instance (L : ℕ) : MeasurableSpace (Tagged I Ω L) := ⊤

variable [∀ L, MeasurableSpace (Ω L)]

/-- The law of the samples with the label x. -/
def tag (x : I) (P : ∀ L, Measure (Ω L)) (L : ℕ) : Measure (Tagged I Ω L) := (P L).map (Prod.mk x)

variable [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}

theorem tag_apply (x : I) (P : ∀ L, Measure (Ω L)) (L : ℕ) (s : Set (Tagged I Ω L)) : tag x P L s = P L {ω | (x, ω) ∈ s} :=
  Measure.map_apply .of_discrete MeasurableSpace.measurableSet_top

variable {X Z ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Z] [MeasurableSpace Z]
  [BorelSpace Z] [Countable ι] {lam : Measure X} {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G : Set X} {r : ℕ} {h : ℕ → ℝ}
  {n : ∀ L, Tagged I Ω L → ℕ} {w : ∀ L a, Fin (n L a) → Option (X × Z)} {Pos : ∀ L, Tagged I Ω L → ι → X → Prop} {x : I}

theorem roots_tag {N : ℕ → ℕ} {μ : Measure (X × Z)} (h : RootsTo P N (fun L ω => w L (x, ω)) μ) : RootsTo (tag x P) N w μ :=
  ⟨fun U hU ε hε => (h.lower U hU ε hε).congr fun L => (tag_apply x P L _).symm,
    fun ε hε => (h.total ε hε).congr fun L => (tag_apply x P L _).symm⟩

/-- The strings for the samples with the label x. -/
theorem Strong.untag {S : ∀ L a, Strings len X (n L a)} (H : Strong (tag x P) r lam len hgt ρ G w Pos h S) :
    Strong P r lam len hgt ρ G (fun L ω => w L (x, ω)) (fun L ω => Pos L (x, ω)) h fun L ω => S L (x, ω) :=
  ⟨⟨fun ε hε => (H.cover.dev ε hε).congr fun L => tag_apply x P L _,
      fun ε hε => (H.cover.rest ε hε).congr fun L => tag_apply x P L _,
      fun i hi f ε hε => (H.cover.cen i hi f ε hε).congr fun L => tag_apply x P L _⟩,
    H.dev.congr fun L => tag_apply x P L _, H.pos.congr fun L => tag_apply x P L _, H.sep.congr fun L => tag_apply x P L _⟩

end Tags

/-! ### Theorems 6.1 and 6.2 with exponents chosen first -/

section Line
variable {R : Regime} {K : Rules R} {J h' Δ b z ν : ℝ} {neg : Bool} {e : Boundary} (hJ : J ≠ 0) (h0 : 0 ≤ ν) (h1 : ν ≤ 1/2)
  (hc : ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) (ε : ℝ), 0 < ε →
    Tendsto (fun n => (B n).gibbs (Main.turn neg b) z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
  {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {len : ι → ℕ} {hgt : ι → ℕ → Z}

/-- The laws of `Laws` for all joint eigenbases with admitted roots, as laws of the samples with labels. -/
def AllLaws (K : Rules R) (J h' Δ : ℝ) (neg : Bool) (e : Boundary) (b z ν : ℝ) :
    Set (∀ L, Measure (Tagged (∀ n, Rooted K J h' Δ neg e n) (fun L => Spins (L-2+2)) L)) :=
  {Q | ∃ x : ∀ n, Rooted K J h' Δ neg e n, ∃ P ∈ Shifted (fun n => (x n).B) (Main.turn neg b) z ν, Q = tag x P}

/-- The boundary terms of the transformed chain for a sample with a label. -/
def bdryAt (L : ℕ) (a : Tagged (∀ n, Rooted K J h' Δ neg e n) (fun L => Spins (L-2+2)) L) : Lim.Ends :=
  bdryOf (fun n => (a.1 n).B) L a.2

/-- The roots for a sample with a label. -/
def rootsAt (L : ℕ) (a : Tagged (∀ n, Rooted K J h' Δ neg e n) (fun L => Spins (L-2+2)) L) : RootList R :=
  rootsOf (fun n => (a.1 n).w) L a.2

include hJ h0 h1 hc

theorem all_roots {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {pos : ℂ ⊕ R.E → Option (X × Z)}
    {μ : Measure (X × Z)} (hR : ∀ C : Chains K ν, C.e.r = e.r →
      RootsTo (C.law Δ b) (fun L => e.r * L) (fun L i k => pos (C.r L i k)) μ) :
    ∀ Q ∈ AllLaws K J h' Δ neg e b z ν, RootsTo Q (fun L => e.r * L) (fun L a k => pos ((rootsAt L a).2 k)) μ := by
  rintro _ ⟨x, P, hP, rfl⟩
  exact roots_tag (on_roots hJ (fun n => (x n).B) (fun n => (x n).adm) h0 h1 (hc _) hR P hP)

/-- `run_line` with exponents that do not depend on the joint eigenbases and on the roots. -/
theorem run_line_unif {ρ : ι → ℝ → ℝ} {θ : ι → ℕ → ℝ} {pos : ℂ ⊕ R.E → Option (ℝ × Z)} {a : ℂ → ℝ × Z}
    {Av : Lim.Ends → ℕ → RootList R → ι → Set ℝ}
    (H : Chart R (e.conv J neg 0) volume len hgt ρ θ ρ (halfR ((e.conv J neg 0).toEnds 0)) {0} pos a id id)
    (hD : Dn volume len ρ)
    (hR : ∀ C : Chains K ν, C.e.r = e.r →
      RootsTo (C.law Δ b) (fun L => e.r * L) (fun L i k => pos (C.r L i k)) (strP volume len hgt ρ))
    (hP : ∀ C : Chains K ν, C.e.r = e.r → ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∀ x₁ x₂ : ℝ, x₁ < x₂ → Icc x₁ x₂ ⊆ halfR ((e.conv J neg 0).toEnds 0) \ {0} → ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) →
      ∀ δ : ℝ, 0 < δ → Tendsto (fun L => C.law Δ b L {i | ¬ ∃ S,
        OnPiece volume len hgt ρ T (Ioo x₁ x₂) (e.r * L) (fun k => pos (C.r L i k)) (Real.exp (-h L)) δ S ∧
          (∀ s, S.c s ≠ 0 ∧ S.c s ∈ Av C.e L (C.list L i) (S.t s)) ∧ Sep S}) atTop (𝓝 0))
    (hF : ∀ i₀, 1 ≤ len i₀ → ∀ x₁ x₂ : ℝ, x₁ < x₂ → Icc x₁ x₂ ⊆ halfR ((e.conv J neg 0).toEnds 0) \ {0} →
      ∀ C : Chains K ν, C.e.r = e.r → ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧
        Tendsto (fun L => C.law Δ b L {i | ¬ ∀ S, Fits volume len hgt ρ (halfR ((e.conv J neg 0).toEnds 0)) (e.r * L)
            (fun k => pos (C.r L i k)) ε S →
          S.Near hgt (halfR ((e.conv J neg 0).toEnds 0)) (fun k => pos (C.r L i k)) (Real.exp (-(10 * bL (√(L:ℝ)) L))) →
          (∀ s, S.c s ≠ 0 ∧ S.c s ∈ Av C.e L (C.list L i) (S.t s)) → Sep S →
          ((far S hgt (fun k => pos (C.r L i k)) i₀ (Icc x₁ x₂) (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (e.r * L : ℕ)})
            atTop (𝓝 0)) :
    ∃ c : ι → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n)
      (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E), (∀ n, K.Admits (B n) (w n)) → ∀ P ∈ Laws B (Main.turn neg b) z ν,
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S : ∀ n i, Choice len (e.r * (B n).minority i),
        StrongStrings R P (e.conv J neg 0) w len θ ρ
          (fun n i j => Av ((e.conv J neg fun _ => (B n).M i).toEnds (n+2)) (n+2) ⟨_, w n i⟩ j) h S ∧
        FixedWith R P (e.conv J neg 0) w len θ c S ∧
        ∀ j, 1 ≤ len j → HasDensity R P (e.conv J neg 0) (occupiedBy S j) (ρ j) := by
  obtain ⟨c, h2, h3⟩ := fixed_line_family (len := len) (hgt := hgt) ((e.conv J neg 0).toEnds 0)
    (Ω := Tagged (∀ n, Rooted K J h' Δ neg e n) fun L => Spins (L-2+2)) (n := fun L a => (rootsAt L a).1)
    (A := AllLaws K J h' Δ neg e b z ν) (r := e.r) (rowNumber_pos e) (w := fun L a k => pos ((rootsAt L a).2 k))
    (all_roots hJ h0 h1 hc hR) hD (Pos := fun L a j y => y ≠ 0 ∧ y ∈ Av (bdryAt L a) L (rootsAt L a) j)
    (by
      rintro _ ⟨x, P, hP', rfl⟩ h hh hh' x₁ x₂ h12 hx T hT δ hδ
      exact (on_piece hJ (fun n => (x n).B) (fun n => (x n).adm) h0 h1 (hc _) (Av := fun d L x j y => y ≠ 0 ∧ y ∈ Av d L x j)
        (η := fun L => Real.exp (-h L)) (fun C hC => hP C hC h hh hh' x₁ x₂ h12 hx T hT δ hδ) P hP').congr
          fun L => (tag_apply x P L _).symm)
    fun i hi x₁ x₂ h12 hx => by
      obtain ⟨c, h2, h3⟩ := unif_far hJ h0 h1 hc (Av := fun d L x j y => y ≠ 0 ∧ y ∈ Av d L x j)
        (η := fun L => Real.exp (-(10 * bL (√(L:ℝ)) L))) (hF i hi x₁ x₂ h12 hx)
      refine ⟨c, h2, ?_⟩
      rintro _ ⟨x, P, hP', rfl⟩ κ hκ
      obtain ⟨ε, h4, h5⟩ := h3 _ _ (fun n => (x n).adm) P hP' κ hκ
      exact ⟨ε, h4, h5.congr fun L => (tag_apply x P L _).symm⟩
  refine ⟨fun j a₁ a₂ => c j (id '' Icc a₁ a₂) / 2, fun _ _ _ => half_pos (h2 _ _), fun B w hw P hP' h hh hh' => ?_⟩
  let x : ∀ n, Rooted K J h' Δ neg e n := fun n => ⟨B n, w n, hw n⟩
  obtain ⟨S, h4, h5⟩ := h3 _ ⟨x, _, ⟨P, hP', rfl⟩, rfl⟩ _ (shift_scale hh hh').1 (shift_scale hh hh').2
  let S' : ∀ L (i : Spins (L-2+2)), Strings len ℝ (e.r * (B (L-2)).minority i) := fun L i => S L (x, i)
  have h6 : ∀ r', r' = e.r → Strong (fun L => P (L-2)) r' volume len hgt ρ (halfR ((e.conv J neg 0).toEnds 0))
      (fun L i k => pos (w (L-2) i k)) (fun L i j x => x ≠ 0 ∧ x ∈ Av (bdryOf B L i) L (rootsOf w L i) j)
      (fun L => h L + 1) S' := by
    rintro _ rfl
    exact h4.untag
  have h7 := h6 _ (e.conv_r J neg 0)
  have h8 := H.fixed (P := P) (w := w) (S := S') (c := c) h2 fun i C hC hCG => (h5 i C hC hCG).congr fun L => tag_apply x _ L _
  exact ⟨fun n i => toChoice id (S' (n+2) i), H.strong h7 fun _ _ _ _ _ h9 => h9.2, h8, fun j hj =>
    Strong.occupied_line (P := P) (m := fun n i => e.r * (B n).minority i) (w := fun L i k => pos (w (L-2) i k)) (S := S')
      h7 hD hj fun x hx => (H.inner x hx).1⟩

/-- `run_exp` with exponents that do not depend on the joint eigenbases and on the roots. -/
theorem run_exp_unif {ρ : ι → ℝ → ℝ} {θ : ι → ℕ → ℝ} {pos : ℂ ⊕ R.E → Option (ℝ × Z)} {a : ℂ → ℝ × Z}
    {Av : Lim.Ends → ℕ → RootList R → ι → Set ℝ}
    (H : Chart R (e.conv J neg 0) volume len hgt ρ θ ρ (halfR ((e.conv J neg 0).toEnds 0)) {0} pos a id id)
    (hD : Dn volume len ρ)
    (hR : ∀ C : Chains K ν, C.e.r = e.r →
      RootsTo (C.law Δ b) (fun L => e.r * L) (fun L i k => pos (C.r L i k)) (strP volume len hgt ρ))
    (hP : ∀ x₁ x₂ : ℝ, x₁ < x₂ → Icc x₁ x₂ ⊆ halfR ((e.conv J neg 0).toEnds 0) \ {0} → ∀ C : Chains K ν, C.e.r = e.r →
      ∃ c : ℝ, 0 < c ∧ ∀ y₁ y₂ : ℝ, y₁ < y₂ → Icc y₁ y₂ ⊆ Ioo x₁ x₂ → ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) → ∀ δ : ℝ, 0 < δ →
        Tendsto (fun L => C.law Δ b L {i | ¬ ∃ S,
          OnPiece volume len hgt ρ T (Ioo y₁ y₂) (e.r * L) (fun k => pos (C.r L i k)) (Real.exp (-c * L)) δ S ∧
            (∀ s, S.c s ≠ 0 ∧ S.c s ∈ Av C.e L (C.list L i) (S.t s)) ∧ Sep S}) atTop (𝓝 0)) :
    ∃ c : ℝ → ℝ → ℝ, (∀ a₁ a₂, 0 < c a₁ a₂) ∧ ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n)
      (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E), (∀ n, K.Admits (B n) (w n)) → ∀ P ∈ Laws B (Main.turn neg b) z ν,
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S : ∀ n i, Choice len (e.r * (B n).minority i),
        StrongStrings R P (e.conv J neg 0) w len θ ρ
          (fun n i j => Av ((e.conv J neg fun _ => (B n).M i).toEnds (n+2)) (n+2) ⟨_, w n i⟩ j) h S ∧
        ExpWith R P (e.conv J neg 0) w len θ c S ∧
        ∀ j, 1 ≤ len j → HasDensity R P (e.conv J neg 0) (occupiedBy S j) (ρ j) := by
  obtain ⟨c, h2, h3⟩ := exp_line_family (len := len) (hgt := hgt) ((e.conv J neg 0).toEnds 0)
    (Ω := Tagged (∀ n, Rooted K J h' Δ neg e n) fun L => Spins (L-2+2)) (n := fun L a => (rootsAt L a).1)
    (A := AllLaws K J h' Δ neg e b z ν) (r := e.r) (rowNumber_pos e) (w := fun L a k => pos ((rootsAt L a).2 k))
    (all_roots hJ h0 h1 hc hR) hD (Pos := fun L a j y => y ≠ 0 ∧ y ∈ Av (bdryAt L a) L (rootsAt L a) j) fun x₁ x₂ h12 hx => by
      obtain ⟨c, h4, h5⟩ := unif_expPiece hJ h0 h1 hc (Av := fun d L x j y => y ≠ 0 ∧ y ∈ Av d L x j) (lam := volume)
        (β := {q : (ℝ × ℝ) × Finset ι × ℝ // q.1.1 < q.1.2 ∧ Icc q.1.1 q.1.2 ⊆ Ioo x₁ x₂ ∧ (∀ i ∈ q.2.1, 1 ≤ len i) ∧ 0 < q.2.2})
        (len := len) (hgt := hgt) (ρ := ρ) (pos := pos) (T := fun q => q.1.2.1) (U := fun q => Ioo q.1.1.1 q.1.1.2)
        (δ := fun q => q.1.2.2) fun C hC => by
          obtain ⟨c, h4, h5⟩ := hP x₁ x₂ h12 hx C hC
          exact ⟨c, h4, fun q => h5 _ _ q.2.1 q.2.2.1 _ q.2.2.2.1 _ q.2.2.2.2⟩
      refine ⟨c, h4, ?_⟩
      rintro _ ⟨x, P, hP', rfl⟩ y₁ y₂ a1 a2 T a3 δ a4
      exact (h5 _ _ (fun n => (x n).adm) P hP' ⟨((y₁, y₂), T, δ), a1, a2, a3, a4⟩).congr fun L => (tag_apply x P L _).symm
  refine ⟨fun a₁ a₂ => c (id '' Icc a₁ a₂) / 2, fun _ _ => half_pos (h2 _), fun B w hw P hP' h hh hh' => ?_⟩
  let x : ∀ n, Rooted K J h' Δ neg e n := fun n => ⟨B n, w n, hw n⟩
  obtain ⟨S, h4, h5⟩ := h3 _ ⟨x, _, ⟨P, hP', rfl⟩, rfl⟩ _ (shift_scale hh hh').1 (shift_scale hh hh').2
  let S' : ∀ L (i : Spins (L-2+2)), Strings len ℝ (e.r * (B (L-2)).minority i) := fun L i => S L (x, i)
  have h6 : ∀ r', r' = e.r → Strong (fun L => P (L-2)) r' volume len hgt ρ (halfR ((e.conv J neg 0).toEnds 0))
      (fun L i k => pos (w (L-2) i k)) (fun L i j x => x ≠ 0 ∧ x ∈ Av (bdryOf B L i) L (rootsOf w L i) j)
      (fun L => h L + 1) S' := by
    rintro _ rfl
    exact h4.untag
  have h7 := h6 _ (e.conv_r J neg 0)
  have h8 := H.exp (P := P) (w := w) (S := S') (c := c) h2 fun C hC hCG => (h5 C hC hCG).congr fun L => tag_apply x _ L _
  exact ⟨fun n i => toChoice id (S' (n+2) i), H.strong h7 fun _ _ _ _ _ h9 => h9.2, h8, fun j hj =>
    Strong.occupied_line (P := P) (m := fun n i => e.r * (B n).minority i) (w := fun L i k => pos (w (L-2) i k)) (S := S')
      h7 hD hj fun x hx => (H.inner x hx).1⟩

end Line

section Circle
variable {Δ' : ℝ} {K : Rules (trigonometric Δ')} {J h' Δ b z ν : ℝ} {neg : Bool} {e : Boundary} (hJ : J ≠ 0) (h0 : 0 ≤ ν)
  (h1 : ν ≤ 1/2) (hc : ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) (ε : ℝ), 0 < ε →
    Tendsto (fun n => (B n).gibbs (Main.turn neg b) z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
  {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {len : ι → ℕ} {hgt : ι → ℕ → Z}
include hJ h0 h1 hc

/-- `run_circle` with exponents that do not depend on the joint eigenbases and on the roots. -/
theorem run_circle_unif {ρ : ι → Circ → ℝ} {θ : ι → ℕ → ℝ} {pos : ℂ ⊕ (trigonometric Δ').E → Option (Circ × Z)}
    {a : ℂ → Circ × Z} {Av : Lim.Ends → ℕ → RootList (trigonometric Δ') → ι → Set ℝ}
    (H : Chart (trigonometric Δ') (e.conv J neg 0) volume len hgt ρ θ (fun j x => ρ j (x : Circ))
      (halfC ((e.conv J neg 0).toEnds 0)) {0, ((π:ℝ) : Circ)} pos a Regime.rep fun x => (x : Circ))
    (hD : Dn volume len ρ)
    (hR : ∀ C : Chains K ν, C.e.r = e.r →
      RootsTo (C.law Δ b) (fun L => e.r * L) (fun L i k => pos (C.r L i k)) (strP volume len hgt ρ))
    (hP : ∀ C : Chains K ν, C.e.r = e.r → ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∀ x₁ x₂ : ℝ, x₁ < x₂ → (0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π) →
      (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ ⊆ halfC ((e.conv J neg 0).toEnds 0) → ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) →
      ∀ δ : ℝ, 0 < δ → Tendsto (fun L => C.law Δ b L {i | ¬ ∃ S,
        OnPiece volume len hgt ρ T ((fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂) (e.r * L) (fun k => pos (C.r L i k))
          (Real.exp (-h L)) δ S ∧ (∀ s, InCirc (Av C.e L (C.list L i) (S.t s)) (S.c s)) ∧ Sep S}) atTop (𝓝 0))
    (hF : ∀ i₀, 1 ≤ len i₀ → ∀ x₁ x₂ : ℝ, x₁ < x₂ → (0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π) →
      (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ ⊆ halfC ((e.conv J neg 0).toEnds 0) →
      ∀ C : Chains K ν, C.e.r = e.r → ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧
        Tendsto (fun L => C.law Δ b L {i | ¬ ∀ S, Fits volume len hgt ρ (halfC ((e.conv J neg 0).toEnds 0)) (e.r * L)
            (fun k => pos (C.r L i k)) ε S →
          S.Near hgt (halfC ((e.conv J neg 0).toEnds 0)) (fun k => pos (C.r L i k)) (Real.exp (-(10 * bL (√(L:ℝ)) L))) →
          (∀ s, InCirc (Av C.e L (C.list L i) (S.t s)) (S.c s)) → Sep S →
          ((far S hgt (fun k => pos (C.r L i k)) i₀ ((fun x : ℝ => (x : Circ)) '' Icc x₁ x₂) (Real.exp (-c * L))).ncard : ℝ) ≤
            κ * (e.r * L : ℕ)}) atTop (𝓝 0)) :
    ∃ c : ι → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n)
      (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ (trigonometric Δ').E), (∀ n, K.Admits (B n) (w n)) →
      ∀ P ∈ Laws B (Main.turn neg b) z ν, ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S : ∀ n i, Choice len (e.r * (B n).minority i),
        StrongStrings (trigonometric Δ') P (e.conv J neg 0) w len θ (fun j x => ρ j (x : Circ))
          (fun n i j => Av ((e.conv J neg fun _ => (B n).M i).toEnds (n+2)) (n+2) ⟨_, w n i⟩ j) h S ∧
        FixedWith (trigonometric Δ') P (e.conv J neg 0) w len θ c S ∧
        ∀ j, 1 ≤ len j → HasDensity (trigonometric Δ') P (e.conv J neg 0) (occupiedBy S j) fun x => ρ j (x : Circ) := by
  obtain ⟨c, h2, h3⟩ := fixed_circle_family (len := len) (hgt := hgt) ((e.conv J neg 0).toEnds 0)
    (Ω := Tagged (∀ n, Rooted K J h' Δ neg e n) fun L => Spins (L-2+2)) (n := fun L a => (rootsAt L a).1)
    (A := AllLaws K J h' Δ neg e b z ν) (r := e.r) (rowNumber_pos e) (w := fun L a k => pos ((rootsAt L a).2 k))
    (all_roots hJ h0 h1 hc hR) hD (Pos := fun L a j y => InCirc (Av (bdryAt L a) L (rootsAt L a) j) y)
    (by
      rintro _ ⟨x, P, hP', rfl⟩ h hh hh' x₁ x₂ h12 hx hx' T hT δ hδ
      exact (on_piece hJ (fun n => (x n).B) (fun n => (x n).adm) h0 h1 (hc _) (Av := fun d L x j y => InCirc (Av d L x j) y)
        (η := fun L => Real.exp (-h L)) (fun C hC => hP C hC h hh hh' x₁ x₂ h12 hx hx' T hT δ hδ) P hP').congr
          fun L => (tag_apply x P L _).symm)
    fun i hi x₁ x₂ h12 hx hx' => by
      obtain ⟨c, h2, h3⟩ := unif_far hJ h0 h1 hc (Av := fun d L x j y => InCirc (Av d L x j) y)
        (η := fun L => Real.exp (-(10 * bL (√(L:ℝ)) L))) (hF i hi x₁ x₂ h12 hx hx')
      refine ⟨c, h2, ?_⟩
      rintro _ ⟨x, P, hP', rfl⟩ κ hκ
      obtain ⟨ε, h4, h5⟩ := h3 _ _ (fun n => (x n).adm) P hP' κ hκ
      exact ⟨ε, h4, h5.congr fun L => (tag_apply x P L _).symm⟩
  refine ⟨fun j a₁ a₂ => c j ((fun x : ℝ => (x : Circ)) '' Icc a₁ a₂) / 2, fun _ _ _ => half_pos (h2 _ _),
    fun B w hw P hP' h hh hh' => ?_⟩
  let x : ∀ n, Rooted K J h' Δ neg e n := fun n => ⟨B n, w n, hw n⟩
  obtain ⟨S, h4, h5⟩ := h3 _ ⟨x, _, ⟨P, hP', rfl⟩, rfl⟩ _ (shift_scale hh hh').1 (shift_scale hh hh').2
  let S' : ∀ L (i : Spins (L-2+2)), Strings len Circ (e.r * (B (L-2)).minority i) := fun L i => S L (x, i)
  have h6 : ∀ r', r' = e.r → Strong (fun L => P (L-2)) r' volume len hgt ρ (halfC ((e.conv J neg 0).toEnds 0))
      (fun L i k => pos (w (L-2) i k)) (fun L i j x => InCirc (Av (bdryOf B L i) L (rootsOf w L i) j) x)
      (fun L => h L + 1) S' := by
    rintro _ rfl
    exact h4.untag
  have h7 := h6 _ (e.conv_r J neg 0)
  have h8 := H.fixed (P := P) (w := w) (S := S') (c := c) h2 fun i C hC hCG => (h5 i C hC hCG).congr fun L => tag_apply x _ L _
  exact ⟨fun n i => toChoice Regime.rep (S' (n+2) i), H.strong h7 fun _ _ _ _ _ h9 => h9.2, h8, fun j hj =>
    Strong.occupied_circle (P := P) (m := fun n i => e.r * (B n).minority i) (w := fun L i k => pos (w (L-2) i k)) (S := S')
      h7 hD hj⟩

end Circle

#print axioms run_line_unif
#print axioms run_exp_unif
#print axioms run_circle_unif
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
