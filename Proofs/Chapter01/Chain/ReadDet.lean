import ReadDetCount
import AnnalsGibbs.ClaudeTBAAsgP

/-!
Theorem A(ii) and Theorem 6.1. For a fixed law and a fixed h, choose a
deterministic bound on the omissions. Keep the original strings on success
and use the empty choice otherwise. The old exponents, tests of the centre
measures and counts of occupied positions all refer to this one choice.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main

/-- The count used by `StringsCover.rest`. On an open chain the reflected
images are excluded. Dividing lines and losses of degree are not excluded. -/
def omissions (R : Regime) (e : Bdry) {m : ℕ} (w : Fin m → ℂ ⊕ R.E)
    {ι : Type*} {u : ι → ℕ} (S : Choice u m) : ℕ :=
  {i | (∀ s k, S.mem s k ≠ i) ∧ ¬ ∃ x, w i = .inl x ∧ e.r = 2 ∧ R.Phys e (-x)}.ncard

/-- For the same S as in the centre tests of `StrongStrings.cover.cen`,
the maximum deviation bound holds for every selected string. On success
there are at most ε_L L omissions, with L = n + 2. On failure S is empty. -/
structure DeterministicStrings (R : Regime) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (e : Bdry) {m : ∀ n, Ω n → ℕ} (w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E)
    {ι : Type*} (u : ι → ℕ) (θ : ι → ℕ → ℝ) (ρ : ι → ℝ → ℝ) (A : ∀ n, Ω n → ι → Set ℝ)
    (h : ℕ → ℝ) (S : ∀ n ω, Choice u (m n ω)) : Prop extends StrongStrings R P e w u θ ρ A h S where
  precision : ∀ n ω s, (S n ω).cen s ∈ R.centres e ∧
    (S n ω).cen s ∈ A n ω ((S n ω).typ s) ∧
    (∀ k, ∃ x, w n ω ((S n ω).mem s k) = .inl x ∧ R.Phys e x) ∧
    R.Tight θ (w n ω) (S n ω) (Real.exp (-h (n+2))) s
  distinct : ∀ n ω s s', (S n ω).typ s = (S n ω).typ s' → (S n ω).cen s = (S n ω).cen s' → s = s'
  threshold : ∃ ε : ℕ → ℝ, (∀ L, 0 < ε L) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∃ good : ∀ n, Ω n → Prop, Tendsto (fun n => P n {ω | ¬ good n ω}) atTop (𝓝 0) ∧
      (∀ n ω, good n ω →
        (m n ω : ℝ) / e.r ≤ (∑ s, (u ((S n ω).typ s) : ℝ)) + ε (n+2) * (n+2 : ℕ) ∧
        (omissions R e (w n ω) (S n ω) : ℝ) ≤ ε (n+2) * (n+2 : ℕ)) ∧
      ∀ n ω, ¬ good n ω → (S n ω).num = 0

section Events
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}

private theorem transfer {G : ∀ n, Ω n → Prop} {B C : ∀ n, Set (Ω n)}
    (hG : Tendsto (fun n => P n {ω | ¬ G n ω}) atTop (𝓝 0))
    (hB : Tendsto (fun n => P n (B n)) atTop (𝓝 0))
    (h : ∀ n ω, G n ω → ω ∈ C n → ω ∈ B n) :
    Tendsto (fun n => P n (C n)) atTop (𝓝 0) := by
  have hu := hG.add hB
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  exact or_iff_not_imp_left.mpr fun hn => h n ω (not_not.mp hn) hω

private theorem together {G H : ∀ n, Ω n → Prop}
    (hG : Tendsto (fun n => P n {ω | ¬ G n ω}) atTop (𝓝 0))
    (hH : Tendsto (fun n => P n {ω | ¬ H n ω}) atTop (𝓝 0)) :
    Tendsto (fun n => P n {ω | ¬ (G n ω ∧ H n ω)}) atTop (𝓝 0) :=
  transfer hG hH fun _ _ hg hn hh => hn ⟨hg, hh⟩

end Events

section Choice
variable {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {e : Bdry} {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E}
  {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {ρ : ι → ℝ → ℝ} {A : ∀ n, Ω n → ι → Set ℝ}
  {h : ℕ → ℝ} {S T : ∀ n ω, Choice u (m n ω)}

private theorem keepStrong (hs : StrongStrings R P e w u θ ρ A h S)
    (he : Tendsto (fun n => P n {ω | ¬ T n ω = S n ω}) atTop (𝓝 0)) :
    StrongStrings R P e w u θ ρ A h T := by
  refine ⟨⟨fun ε hε => transfer he (hs.cover.dev ε hε) ?_,
    fun ε hε => transfer he (hs.cover.rest ε hε) ?_,
    fun j hj g hg hb hp ε hε => transfer he (hs.cover.cen j hj g hg hb hp ε hε) ?_⟩,
    transfer he hs.dev ?_, transfer he hs.pos ?_, transfer he hs.sep ?_⟩
  all_goals
    intro n ω heq
    simp only [mem_ofPred_eq]
    rw [heq]
    exact id

theorem keepFixedWith {c : ι → ℝ → ℝ → ℝ} (hs : FixedWith R P e w u θ c S)
    (he : Tendsto (fun n => P n {ω | ¬ T n ω = S n ω}) atTop (𝓝 0)) :
    FixedWith R P e w u θ c T := by
  intro j hj a b hab
  refine transfer he (hs j hj a b hab) ?_
  intro n ω heq
  simp only [mem_ofPred_eq]
  rw [heq]
  exact id

theorem keepExpWith {c : ℝ → ℝ → ℝ} (hs : ExpWith R P e w u θ c S)
    (he : Tendsto (fun n => P n {ω | ¬ T n ω = S n ω}) atTop (𝓝 0)) :
    ExpWith R P e w u θ c T := by
  intro a b hab
  refine transfer he (hs a b hab) ?_
  intro n ω heq
  simp only [mem_ofPred_eq]
  rw [heq]
  exact id

theorem keepOccupied {j : ι} {f : ℝ → ℝ} (hs : HasDensity R P e (occupiedBy S j) f)
    (he : Tendsto (fun n => P n {ω | ¬ T n ω = S n ω}) atTop (𝓝 0)) :
    HasDensity R P e (occupiedBy T j) f := by
  intro a b hle hab ε hε
  refine transfer he (hs a b hle hab ε hε) ?_
  intro n ω heq
  simp only [mem_ofPred_eq, occupiedBy]
  rw [heq]
  exact id

/-- The threshold depends only on the law, h and the original selection rule.
It is chosen before sampling. No change is made on the joint success event. -/
theorem StrongStrings.deterministic (hs : StrongStrings R P e w u θ ρ A h S)
    {ν : ℝ} (D : R.InnerData e u ρ ν) (hN : Regime.RootNumber P e m ν) :
    ∃ T : ∀ n ω, Choice u (m n ω), DeterministicStrings R P e w u θ ρ A h T ∧
      Tendsto (fun n => P n {ω | ¬ T n ω = S n ω}) atTop (𝓝 0) := by
  classical
  have joint : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => P n {ω | ¬
      (((m n ω : ℝ) / e.r ≤ (∑ s, (u ((S n ω).typ s) : ℝ)) + δ * (n+2 : ℕ)) ∧
       ¬ (δ ≤ (omissions R e (w n ω) (S n ω) : ℝ) / (n+2 : ℕ)))}) atTop (𝓝 0) := by
    intro δ hδ
    refine together (physical_count D hN hs.cover δ hδ) ?_
    simp only [not_not]
    exact hs.cover.rest δ hδ
  obtain ⟨κ, hκ, hδ⟩ := Asg.diagonal fun k : ℕ => joint (1 / ((k : ℝ) + 1)) (by positivity)
  let ε : ℕ → ℝ := fun L => 1 / ((κ (L - 2) : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 2).1 (tendsto_one_div_add_atTop_nhds_zero_nat.comp hκ)
  let good : ∀ n, Ω n → Prop := fun n ω =>
    (((m n ω : ℝ) / e.r ≤ (∑ s, (u ((S n ω).typ s) : ℝ)) + ε (n+2) * (n+2 : ℕ)) ∧
      ¬ (ε (n+2) ≤ (omissions R e (w n ω) (S n ω) : ℝ) / (n+2 : ℕ))) ∧
    (∀ s, (S n ω).cen s ∈ R.centres e ∧ ∀ k, ∃ x, w n ω ((S n ω).mem s k) = .inl x ∧
        R.Phys e x ∧ ∃ l : ℤ, ‖x - ((S n ω).cen s + (θ ((S n ω).typ s) (k+1) : ℂ) * Complex.I) - l * R.p‖ ≤ 1) ∧
    (∀ s, R.Tight θ (w n ω) (S n ω) (Real.exp (-h (n+2))) s) ∧
    (∀ s, (S n ω).cen s ∈ A n ω ((S n ω).typ s)) ∧
    (∀ s s', (S n ω).typ s = (S n ω).typ s' → (S n ω).cen s = (S n ω).cen s' → s = s')
  have hg : Tendsto (fun n => P n {ω | ¬ good n ω}) atTop (𝓝 0) :=
    together hδ (together (hs.cover.dev 1 one_pos) (together hs.dev (together hs.pos hs.sep)))
  let T : ∀ n ω, Choice u (m n ω) := fun n ω => if good n ω then S n ω else (S n ω).sub ∅
  have yes : ∀ n ω, good n ω → T n ω = S n ω := fun _ _ hω => ite_eq_left hω
  have no : ∀ n ω, ¬ good n ω → (T n ω).num = 0 := by
    intro n ω hω
    simp only [T, ite_eq_right hω, Choice.sub, Finset.card_empty]
  have he : Tendsto (fun n => P n {ω | ¬ T n ω = S n ω}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le)
      fun n => measure_mono fun ω hn hω => hn (yes n ω hω)
  refine ⟨T, ⟨keepStrong hs he, ?_, ?_, ε, fun L => by positivity, hε, good, hg, ?_, no⟩, he⟩
  · intro n ω
    by_cases hω : good n ω
    · rw [yes n ω hω]
      intro s
      refine ⟨(hω.2.1 s).1, hω.2.2.2.1 s, ?_, hω.2.2.1 s⟩
      intro k
      obtain ⟨x, hx, hp, _⟩ := (hω.2.1 s).2 k
      exact ⟨x, hx, hp⟩
    · intro s
      exact (Nat.not_lt_zero _ (s.isLt.trans_le (no n ω hω).le)).elim
  · intro n ω
    by_cases hω : good n ω
    · rw [yes n ω hω]
      exact hω.2.2.2.2
    · intro s
      exact (Nat.not_lt_zero _ (s.isLt.trans_le (no n ω hω).le)).elim
  · intro n ω hω
    rw [yes n ω hω]
    exact ⟨hω.1.1, ((div_lt_iff₀ (by positivity : (0 : ℝ) < (n+2 : ℕ))).mp (lt_of_not_ge hω.1.2)).le⟩

end Choice

/-- At finite length we can record the assignment, including its root count,
as a measurable map for any measurable structure on the target. -/
theorem measurable_choice {ι : Type*} {u : ι → ℕ} {L : ℕ} {m : Spins L → ℕ}
    (S : ∀ ω, Choice u (m ω)) [MeasurableSpace (Σ a, Choice u a)] :
    Measurable (fun ω => (⟨m ω, S ω⟩ : Σ a, Choice u a)) :=
  measurable_of_finite _

#print axioms StrongStrings.deterministic
#print axioms keepFixedWith
#print axioms keepExpWith
#print axioms keepOccupied
#print axioms measurable_choice

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
