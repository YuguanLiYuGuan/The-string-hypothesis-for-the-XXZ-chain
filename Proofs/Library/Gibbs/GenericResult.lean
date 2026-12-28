import AnnalsGibbs.GenericEquations

/-! Lemma 2.1. The input from the algebraic Bethe ansatz concerns
one solution of the displayed Bethe equations at a time. The choice
of the common open set, the roots and the basis is made in Lean. -/
noncomputable section
open Filter Matrix
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.Handoff

variable {X J : Type} [NormedAddCommGroup X] [Fintype J]
  {L M : ℕ} {P : Chain X L} {a d : X × ℂ → ℂ}
  {E : X → Equation J} {H : X → ℂ → Matrix (Sector L M) (Sector L M) ℂ}
  {U : Set X} {x y : X}

/-- The two sides contain all L site factors, including the factor at i. -/
def Action (P : Chain X L) (a d : X × ℂ → ℂ) (E : X → Equation J)
    (H : X → ℂ → Matrix (Sector L M) (Sector L M) ℂ) (x : X) : Prop :=
  ∀ s : Sector L M, ∀ᶠ p in 𝓝 (x,(0 : s.val → ℂ)), Complex.sinh (P.η p.1) ≠ 0 →
    (∀ i, P.side s p i a 1 = P.side s p i d (-1)) →
    (∀ i, p.2 i ≠ P.η p.1 / 2 ∧ p.2 i ≠ -(P.η p.1 / 2)) →
    vector s (P.B s p) ≠ 0 → ∃ (τ : ℂ → ℂ) (q : J → ℂ),
      (∀ u, H p.1 u *ᵥ vector s (P.B s p) = τ u • vector s (P.B s p)) ∧
      q ≠ 0 ∧ ((E p.1).withEigenvalue τ).TQ ((E p.1).eval q)

theorem Action.onShell (act : Action P a d E H x) (s : Sector L M) :
    OnShell E H s (P.equations a d s) (P.B s) x := by
  filter_upwards [act s] with p hp hn he
  exact hp hn ((P.bethe_equations s p a d).mp he.1) he.2

variable [NormedSpace ℂ X] [CompleteSpace X] [DecidableEq J]

theorem real_TQ (h : P.Conditions x) (k : P.Boundary x a d) (act : Action P a d E H x)
    (hU : IsPreconnected U) (hx : U ∈ 𝓝 x) (hy : y ∈ U)
    (hf : ∀ t ∈ U, AnalyticFactors (K := ℂ) E t)
    (ha : ∀ t ∈ U, ∀ u m n, AnalyticAt ℂ (fun z => H z u m n) t)
    {τ : ℂ → ℂ} {v : Sector L M → ℂ} (hne : v ≠ 0) (hv : ∀ u, H y u *ᵥ v = τ u • v)
    {b : ℂ} (hw : ScalarData (E y) b)
    (hadj : ∀ u, (H y (conj u - (E y).η))ᴴ = b • H y u) :
    ∃ q, ((E y).withEigenvalue τ).RealSolution q :=
  real_TQ_of_creation (Chain.betheData h k act.onShell) hU hx hy hf ha hne hv hw hadj

theorem analytic_TQ [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    (h : P.Conditions x) (k : P.Boundary x a d) (act : Action P a d E H x)
    (hU : IsPreconnected U) (hx : U ∈ 𝓝 x)
    (hf : ∀ t ∈ U, AnalyticFactors (K := ℂ) E t)
    (ha : ∀ t ∈ U, ∀ u m n, AnalyticAt ℂ (fun z => H z u m n) t)
    {s : ℝ} {p : ℝ → X} {f : ℝ → ℂ → ℂ}
    (hl : ∀ᶠ t in 𝓝 s, p t ∈ U ∧ ∃ v ≠ 0, ∀ u, H (p t) u *ᵥ v = f t u • v)
    (hp : AnalyticAt ℝ p s)
    (hev : ∀ᶠ t in 𝓝 s, ∀ u, AnalyticAt ℝ (fun z => f z u) t)
    (hw : ∀ᶠ t in 𝓝 s, ∃ b, ScalarData (E (p t)) b ∧
      ∀ u, (H (p t) (conj u - (E (p t)).η))ᴴ = b • H (p t) u) :
    ∃ (j : J) (q : ℝ → J → ℂ), ∀ᶠ t in 𝓝 s,
      AnalyticAt ℝ q t ∧ q t j = 1 ∧ ((E (p t)).withEigenvalue (f t)).RealSolution (q t) :=
  analytic_TQ_of_creation (Chain.betheData h k act.onShell) hU hx hf ha hl hp hev hw

#print axioms Action.onShell
#print axioms real_TQ
#print axioms analytic_TQ
end XXZ.AnnalsGibbs.Q.Generic.Handoff
