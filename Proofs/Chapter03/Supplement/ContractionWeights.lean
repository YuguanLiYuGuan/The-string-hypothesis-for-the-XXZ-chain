import AFJCore

set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1400000
noncomputable section
open Filter Matrix Real
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace XXZ.AnnalsGibbs.Product.QuotientEstimate
open ScalarQuotient Gibbs Gibbs.Bond PassNorm
open Step61.Site.Fusion Step61.Site.Fusion.Spin.MetricForm.Line

variable {X Z : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Z] [CompactSpace Z]
  {M : ℕ} {a x y : X → ℝ} {b z Δ : Z → ℝ}

theorem sinh {ph : Bool} (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) ph (a t) (y t)) (hne : ∀ t, x t ≠ 0)
    (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ) :
    Estimates (fun t u => ScalarQuotient.maximum (S b z Δ u) M
      (anisotropy (a t)) (point (M+1) ph (a t) (x t) (y t))) := by
  refine trig (M:=M) (η:=fun t => anisotropy (a t)) (v:=fun t => point (M+1) ph (a t) (x t) (y t)) hb hz hΔ ?_
  intro s
  obtain ⟨H,hH⟩ := Admissible.local_U ha hx hy h hne s
  obtain ⟨B,γ,hB,hγ,hg⟩ := ScalarQuotient.local_meanSq ha hx hy h hne s
  refine ⟨max (2*H) B,γ,hB.trans_le (le_max_right _ _),hγ,?_⟩
  filter_upwards [hH,hg] with t ht h'
  have hW := ScalarQuotient.bounded_from_entry (ScalarQuotient.uniform_entry ht)
  exact ⟨fun r a n i j => (hW r a n i j).trans (le_max_left _ _),
    fun d p i j => (h' d p i j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)⟩

#print axioms sinh

theorem sine (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ t, |y t| < a t) (hne : ∀ t, Real.sin (x t / 2) ≠ 0)
    (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ) :
    Estimates (fun t u => ScalarQuotient.maximum (S b z Δ u) M
      ((a t:ℂ)) (Sine.pt (M+1) (a t) (x t) (y t))) := by
  refine trig (M:=M) (η:=fun t => (a t:ℂ)) (v:=fun t => Sine.pt (M+1) (a t) (x t) (y t)) hb hz hΔ ?_
  intro s
  obtain ⟨H,hH⟩ := Sine.local_bound (M:=M) ha hx hy h hne s
  obtain ⟨B,γ,hB,hγ,hg⟩ := Sine.local_sq (Nat.succ_pos M) ha hx hy h hne s
  refine ⟨max (2*H) B,γ,hB.trans_le (le_max_right _ _),hγ,?_⟩
  filter_upwards [hH,hg] with t ht h'
  have hW := ScalarQuotient.bounded_from_entry (ScalarQuotient.uniform_entry ht)
  exact ⟨fun r a n i j => (hW r a n i j).trans (le_max_left _ _),
    fun d p i j => (h' d p i j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)⟩

#print axioms sine

theorem rational  (hx : Continuous x) (hy : Continuous y)
    (h : ∀ t, |y t| < 1) (hne : ∀ t, x t ≠ 0)
    (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ) :
    Estimates (fun t u => Rational.maximum (S b z Δ u) M
      (Complex.I) (Rational.pt (M+1) (x t) (y t))) := by
  refine linear (M:=M) (η:=fun t => Complex.I) (v:=fun t => Rational.pt (M+1) (x t) (y t)) hb hz hΔ ?_
  intro s
  obtain ⟨H,hH⟩ := Rational.from_metric (M:=M) hx hy h hne s
  obtain ⟨B,γ,hB,hγ,hg⟩ := Rational.local_sq (Nat.succ_pos M) hx hy h hne s
  refine ⟨max (2*H) B,γ,hB.trans_le (le_max_right _ _),hγ,?_⟩
  filter_upwards [hH,hg] with t ht h'
  have hW := Rational.bounded_from_entry (Rational.uniform_entry ht)
  exact ⟨fun r a n i j => (hW r a n i j).trans (le_max_left _ _),
    fun d p i j => (h' d p i j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)⟩

#print axioms rational
end XXZ.AnnalsGibbs.Product.QuotientEstimate
end
