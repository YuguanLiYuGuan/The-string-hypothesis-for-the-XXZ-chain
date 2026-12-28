import AnnalsGibbs.OVIIIMatrix
import AnnalsGibbs.StripVII
import AnnalsGibbs.FuseVIIWidth

/-! The hierarchy required in the Gibbs estimates now follows from
the two physical passes, with no additional matrix hypotheses. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA.Energy Filter
open Step61.Site.Fusion.Spin.MetricForm.Line Product.PassNorm
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 650000

variable (e : Ends) {M L : ℕ} {v : ℂ} {x : State L} {τ : ℂ → ℂ}

variable {T : Type} [TopologicalSpace T] [CompactSpace T] {b : Bool} {r y : T → ℝ}
  {U : Set ℂ} {w : U → T} {m : ℕ → ℕ}


theorem matrix_action (hv : v.re ≠ 0) (hx : e.Eigen L x τ) :
    op (e.pMatrix L M v) x = e.P L (M+2) τ v • x :=
  e.p_eigen hv hx (fun i _ k _ => e.full_step hv L i k)

omit [TopologicalSpace T] [CompactSpace T] in
theorem strip_fusion (hne : ∀ t, r t ≠ 0) (hv : ∀ z : U, e.strip M b r y (w z) = z) :
    ∀ᶠ L in atTop, ∀ z ∈ U, e.SymmetricFusion L (M+2) z := by
  apply Eventually.of_forall
  intro L z hz
  have hn := e.strip_ne M b y hne (w ⟨z,hz⟩)
  rw [hv] at hn
  exact e.all_fusion hn _ _

theorem open_control (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hα : 0 ≤ e.α) (hr : Continuous r) (hy : Continuous y)
    {δ : ℝ}
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (phase b) * Real.sin (k*e.α) * Real.sin (((M+2-k:ℕ):ℝ)*e.α))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*e.α-j*Real.pi|)
    (hyδ : ∀ t, |y t| < δ) (hne : ∀ t, r t ≠ 0)
    (ho : IsOpen U) (hw : Continuous w) (hv : ∀ z : U, e.strip M b r y (w z) = z) :
    (∃ K : ℝ, ∀ t L, ‖e.pMatrix L M (e.strip M b r y t)‖ ≤ K) ∧
      ∃ B : Bases m, ∃ τ : Values m, e.Realization U M B τ ∧ ∃ γ : ℝ,
        Control (e.prob coupling B) (fun L i z => e.P L (M+2) (τ L i) z - 1) U γ := by
  exact e.on_strip coupling hm hint hα hr hy hp hd hyδ hne ho hw hv (e.strip_fusion hne hv)

theorem open_last {q : ℕ} (hp : (M+2:ℝ)*e.α = q*Real.pi)
    (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hη : Complex.sinh e.η ≠ 0) (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b e.α (y t)) (hne : ∀ t, r t ≠ 0)
    (ho : IsOpen U) (hw : Continuous w) (hv : ∀ z : U, e.strip M b r y (w z) = z) :
    (∃ K : ℝ, ∀ t L, ‖e.pMatrix L M (e.strip M b r y t)‖ ≤ K) ∧
      ∃ B : Bases m, ∃ τ : Values m, e.Realization U M B τ ∧ ∃ γ : ℝ,
        Control (e.prob coupling B) (fun L i => e.X L M (τ L i)) U γ ∧
        Control (e.prob coupling B) (fun L i z => e.P L (M+2) (τ L i) z - 1) U γ := by
  exact e.terminal hp coupling hm hint hη hr hy h hne ho hw hv (e.strip_fusion hne hv)

#print axioms matrix_action
#print axioms strip_fusion
#print axioms open_control
#print axioms open_last

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
