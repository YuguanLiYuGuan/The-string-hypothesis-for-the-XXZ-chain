import StringsIX.TrIXAnalytic
import StringsIX.TrIXFactor
import StringsIX.TipIXPaper
import StringsIX.TipIXRows

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {ι : Bool}
open SeriesEnd

/-- For open XXZ the two real estimates in BC imply the end expectation
hypothesis on complex temperature discs. This does not require a
complex-temperature clustering theorem, nor a transfer operator input. -/
theorem ends (h : ∀ t : ℝ, BergamaschiChen (linkTemperature t z Δ)) :
    FreeAnalytic z Δ := by
  intro b
  obtain ⟨ε,d,C,he⟩ := links (h b)
  obtain ⟨r,hr,hr',hl⟩ := he.lower
  let K := base d (cost C d)
  refine ⟨ε*r,K*K,mul_pos he.small hr,mul_self_nonneg K,?_⟩
  intro k P Q hp hq
  exact factor_disk h hp.side hq.side (he.side hr' hl hp) (he.side hr' hl hq)

open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
variable {W : Q.Weights}

/-- Lemma 6.3. Physical insertions and all real temperatures, from the
two finite-chain estimates only. -/
theorem insertion
    (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t)
    (hw : W.s W.η ≠ 0)
    (h : ∀ t : ℝ, BergamaschiChen (linkTemperature t z (W.c W.η).re)) (b : ℝ) :
    Insertion (Seam.physical_of_cases hp) hw b z := by
  have hW := Seam.physical_of_cases hp
  have hΔ := (Complex.conj_eq_iff_re.mp (real_delta W)).symm
  have ha := ends h
  exact ⟨Seam.nonzero_given_limit hp hw (fun _ _ hy => (ha.regular hW hw hΔ hy b).2),
    fun m => ⟨ha.spectral hW hw hΔ b m,fun a hy =>
      ⟨(ha.regular hW hw hΔ hy b).1,fun _ => thermal_series hW hw z hy⟩⟩⟩

#print axioms ends
#print axioms insertion
end XXZ.StringsIX.TraceLimit
end
