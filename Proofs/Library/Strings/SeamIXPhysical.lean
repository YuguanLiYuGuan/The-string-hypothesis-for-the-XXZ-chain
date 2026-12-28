import StringsIX.SeamIXResult
import StringsIX.EndIXResult

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

variable {R m d : ℕ} {W : Q.Weights} {b z Δ : ℝ} {y : ℂ}

open Metric

namespace Seam
variable {α : Fin d → ℂ} {A B U V : JointOp d} {r s : ℝ}

open Q.Generic.ABA.Limit (s s_I s_ne)

/-- Nontriviality in y at every real temperature in the three physical families.
The estimate on finite intervals remains explicit. -/
theorem real_nonzero
    (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t)
    (hw : W.s W.η ≠ 0) (hc : BergamaschiChen (linkTemperature b z (W.c W.η).re)) :
    Nonvanishing W z b := by
  have he := (Complex.conj_eq_iff_re.mp (real_delta W)).symm
  rcases hp with rfl|⟨t,rfl⟩|⟨t,rfl⟩
  · exact (rat_real (b:=b) (z:=z) (by simpa [Q.rational] using hc)).1
  · exact exponential_nonzero Complex.I_ne_zero s_I.symm hw he hc
  · refine exponential_nonzero one_ne_zero ?_ hw he hc
    funext x
    change Complex.sinh x = s 1 x
    rw [s_ne one_ne_zero,inv_one,one_mul,one_mul]

theorem physical_of_cases
    (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t) :
    Physical W := by
  rcases hp with rfl|⟨t,rfl⟩|⟨t,rfl⟩
  · exact Physical.linear
  · exact Physical.sin t
  · exact Physical.sinh t

theorem source_real
    (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t)
    (hw : W.s W.η ≠ 0) (hc : BergamaschiChen (linkTemperature b z (W.c W.η).re))
    (ha : ∀ m y, Good W (m+1) y → DifferentiableAt ℝ (fun t => Z W z t (m+1) y) b)
    (hd : ∀ m y, Good W (m+1) y →
      AnalyticAt ℂ (fun a => deriv (fun t => Z W z t (m+1) a) b) y) :
    ∃ P : Source W b, P.Z = Z W z :=
  ⟨source_of_continuation (physical_of_cases hp) hw hc ha hd (real_nonzero hp hw hc),rfl⟩

theorem all_small
    (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t)
    (hw : W.s W.η ≠ 0) (z : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ b ∈ Set.Ioo (-ρ) ρ,
      BergamaschiChen (linkTemperature b z (W.c W.η).re) →
        ∃ P : Source W b, P.Z = Z W z := by
  have hW := physical_of_cases hp
  obtain ⟨ρ,hr,h⟩ := exists_window hW hw z
  refine ⟨ρ,hr,fun b hb hc => ?_⟩
  exact ⟨h.source hW hw (in_disk hb) (real_nonzero hp hw hc),rfl⟩

#print axioms real_nonzero
#print axioms source_real
#print axioms all_small
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
