import StringsIX.SeamIXUniform
import StringsIX.SeamIXPhysical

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

open Fast
open Q.Generic.ABA.Limit (s s_I s_ne)

theorem free_exponential_tail {A : ℂ} (ha : A ≠ 0)
    (he : W.s = Q.Generic.ABA.Limit.s A)
    (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hc : ∀ j y, Good W (j+1) y →
      Tendsto (fun R => Chain.ratio (model W) z R (j+1) y b) atTop (𝓝 (Z W z b (j+1) y))) (m : ℕ) :
    Tendsto (fun r : ℝ => Z W z b (m+1) (along A r)) atTop
      (𝓝 (XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ)) :=
  free_limit (W:=W) (y:=along A) (l:=atTop) (z:=z) (b:=b) (Δ:=Δ) (angle W A m) ⟨A,he⟩ hw hΔ hc
    (eventually_good ha he (m+1)) (interaction_limit ha he hw hΔ m)

theorem free_exponential_nonzero {A : ℂ} (ha : A ≠ 0)
    (he : W.s = Q.Generic.ABA.Limit.s A)
    (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hc : ∀ j y, Good W (j+1) y →
      Tendsto (fun R => Chain.ratio (model W) z R (j+1) y b) atTop (𝓝 (Z W z b (j+1) y))) :
    Nonvanishing W z b := by
  intro m
  have hn := Z_ne_zero W z m 0
  rw [Z_atZero] at hn
  obtain ⟨r,hg,hr⟩ := ((eventually_good ha he (m+1)).and
    ((free_exponential_tail ha he hw hΔ hc m).eventually_ne hn)).exists
  exact ⟨along A r,hg,hr⟩

theorem nonzero_given_limit
    (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t)
    (hw : W.s W.η ≠ 0) (hc : ∀ j y, Good W (j+1) y →
      Tendsto (fun R => Chain.ratio (model W) z R (j+1) y b) atTop (𝓝 (Z W z b (j+1) y))) :
    Nonvanishing W z b := by
  have he := (Complex.conj_eq_iff_re.mp (real_delta W)).symm
  rcases hp with rfl|⟨t,rfl⟩|⟨t,rfl⟩
  · exact nonzero_linear hc
  · exact free_exponential_nonzero Complex.I_ne_zero s_I.symm hw he hc
  · refine free_exponential_nonzero one_ne_zero ?_ hw he hc
    funext x
    change Complex.sinh x = s 1 x
    rw [s_ne one_ne_zero,inv_one,one_mul,one_mul]

theorem all_hot
    (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t)
    (hw : W.s W.η ≠ 0) (z : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ b ∈ Set.Ioo (-ρ) ρ,
      ∃ P : Source W b, P.Z = Z W z := by
  have hW := physical_of_cases hp
  obtain ⟨ρ,hr,h⟩ := exists_window hW hw z
  refine ⟨ρ,hr,fun b hb => ?_⟩
  have hc (j : ℕ) (y : ℂ) (hy : Good W (j+1) y) := (h.point hy (in_disk hb)).2.1
  exact ⟨h.source hW hw (in_disk hb) (nonzero_given_limit hp hw hc),rfl⟩

#print axioms free_exponential_tail
#print axioms free_exponential_nonzero
#print axioms nonzero_given_limit
#print axioms all_hot
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
