import StringsIX.ImpJets
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform estimates for all fixed mixed coefficients of projected
trace factors. A common ball and the first derivative estimate in
Schwarz's lemma suffice, in any complex normed parameter space. -/
noncomputable section
namespace XXZ.StringsIX.Projected
open AnnalsGibbs.Distinct.ColumnTrace Jets Filter Metric Complex
open scoped Topology
set_option maxHeartbeats 450000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [LinearOrder ι]

def Controlled (f : ℕ → E → ℂ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ M : ℝ, 0 < M ∧
    ∀ᶠ n in atTop, ∀ x ∈ ball (0:E) R, AnalyticAt ℂ (f n) x ∧ ‖f n x‖ ≤ M

variable {f : ℕ → E → ℂ}

theorem Controlled.directional (h : Controlled f) (v : E) :
    Controlled (fun n => partialAt v (f n)) := by
  obtain ⟨R,hR,M,hM,h⟩ := h
  refine ⟨R/2,by positivity,(M+M)/(R/2) * ‖v‖ + 1,by positivity,?_⟩
  filter_upwards [h] with n hn
  intro x hx
  have hsub : ball x (R/2) ⊆ ball (0:E) R := by
    intro y hy
    rw [mem_ball] at hx hy ⊢
    linarith [dist_triangle y x (0:E)]
  have hx' := hn x (hsub (mem_ball_self (by positivity)))
  refine ⟨partial_analytic hx'.1 v,?_⟩
  have hd : DifferentiableOn ℂ (f n) (ball x (R/2)) :=
    fun y hy => (hn y (hsub hy)).1.differentiableAt.differentiableWithinAt
  have hu : Set.MapsTo (f n) (ball x (R/2)) (closedBall (f n x) (M+M)) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hn y (hsub hy)).2 hx'.2)
  have hb := norm_fderiv_le_div_of_mapsTo_ball hd hu (by positivity)
  exact ((ContinuousLinearMap.le_of_opNorm_le _ hb) v).trans (by linarith)

theorem Controlled.jet (h : Controlled f) (e : ι → E) (S : Finset ι) :
    Controlled (fun n => mixed e S (f n)) := by
  induction S using Finset.induction_on_min with
  | empty => simpa only [Jets.empty] using h
  | insert i S hi ih =>
    simp only [insert_min e hi]
    exact ih.directional (e i)

theorem Controlled.small (h : Controlled f) (e : ι → E) (S : Finset ι) :
    Tendsto (fun n : ℕ => mixed e S (f n) 0 / (n:ℂ)) atTop (𝓝 0) := by
  obtain ⟨R,hR,M,_,h⟩ := h.jet e S
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)) :
      Tendsto (fun n : ℕ => M / (n:ℝ)) atTop (𝓝 0))
  filter_upwards [h] with n hn
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (hn 0 (mem_ball_self hR)).2 (by positivity)

#print axioms Controlled.directional
#print axioms Controlled.jet
#print axioms Controlled.small
end XXZ.StringsIX.Projected
end
