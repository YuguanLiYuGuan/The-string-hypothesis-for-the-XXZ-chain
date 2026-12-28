import AFRUCompare
import Bridge.StepsLocalBounds
import UniformRefresh

/-! 03_gibbs.tex Proposition 3.3. The support condition uses commutation
with the matrix units at the other sites. Neither observable needs to
commute with particle number. The bound allows arbitrary support lengths. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1300000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp


open Step61.Site.Fusion.Spin.Pass Product Gibbs.Centered Clu

/-- The first argument of Supp is a set of sites, numbered from zero.
Both orders of a pair separated by m sites give the same covariance. -/
theorem covariance_uniform (R : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ b z Δ : ℝ, |b| ≤ R → |z| ≤ R → |Δ| ≤ R →
      ∀ L p m : ℕ, p + m ≤ L → ∀ X Y : Physical L,
      Supp {i | i < p} X → Supp {i | p + m ≤ i} Y →
      ‖cov (freeExponent b z Δ L) X Y‖ ≤ C * ‖X‖ * ‖Y‖ * Real.exp (-c*m) ∧
      ‖cov (freeExponent b z Δ L) Y X‖ ≤ C * ‖Y‖ * ‖X‖ * Real.exp (-c*m) := by
  obtain ⟨ρ,D,hρ,hρ1,hD,H⟩ := clustering (add_nonneg (abs_nonneg R) (pairBound_nonneg R R))
  have hr : 0 < ρ := by linarith
  let c := -Real.log ρ
  refine ⟨6*D,c,by positivity,neg_pos.mpr (Real.log_neg hr hρ1),?_⟩
  intro b z Δ hb hz hΔ L p m hpm X Y hX hY
  have hJ : size b z Δ ≤ |R| + pairBound R R :=
    add_le_add (hz.trans (le_abs_self _)) (pairBound_mono hb hΔ)
  have h := H L _ (free_links b z Δ hJ L) p m hpm X Y hX hY
  have he : ρ^m = Real.exp (-c*m) := by
    unfold c
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr]
  rw [free_ham,he] at h
  have hrev : cov (freeExponent b z Δ L) Y X = cov (freeExponent b z Δ L) X Y := by
    unfold cov
    rw [← (comm_of_sep p hX (hY.right (Nat.le_add_right p m))).eq,mul_comm (mean _ Y)]
  rw [hrev]
  constructor <;> exact h.trans_eq (by ring)

/-- The norm bound for the average over all locations, for both orientations
of the maximally mixed block, uniform on any compact parameter family. -/
theorem refresh_uniform {T : Type} [TopologicalSpace T] [CompactSpace T]
    {b z Δ : T → ℝ} (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t n, d ≤ n → ∀ r,
      Original.refreshError (b t) (z t) (Δ t) r d n ≤ C / Real.sqrt ((n-d+1 : ℕ):ℝ) := by
  obtain ⟨C,hC,h⟩ := Original.gibbs_refresh_uniform hb hz hΔ d
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,fun t n hn r => ?_⟩
  rw [← Real.sqrt_div hC.le]
  exact Real.le_sqrt_of_sq_le (h t n hn r)

#print axioms covariance_uniform
#print axioms refresh_uniform
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
