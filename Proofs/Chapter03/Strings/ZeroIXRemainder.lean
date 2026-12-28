import StringsIX.ZeroIXPhysical
import StringsIX.ZeroIXTail
import StringsIX.ZeroIXBranch

noncomputable section
namespace XXZ.StringsIX.FiniteDifference
open Finset Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000
variable {I : Type} [DecidableEq I] {i : I} {A B : Finset I}
  {F : Finset I → ℂ} {N : I → Finset I}

open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond Matrix XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
variable {R : ℕ} {A₁ A₂ : Product.Physical R} {S : Finset (Fin R)}

open Bethe XXZ.AnnalsGibbs.Distinct.ColumnTrace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
variable {W : Q.Weights} {Δ : ℝ}

theorem scaled (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (z : ℝ) (hR : 2 ≤ R) (x : ℝ) :
    partition R z Δ x univ = Cumulant.moment W z R ((scale Δ)⁻¹*x) := by
  have he : (scale Δ)⁻¹ • (ordinaryJ W : Product.Physical R) =
      (((scale Δ)⁻¹:ℝ):ℂ) • ordinaryJ W := by
    ext i j
    simp [Complex.real_smul]
  simp only [partition,evaluate,expected,part,unitTerm_sum hW hw hΔ hR,
    he,Cumulant.moment,evolution,smul_smul,Complex.ofReal_mul,mul_comm (x:ℂ),
    Matrix.trace,Matrix.diag_apply,diagonal_mul]

theorem physical (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) : UniformRemainder (echo W z) := by
  refine remainder_of_scaled hW hw hΔ z (scale_pos Δ) (half_pos radius_pos) ?_
  intro L hL
  obtain ⟨g,hg₀,hg,hx⟩ := analytic_log L z Δ
  let f (x : ℝ) := echo W z L ((scale Δ)⁻¹*x)
  have hf : AnalyticOnNhd ℝ f Set.univ := by
    intro x _
    have he : AnalyticAt ℝ (fun t : ℝ => (scale Δ)⁻¹*t) x :=
      analyticAt_const.mul analyticAt_id
    exact (echo_analytic hW hw hΔ z (R:=L) (by omega) _ (Set.mem_univ _)).comp he
  refine truncation radius_pos hg (fun w hw => (hx w hw).2)
    (real_log radius_pos hf hg hg₀ ?_)
  intro x hi
  rw [(hx x (by simpa only [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hi)).1,
      scaled hW hw hΔ z (by omega)]
  rfl

#print axioms physical
end XXZ.StringsIX.FiniteDifference
end
