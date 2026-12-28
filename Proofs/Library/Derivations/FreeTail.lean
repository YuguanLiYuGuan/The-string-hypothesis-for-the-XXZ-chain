import AFOFreeDisk

set_option autoImplicit false
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Pressure
open Finset Matrix Metric Filter
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 800000
variable {L : ℕ} {Δ : ℝ}

theorem open_tail (z Δ : ℝ) : Tail (openPressure z Δ) := by
  let r := min (width Δ) (1 / (1+|Δ|))
  have hr : 0 < r := lt_min (width_pos Δ) (by positivity)
  have h : UniformRemainder (openMoment z Δ) := by
    refine ⟨r/2, half_pos hr, ?_⟩
    intro x hx N L hn hl
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
    obtain ⟨g,hg,hb,he⟩ := open_branch z Δ m hr (min_le_left _ _)
    have ht : Truncates (openMoment z Δ (m+1)) (r/2) (m+1) := by
      apply truncation hr (hg.add (differentiable_id.mul_const (Δ:ℂ)).differentiableOn) _ he
      intro w hw
      have hw' := (lt_div_iff₀ (by positivity : (0:ℝ) < 1+|Δ|)).mp
        ((mem_ball_zero_iff.mp hw).trans_le (le_of_eq_of_le rfl (min_le_right _ _)))
      simp only [Pi.add_apply, id_eq]
      rw [Nat.cast_add, Nat.cast_one]
      apply (norm_add_le _ _).trans
      refine add_le_add (hb _ hw) ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_nonneg w]
    exact ht _ hx _ hn
  apply tail_of_remainder h
  filter_upwards [eventually_ge_atTop 1] with L hL
  refine ⟨(Real.log (spinSum z ^ L):ℂ)/L, ?_⟩
  funext y
  have h0 : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold openPressure openMoment
  push_cast
  field_simp
  ring

theorem of_jet_limit {F : ℕ → ℝ → ℂ} {a : ℕ → ℂ} {p : ℝ → ℂ}
    (hj : ∀ k, Tendsto (fun L => values (F L) k) atTop (𝓝 (a k)))
    (ht : ∀ x, Tendsto (fun L => F L x) atTop (𝓝 (p x))) (he : Tail F) :
    HasFPowerSeriesAt p (series a) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [he] with x hx
  obtain ⟨C,q,hq,hq',hh⟩ := hx
  simp only [zero_add,series_coeff]
  apply hasSum_of_tail (C:=C) hq hq'
  filter_upwards [hh] with N hN
  change ‖p x - polynomial a N x‖ ≤ _
  have hN' : Tendsto (fun L => polynomial (values (F L)) N x) atTop
      (𝓝 (polynomial a N x)) := by
    unfold polynomial
    exact tendsto_finsetSum _ fun k _ => ((hj k).div_const _).const_smul _
  exact le_of_tendsto ((ht x).sub hN').norm hN

#print axioms open_tail
#print axioms of_jet_limit
end XXZ.StringsIX.FiniteDifference.Pressure
