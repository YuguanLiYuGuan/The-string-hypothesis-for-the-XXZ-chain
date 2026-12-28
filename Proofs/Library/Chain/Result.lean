import Physical
import Uniform
import ZeroGap

/-! Fixed real parameters. The full L² estimates have no trace hypotheses.
The physical pressure theorem isolates the finite-chain trace representation. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

open XXZ.AnnalsGibbs.Gibbs XXZ.AnnalsGibbs.Gibbs.Bond Filter
open scoped Topology

theorem twist_gap (b Δ z : ℝ) {θ : ℝ} (hθ : 0 < |θ|) (ht : |θ| ≤ Real.pi) :
    spectralRadius ℂ (tilt b Δ z θ) < ENNReal.ofReal (lambda b Δ z) := by
  by_cases hb : b = 0
  · subst b
    exact twist_gap_zero Δ z hθ ht
  · exact twist_gap_nonzero hb Δ z hθ ht

theorem actual_pressure (b Δ z : ℝ)
    (hZ : b ≠ 0 → FreeTrace b Δ z (oneStep b Δ z) (leftEnd b z) rightEnd) :
    pressure b Δ z = Real.log (lambda b Δ z) - z/2 := by
  by_cases hb : b = 0
  · subst b
    rw [pressure_zero,lambda_zero,(leading_real _).1]
  · exact (gibbs_of_trace hb Δ z (hZ hb)).1

theorem path_positive (b Δ z : ℝ) (L : ℕ) :
    0 < (pathPartition b Δ z L).re ∧ (pathPartition b Δ z L).im = 0 := by
  have h : ∀ n : ℕ, deltaPath false ≤ (realStep b Δ z ^ n) rightReal := by
    intro n
    induction n with
    | zero => simpa using rightReal_ge_atom false
    | succ n ih =>
      have hl : deltaPath false ≤ realStep b Δ z (deltaPath false) := by
        simpa using loop_lower b Δ z false
      have h := step_pos b Δ z _ (sub_nonneg.mpr ih)
      rw [map_sub, sub_nonneg] at h
      rw [pow_succ',mul_apply_eq_comp]
      exact hl.trans h
  have hx := at_atom (mass_base false) ((Lp.coeFn_le _ _).mpr (h (L-1)))
  have he : deltaPath false (base false) = 1 := by
    rw [at_atom (mass_base false) (deltaPath_ae false)]
    simp [unitPath]
  rw [he] at hx
  rw [pathPartition,rightEnd,← RealPart.I_S_pow (step_real b Δ z)]
  have hp := leftEnd_pos b z (realStep_pow_nonneg b Δ z (L-1) rightReal_nonneg)
    (lt_of_lt_of_le zero_lt_one hx)
  constructor
  · rw [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
    exact mul_pos (Real.exp_pos _) hp
  · rw [leftEnd_real,← Complex.ofReal_mul,Complex.ofReal_im]

theorem path_pressure_nonzero {b : ℝ} (hb : b ≠ 0) (Δ z : ℝ) :
    Tendsto (fun L : ℕ => Real.log (pathPartition b Δ z L).re / L)
      atTop (𝓝 (Real.log (lambda b Δ z) - z/2)) := by
  obtain ⟨A,hA,C,q,_,hq,hq',he⟩ := path_asymptotic hb Δ z
  let p := Real.log (lambda b Δ z) - z/2
  have ht : Tendsto (fun L : ℕ => pathPartition b Δ z L / (Real.exp (L*p) : ℂ))
      atTop (𝓝 A) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht' := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C
    rw [mul_zero] at ht'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      (.of_forall fun _ => norm_nonneg _) ((eventually_gt_atTop 0).mono he)
  have hn := (ht.norm.log (norm_ne_zero_iff.mpr hA)).div_atTop tendsto_natCast_atTop_atTop
  have hp := hn.add_const p
  rw [zero_add] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  obtain ⟨h1,h2⟩ := path_positive b Δ z L
  have h3 : ‖pathPartition b Δ z L‖ = (pathPartition b Δ z L).re := by
    have e : ((pathPartition b Δ z L).re : ℂ) = pathPartition b Δ z L :=
      Complex.ext rfl h2.symm
    exact (congrArg norm e.symm).trans (by rw [Complex.norm_real,Real.norm_of_nonneg h1.le])
  have hne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [norm_div,h3,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_div h1.ne' (Real.exp_pos _).ne', Real.log_exp,sub_div,
    mul_div_cancel_left₀ _ hne,sub_add_cancel]

end XXZ.AnnalsGibbs.Original
