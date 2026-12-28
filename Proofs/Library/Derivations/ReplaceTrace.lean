import AFOReplaceLog
import Bridge.StepsColLine

/-! The physical insertion is a coefficient of the periodic column trace.
The test pair is the last pair, and its displacement is differentiated first. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Finset Gibbs Gibbs.Bond Gibbs.Centered Filter
open Distinct.ColumnTrace Distinct.ColumnTrace.Charge.Grid
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion
open scoped Matrix.Norms.L2Operator Topology Real
variable {m L k : ℕ} {W : Q.Weights} {z Δ : ℝ} {u : ℂ}

def columnTrace (W : Q.Weights) (m : ℕ) (u : ℂ) (z : ℝ) (k L : ℕ)
    (p : ℂ × Variables k) : ℂ :=
  Matrix.trace (Steps.colM W (Expansion.Extra.size k m) z (Expansion.Extra.center k u)
    (PairAxis.shiftGL W k p) ^ L)

def columnCoeff (W : Q.Weights) (m : ℕ) (u : ℂ) (z : ℝ) (k L : ℕ) : ℂ :=
  Jets.mixed (Projected.dirs direction) univ
    (fun p => Complex.log (columnTrace W m u z k L p)) 0 / (L : ℂ)

theorem spin_column (W : Q.Weights) (m L : ℕ) (u : ℂ) (z Δ : ℝ)
    (p : ℂ × Variables k) :
    columnTrace W m u z k L p =
      character z ^ L * spin W z Δ (Steps.passP W m L u p.1) p.2 := by
  rw [columnTrace,PairAxis.shiftGL_apply,← Steps.column_trace_extra,Steps.weightN_eq,
    spin, ← PairCol.trace_mean, mul_inv_cancel_left₀ (pow_ne_zero _ (character_ne z))]
  rfl

theorem analytic_column (hW : Physical W) (m k : ℕ) (u : ℂ) (z : ℝ) :
    ∀ᶠ p in 𝓝 (0 : ℂ × Variables k), ∀ L, AnalyticAt ℂ (columnTrace W m u z k L) p := by
  let C := Steps.colM W (Expansion.Extra.size k m) z (Expansion.Extra.center k u)
  have ha : ∀ᶠ p in 𝓝 (0 : ℂ × Variables k), ∀ i j,
      AnalyticAt ℂ (fun t => C (PairAxis.shiftGL W k t) i j) p := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h : AnalyticAt ℂ (fun t => C t i j) (PairAxis.shiftGL W k 0) := by
      rw [map_zero]
      exact Steps.colM_entry hW _ _ _ i j
    exact (h.comp ((PairAxis.shiftGL W k).analyticAt 0)).eventually_analyticAt
  filter_upwards [ha] with p hp
  intro L
  have h := PairAxis.trace_analytic
    (A:=fun t => C (PairAxis.shiftGL W k t)) hp 1 L
  simp only [mul_one] at h
  exact h

theorem columnCoeff_eq (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hp : PhysicalEstimate W m u z Δ) (k : ℕ) :
    columnCoeff W m u z k =ᶠ[atTop] insertionCoeff W m u z Δ k := by
  obtain ⟨E,δ,_,hδ,hd⟩ := small_denominator hp.2.1
  have lim : Tendsto (fun L : ℕ => E * Real.exp (-δ*L)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (neg_neg_of_pos hδ))).const_mul E
  filter_upwards [eventually_ge_atTop 2,lim.eventually (gt_mem_nhds zero_lt_one)] with L hL he
  let T := columnTrace W m u z k L
  let P := Steps.passP W m L u
  have ha : AnalyticAt ℂ T 0 := (analytic_column hW m k u z).self_of_nhds L
  have hs : T 0 ∈ Complex.slitPlane := by
    have hn : ‖mean (freeExponent 0 z Δ L) (P 0) - 1‖ < 1 := (hd L).trans_lt he
    have hr := (Complex.abs_re_le_norm _).trans_lt hn
    rw [Complex.sub_re, Complex.one_re, abs_lt] at hr
    have hc : character z ^ L = (((2 * Real.cosh (z/2))^L : ℝ) : ℂ) := by
      rw [character]; push_cast; rfl
    apply Complex.mem_slitPlane_iff.mpr
    left
    change 0 < (columnTrace W m u z k L (0,(0 : Variables k))).re
    rw [spin_column W m L u z Δ, hc, spin_zero hW hw hΔ hL, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (by positivity) (by change 0 < (mean (freeExponent 0 z Δ L) (P 0)).re; linarith)
  have hg : Projected.leading (fun p => Complex.log (T p)) =ᶠ[𝓝 0]
      fun β => spin W z Δ (deriv P 0) β / spin W z Δ (P 0) β := by
    have ht : ContinuousAt (fun β : Variables k => T (0,β)) 0 :=
      ContinuousAt.comp (f:=fun β : Variables k => ((0:ℂ),β)) (g:=T) ha.continuousAt
        (continuousAt_const.prodMk_nhds continuousAt_id)
    filter_upwards [ht (Complex.isOpen_slitPlane.mem_nhds hs)] with β hβ
    have hx : HasDerivAt (fun t : ℂ => T (t,β))
        (character z ^ L * spin W z Δ (deriv P 0) β) 0 := by
      simp only [T,spin_column W m L u z Δ]
      exact (spin_hasDerivAt (W:=W) (z:=z) (Δ:=Δ) (hp.1 L) β).const_mul _
    rw [Projected.leading, (hx.clog hβ).deriv]
    unfold T
    rw [spin_column W m L u z Δ, mul_div_mul_left _ _ (pow_ne_zero _ (character_ne z))]
  have h := Projected.coeff direction _ (x := (0 : Variables k)) (ha.clog hs) univ
  rw [PairCol.indices_univ, (Jets.congr direction hg univ).self_of_nhds] at h
  unfold columnCoeff insertionCoeff ratioCoeff
  rw [one_div, ← div_eq_inv_mul]
  exact congrArg (fun c : ℂ => c / (L : ℂ)) h.symm

#print axioms spin_column
#print axioms analytic_column
#print axioms columnCoeff_eq
end XXZ.AnnalsGibbs.TBA.Bridge.Division
end
