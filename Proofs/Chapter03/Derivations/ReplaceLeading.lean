import AFOReplaceTrace

/-! Take the limit directly in the periodic trace using the leading
eigenvalue and the spectral gap. The temperature directions are 2s(η)eᵢ. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Finset Gibbs Gibbs.Bond Gibbs.Centered Filter
open Distinct.ColumnTrace Distinct.ColumnTrace.Charge.Grid
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion
open scoped Matrix.Norms.L2Operator Topology Real
variable {m L k : ℕ} {W : Q.Weights} {z Δ : ℝ} {u : ℂ}

open AxisPair (PairLine shiftDir)
open PairAxis (shiftGL shiftGL_dirs)

theorem columnCoeff_limit (hW : Physical W) {A : PairLine W k m z u}
    (hA : Steps.Leading A) :
    Tendsto (columnCoeff W m u z k) atTop
      (𝓝 (Jets.mixed (shiftDir W k) univ (fun l => Complex.log (A.value l)) 0)) := by
  obtain ⟨U,γ,L₀,g,H⟩ := hA.gap
  let f (p : ℂ × Variables k) := A.value (shiftGL W k p)
  let T := columnTrace W m u z k
  let F (L : ℕ) (p : ℂ × Variables k) := T L p / f p ^ L
  have ha : AnalyticAt ℂ f 0 := by
    have h : AnalyticAt ℂ A.value (shiftGL W k 0) := by
      rw [map_zero]; exact A.value_analytic hW
    exact h.comp ((shiftGL W k).analyticAt 0)
  have hx : f 0 = ((2 * Real.cosh (z/2) : ℝ) : ℂ) := by
    rw [show f 0 = A.value 0 by simp [f],hA.zero]
    push_cast
    rfl
  have hs : f 0 ∈ Complex.slitPlane := hx.symm ▸ Complex.ofReal_mem_slitPlane.mpr (by positivity)
  have hn := ha.continuousAt.eventually_ne (Complex.slitPlane_ne_zero hs)
  have hF : ∀ᶠ p in 𝓝 0, ∀ L, AnalyticAt ℂ (F L) p := by
    filter_upwards [analytic_column hW m k u z,ha.eventually_analyticAt,hn] with p hp hq hr
    exact fun L => (hp L).div (hq.pow L) (pow_ne_zero L hr)
  have ht : Tendsto (fun p : ℕ × (ℂ × Variables k) => F p.1 p.2)
      (atTop ×ˢ 𝓝 0) (𝓝 1) := by
    have h : Tendsto (fun L : ℕ => 1/2 * Real.exp (-γ * L)) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_def] using
        (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
          (neg_neg_of_pos H.rate))).const_mul (1/2)
    have hc : Tendsto (shiftGL W k) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (shiftGL W k).continuous.tendsto 0
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (h.comp tendsto_fst)
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop L₀),
      (hc.comp tendsto_snd).eventually (H.isOpen.eventually_mem H.zero)] with p hL hU
    exact H.gap p.1 hL (shiftGL W k p.2) hU
  have hh := Projected.mixed_limit ha (by positivity : 0 < 2 * Real.cosh (z/2)) hx hF ht
    (Projected.dirs direction) univ
  have hcl : AnalyticAt ℂ (fun l => Complex.log (A.value l)) (shiftGL W k 0) := by
    rw [map_zero]
    have h : A.value 0 ∈ Complex.slitPlane := by simpa only [f,map_zero] using hs
    exact (A.value_analytic hW).clog h
  have hcomp := PairCol.mixed_comp (shiftGL W k) (Projected.dirs direction) hcl univ
  rw [map_zero,show (fun i => shiftGL W k (Projected.dirs direction i)) = shiftDir W k
    from funext (shiftGL_dirs W k)] at hcomp
  rw [← hcomp]
  refine hh.congr' ?_
  filter_upwards with L
  have he : (fun p => Complex.log (f p ^ L * F L p)) =ᶠ[𝓝 0]
      fun p => Complex.log (T L p) := by
    filter_upwards [hn] with p hp
    unfold F
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hp)]
  exact congrArg (fun v : ℂ => v / (L : ℂ)) (Jets.congr (Projected.dirs direction) he univ).self_of_nhds

theorem insertionCoeff_limit (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hp : PhysicalEstimate W m u z Δ) {A : PairLine W k m z u} (hA : Steps.Leading A) :
    Tendsto (insertionCoeff W m u z Δ k) atTop
      (𝓝 (Jets.mixed (shiftDir W k) univ (fun l => Complex.log (A.value l)) 0)) :=
  (columnCoeff_limit hW hA).congr' (columnCoeff_eq hW hw hΔ hp k)

theorem periodic_limit (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hp : PhysicalEstimate W m u z Δ) {A : PairLine W k m z u} (hA : Steps.Leading A) :
    Tendsto (fun L : ℕ => (1 / (L : ℂ)) * iteratedDeriv k
      (observable z Δ (deriv (Steps.passP W m L u) 0)) 0) atTop
      (𝓝 (Jets.mixed (shiftDir W k) univ (fun l => Complex.log (A.value l)) 0)) :=
  (replace_iff hW hw hΔ (coefficient hW hw hΔ hp) k _).mp (insertionCoeff_limit hW hw hΔ hp hA)

#print axioms columnCoeff_limit
#print axioms insertionCoeff_limit
#print axioms periodic_limit
end XXZ.AnnalsGibbs.TBA.Bridge.Division
end
