import XXZ.Paper93BLShort

/-! For m>n no division is needed at the central angle in the spin
matrices. Pass from the punctured identity of PhaseFourStationNodes to
the centre before extracting the analytic eigenlines. -/
noncomputable section
open Polynomial Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 Step37.FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Site Step65.Det Step65.Station
variable {n m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {U : Mat n} {W : ℂ → FcMat n}
    {P : Formula n} {e : ℂ → ℂ} {v : Word n → SiteVariables n → Values n 0}
set_option maxHeartbeats 1500000

theorem short_diagonal (h : Homogeneous n m d U W A B τ)
    (hr : UnscaledRead P) (hel : H.Defined P)
    (hm : 2 ≤ m) (hn : n < m) (hd : d.Coprime m)
    (j : FcWronskian.Index n) :
    H.extended P m 0 j (angle d m) * along W (angle d m) =
      along W (angle d m) * diagonal (fun i => Site.data n (A i) (B i) (angle d m) j) := by
  let α := angle d m
  have hp := short_pivots hn hm hd
  rw [H.on_regular (hel _ hp 0)]
  ext k i
  rw [mul_diagonal]
  have he : ∀ᶠ z in 𝓝[≠] α, (H.scaled P m 0 j z * along W z) k i =
      along W z k i * Site.data n (A i) (B i) z j := by
    filter_upwards [recover_point h hr hm hd i,Jac.delta_event hm hd] with z hz hc
    have hcol : H.scaled P m 0 j z *ᵥ Site.column W i z =
        Site.data n (A i) (B i) z j • Site.column W i z := by
      rw [H.scaled,scaleMatrix,smul_mulVec,hz.2,smul_smul]
      have hj := congrFun (restored hc.2 (Site.data n (A i) (B i) z)) j
      rw [unscaled_apply] at hj
      rw [hj]
    exact (congrFun hcol k).trans (mul_comm _ _)
  have hL : ContinuousAt (fun z => (H.scaled P m 0 j z * along W z) k i) α := by
    simp only [ContinuousAt, Matrix.mul_apply]
    apply tendsto_finsetSum
    intro l _
    exact (H.scaled_regular (hel α hp 0) m j k l).continuousAt.tendsto.mul
      (h.frame.regular l i).continuousAt.tendsto
  have hR : ContinuousAt (fun z => along W z k i * Site.data n (A i) (B i) z j) α :=
    (h.frame.regular k i).continuousAt.mul
      ((continuous_apply j).continuousAt.comp (h.solution i).analytic_data.continuousAt)
  exact tendsto_nhds_unique_of_eventuallyEq (hL.tendsto.mono_left nhdsWithin_le_nhds)
    (hR.tendsto.mono_left nhdsWithin_le_nhds) he

theorem all_germs (h : Homogeneous n m d U W A B τ)
    (hr : UnscaledRead P) (hel : H.Defined P)
    (hm : 2 ≤ m) (hd : d.Coprime m) (h₀ : 0 < d) (h₁ : d < m)
    (he₀ : e 0 = angle d m) (he : AnalyticAt ℂ e 0) (i : Word n) :
    ∃ χ : ℂ × FcSite n → Values n 0, AnalyticAt ℂ χ 0 ∧
      χ 0 = Site.data n (A i) (B i) (angle d m) ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × FcSite n), H.IsLine (operators P m e p) (χ p) := by
  rcases le_or_gt m n with hn|hn
  · exact physical_germ h hr hel hm hn hd h₀ h₁ he₀ he i
  have hp := short_pivots hn hm hd
  let g := fun p : ℂ × FcSite n => (e p.1,p.2)
  have hg : AnalyticAt ℂ g 0 := (he.comp (x:=(0 : ℂ × FcSite n))
    (f:=Prod.fst) analyticAt_fst).prod analyticAt_snd
  have hg₀ : g 0 = (angle d m,0) := Prod.ext he₀ rfl
  have ha (j) : AnalyticAt ℂ (fun p => operators P m e p j) 0 := by
    have hu : AnalyticAt ℂ (fun p : ℂ × FcSite n => H.extended P m p.2 j p.1) (g 0) := by
      rw [hg₀]
      exact extended_at_pivots hel hp m j 0
    exact hu.comp hg
  have hc : ∀ᶠ p in 𝓝 (0 : ℂ × FcSite n), ∀ j k,
      Commute (operators P m e p j) (operators P m e p k) := by
    have ht : Tendsto (fun p => (g p).1) (𝓝 0) (𝓝 (angle d m)) := by
      have hh := hg.continuousAt.tendsto
      rw [hg₀] at hh
      exact continuousAt_fst.tendsto.comp hh
    filter_upwards [ht.eventually (GA.local_pivots hp)] with z hz j k
    have hel' := hel (e z.1) hz z.2
    rw [operators,operators,H.on_regular hel',H.on_regular hel']
    exact ((HR.recovered_commute hel' j k).smul_left _).smul_right _
  apply HR.joint_line_at (Z:=operators P m e) 0 ha hc h.frame.unit.self_of_nhds
    (HR.node_injective h hm hd) _ i
  intro j
  change H.extended P m 0 j (e 0) * _ = _
  rw [he₀]
  exact short_diagonal h hr hel hm hn hd j

end XXZ.Paper93B.Centre
