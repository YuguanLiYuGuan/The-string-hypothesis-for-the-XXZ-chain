import InsRankExpansion
import InsRankLocal
import InsBoundAnalytic

/-! thermal/03_gibbs.tex:137–145. The same open neighbourhood works
for all support sizes, all exterior lengths and all bounded local
matrices. The two ends can recede independently in the bulk limit. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Insertion
open Filter Gibbs.Centered.Cluster Product
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000
variable {Δ : ℝ} {t : Params → ℂ} {P : Params → H →L[ℂ] H}
  {w : Params} {K γ : ℝ} {d e : ℕ}

theorem LocalBounds.bulk_limit (h : LocalBounds Δ t P w K γ) (hg : 0 < γ)
    (U : Data d) (X : Physical d) :
    Tendsto (fun x : ℕ × ℕ => one Δ w x.1 (d+1) x.2 (inserted Δ w U X)) atTop
      (𝓝 (bulk Δ t P w (d+1) (inserted Δ w U X))) := by
  have ht : Tendsto (fun x : ℕ × ℕ => min x.1 x.2 + 1) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n,n)] with x hx
    exact (le_min hx.1 hx.2).trans (Nat.le_succ _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun x => h.boundary x.1 d x.2 U X)
    ((exp_limit hg (K^(d+1) * ‖X‖)).comp ht)

theorem LocalBounds.analytic_one (h : LocalBounds Δ t P w K γ)
    (p q : ℕ) (U : Data d) (X : Physical d) :
    AnalyticAt ℂ (fun v => one Δ v p (d+1) q (inserted Δ v U X)) w := by
  have hT := analytic_pair Δ w
  have hv (n : ℕ) : AnalyticAt ℂ (fun v => (pairStep Δ v ^ n) rightEnd) w :=
    eval_pair (hT.pow n) analyticAt_const
  exact (eval_pair (analytic_pairLeft _) (eval_pair (hT.pow p)
    (eval_pair (analytic_operator U X Δ w) (hv q)))).div
    (eval_pair (analytic_pairLeft _) (hv (p+(d+1)+q))) (h.nonzero _)

theorem LocalBounds.analytic_two (h : LocalBounds Δ t P w K γ)
    (p m q : ℕ) (U : Data d) (V : Data e) (X : Physical d) (Y : Physical e) :
    AnalyticAt ℂ (fun v => two Δ v p (d+1) m (e+1) q
      (inserted Δ v U X) (inserted Δ v V Y)) w := by
  have hT := analytic_pair Δ w
  have hv (n : ℕ) : AnalyticAt ℂ (fun v => (pairStep Δ v ^ n) rightEnd) w :=
    eval_pair (hT.pow n) analyticAt_const
  have hy := eval_pair (analytic_operator V Y Δ w) (hv q)
  exact (eval_pair (analytic_pairLeft _) (eval_pair (hT.pow p)
    (eval_pair (analytic_operator U X Δ w) (eval_pair (hT.pow m) hy)))).div
    (eval_pair (analytic_pairLeft _) (hv (p+(d+1)+m+(e+1)+q))) (h.nonzero _)

theorem analytic_insertions (b Δ z : ℝ) :
    ∃ (t : Params → ℂ) (P : Params → H →L[ℂ] H) (K γ ε : ℝ),
      AnalyticBranch (pairStep Δ) (b,z) (lambda b Δ z) (leftEnd b z) rightEnd t P ∧
      1 ≤ K ∧ 0 < γ ∧ 0 < ε ∧
      let B := Metric.ball ((b:ℂ),(z:ℂ)) ε
      (∀ w ∈ B, LocalBounds Δ t P w K γ) ∧
      ∀ (d : ℕ) (U : Data d) (X : Physical d),
        let a := fun v => bulk Δ t P v (d+1) (inserted Δ v U X)
        AnalyticOnNhd ℂ a B ∧
        ∀ w ∈ B, ‖a w‖ ≤ K^(d+1) * ‖X‖ ∧
          Tendsto (fun x : ℕ × ℕ => one Δ w x.1 (d+1) x.2 (inserted Δ w U X))
            atTop (𝓝 (a w)) := by
  obtain ⟨t,P,K,γ,h,hK,hg,_,hs⟩ := transfer_insertions b Δ z
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨t,P,K,γ,ε,h,hK,hg,hε,he,?_⟩
  intro d U X a
  have hh (w) (hw : w ∈ Metric.ball ((b:ℂ),(z:ℂ)) ε) : LocalBounds Δ t P w K γ := he hw
  exact ⟨fun w hw => (hh w hw).analytic (d+1) (fun v => inserted Δ v U X) (analytic_operator U X Δ w),
    fun w hw => ⟨(hh w hw).limit _ U X,(hh w hw).bulk_limit hg U X⟩⟩

#print axioms LocalBounds.analytic_one
#print axioms LocalBounds.analytic_two
#print axioms analytic_insertions
end XXZ.AnnalsGibbs.Original.Insertion
end
