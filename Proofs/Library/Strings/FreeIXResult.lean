import StringsIX.FreeIXRecorded

/-! Every fixed multiaffine coefficient of the column equals the
corresponding free-chain Gibbs response in the thermodynamic limit. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)


open Matrix Charge Charge.Grid
namespace OpenEnd
variable {c} {z : ℝ} {L : ℕ}

theorem answer_jet (c : Resonance.Model) (z : ℝ) (hL : n < L) (S : Finset (Fin n)) :
    iteratedDeriv S.card (fun b : ℝ => answer c z L b) 0 =
    Jets.mixed direction S (Projected.leading (fun p => log (opened c z L p))) 0 := by
  have h := step c (L:=L) (by omega)
  have h₁ := Extra.same h (tilt L z * c.returnOp false 1) n
  have h₀ := Extra.same h (tilt L z) n
  have hn := slitPlane_ne_zero (in_slit c z hL)
  have he := Cumulant.value h₀
  simp only [Pi.zero_apply,sum_const_zero] at he
  have hb : Extra.bulk (tilt L z) (Cut.gen (Real.cos c.t) L) 0 ≠ 0 := by
    rw [← he]; exact hn
  have ha : AnalyticAt ℂ (answer c z L) 0 :=
    (Extra.bulk_regular _ _).div (Extra.bulk_regular _ _) hb
  rw [(Jets.congr direction (first c z hL) S).self_of_nhds]
  exact jets_to_real ha (h₁.ratio h₀ hn) S

#print axioms answer_jet
end OpenEnd
variable {c : Resonance.Model} {z : ℝ} {L : ℕ}
theorem Branch.log_open (v : Branch c z n) (hL : n < L) :
    AnalyticAt ℂ (fun p => log (opened c z L p)) (0 : Param n) := by
  have ha : AnalyticAt ℂ (opened c z L (n:=n)) 0 :=
    ((v.value_analytic.pow L).mul (v.openedFactor_analytic.self_of_nhds L)).congr (v.openedProduct L).symm
  refine ha.clog ?_
  change opened c z L (0,(0 : Variables n)) ∈ slitPlane
  rw [OpenEnd.start]
  exact OpenEnd.in_slit c z hL

open AnnalsGibbs.Gibbs

theorem Branch.free (v : Branch c z n) (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi)
    (S : Finset (Fin n)) :
    Tendsto (fun L : ℕ =>
        iteratedDeriv S.card (fun b : ℝ =>
          Centered.mean (Bond.freeExponent b z (Real.cos c.t) L) (c.returnOp false 1)) 0 / (L:ℂ))
      atTop (𝓝 (Jets.mixed direction S
        (Projected.leading (fun p => log (v.value p))) 0)) := by
  have ha := v.value_analytic.clog (show v.value 0 ∈ slitPlane by
    rw [v.value_zero]; exact ofReal_mem_slitPlane.mpr (by positivity))
  rw [Projected.coeff direction _ (x:=0) ha S]
  refine (v.mixed_opened hp hw (Projected.dirs direction) (Projected.indices S)).congr' ?_
  filter_upwards [eventually_gt_atTop n,eventually_ge_atTop 2] with L hL h₂
  rw [←OpenEnd.answer_eq c z L,OpenEnd.answer_jet c z hL S,Projected.coeff direction _ (x:=0) (v.log_open hL) S]
  rfl

#print axioms Branch.log_open
#print axioms Branch.free
end XXZ.StringsIX.Highest
end
