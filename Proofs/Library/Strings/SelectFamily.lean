import StringsIX.SelectFixed

/-! The spectral evaluations are real analytic in the angle or in a
boundary parameter near a physical point. The unitary diagonalization
here is pointwise, with no assumption on multiplicities. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

variable {per : Bool} {L M : ℕ} {t b d : ℝ}

theorem transfer_analytic (per : Bool) {a p : ℝ → ℝ}
    (ha : AnalyticAt ℝ a t) (hp : AnalyticAt ℝ p t)
    (hn : sinh (I * a t) ≠ 0) (d : ℝ) (u : ℂ) (i j : Sector L M) :
    AnalyticAt ℝ (fun x => transfer per L M (a x) (p x) d u i j) t := by
  have hη : AnalyticAt ℝ (fun x => I * (a x : ℂ)) t :=
    analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp ha)
  cases per
  · let y : ℝ → Open.Parameters L :=
      fun x => (I*a x,0,Open.ratio (a x) (p x),Open.ratio (a x) d)
    have hy : AnalyticAt ℝ y t :=
      hη.prod (analyticAt_const.prod ((Open.ratio_analytic ha hp hn).prod
        (Open.ratio_analytic ha (g:=fun _ => d) analyticAt_const hn)))
    have he : AnalyticAt ℂ (fun z : Open.Parameters L =>
        Open.transfer M (List.finRange L) z.1 z.2.1 z.2.2.1 z.2.2.2 u i j) (y t) :=
      Open.analytic_transfer analyticAt_fst (Open.shifts (y t)) (Open.ratio_plus (y t))
        (Open.ratio_minus (y t)) M (List.finRange L) u i j
    exact he.restrictScalars.comp hy
  · let y : ℝ → ABA.Parameters L := fun x => (I*a x,0,Q.twist (p x))
    have hz : AnalyticAt ℝ (fun x => Q.twist (p x)) t :=
      analyticAt_cexp.restrictScalars.comp
        (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp hp))
    have hy : AnalyticAt ℝ y t := hη.prod (analyticAt_const.prod hz)
    exact (ABA.matrix_analytic (chain L) (y t) u i j).restrictScalars.comp hy

theorem pointwise (per : Bool) (L M : ℕ) (t b d : ℝ) :
    ∃ (B : Frame L M) (τ : Values L M), ∀ u i,
      transfer per L M t b d u *ᵥ (B i).ofLp = τ i u • (B i).ofLp := by
  cases per
  · exact Open.orthonormal_basis M (List.nodup_finRange L) (fun j => List.mem_finRange j)
      (show conj (I * (t:ℂ)) = -(I * (t:ℂ)) by simp) (Open.ratio_conj t b) (Open.ratio_conj t d)
  · exact periodic_orthonormal_basis M (l:=chain L)
      (List.nodup_reverse.mpr (List.nodup_finRange L)) (by simp [chain]) t b

theorem transfer_continuous (per : Bool) (hn : sinh (I * t) ≠ 0)
    (b d : ℝ) (u : ℂ) (i j : Sector L M) :
    ContinuousAt (fun x => transfer per L M t x d u i j) b :=
  (transfer_analytic per (a:=fun _ => t) (p:=id) (t:=b)
    analyticAt_const analyticAt_id hn d u i j).continuousAt

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.transfer_analytic
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.pointwise
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.transfer_continuous
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
