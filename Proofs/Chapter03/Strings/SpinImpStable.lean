import StringsIX.SpinImpReverse

/-! Eventually constant derivatives of the physical trace quotient.
For fixed order k and R>k the finite horizontal trace equals the
coefficient from the normalized column eigenvalue. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
variable {W : Q.Weights} {m : ℕ}
variable {t z : ℝ} {P : Source W t} {y : ℂ}

theorem finite (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    (hy : Good W (m+1) y) (S : Finset (Fin n)) (hR : S.card < R) :
    iteratedDeriv S.card (Chain.ratio (model W) z R (m+1) y) 0 =
      (matrixCoefficients hW hw z n).q (m+1) y S / (gFactor W (m+1) y)^n := by
  rw [reverse hW hw z hy (by omega) S,stabilized hW hw z m y S hR]

theorem stable (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    (hy : Good W (m+1) y) {k R' : ℕ} (hr : k < R) (hr' : k < R') :
    iteratedDeriv k (Chain.ratio (model W) z R (m+1) y) 0 =
      iteratedDeriv k (Chain.ratio (model W) z R' (m+1) y) 0 := by
  have h (l : ℕ) (hl : k < l) :=
    finite hW hw z hy (univ:Finset (Fin k)) (R:=l) (by simpa using hl)
  simpa using (h R hr).trans (h R' hr').symm

theorem limit_at_zero (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    (hy : Good W (m+1) y) (k : ℕ) :
    Tendsto (fun R => iteratedDeriv k (Chain.ratio (model W) z R (m+1) y) 0)
      atTop (𝓝 (iteratedDeriv k (Chain.ratio (model W) z (k+1) (m+1) y) 0)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop k] with r hr
  exact stable hW hw z hy (Nat.lt_succ_self k) hr

/-- Only analytic and thermodynamic data remain to connect the
constructed finite traces to the chosen functions Z. -/
structure Bulk (W : Q.Weights) (P : Source W t) (z : ℝ) : Prop where
  analytic : ∀ d y, Good W d y → AnalyticOnNhd ℝ (fun u => P.Z u d y) Set.univ
  convention : ∀ u y, P.Z u 0 y = 0
  limit : ∀ d y, 0 < d → Good W d y → ∀ k : ℕ,
    Tendsto (fun R => iteratedDeriv k (Chain.ratio (model W) z R d y) 0) atTop
      (𝓝 (iteratedDeriv k (fun b => P.Z b d y) 0))

theorem Bulk.comparison (B : Bulk W P z) (hW : Physical W) (hw : W.s W.η ≠ 0) :
    Chain.Comparison (model W) P z where
  analytic := B.analytic
  convention := B.convention
  limit := B.limit
  reverse := by
    intro n m y hy S _
    filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
    exact Grid.reverse hW hw z hy hr S

theorem Bulk.limits (B : Bulk W P z) (hW : Physical W) (hw : W.s W.η ≠ 0) :
    Limits P z := (B.comparison hW hw).limits hW hw

theorem Bulk.series (B : Bulk W P z) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hy : Good W (m+1) y) (S : Finset (Fin n)) :
    iteratedDeriv S.card (fun b => P.Z b (m+1) y) 0 =
      (matrixCoefficients hW hw z n).q (m+1) y S / (gFactor W (m+1) y)^n := by
  refine tendsto_nhds_unique (B.limit _ _ (Nat.succ_pos _) hy S.card) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop S.card] with r hr
  exact (finite hW hw z hy S hr).symm

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.finite
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.stable
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.limit_at_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Bulk.comparison
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Bulk.limits
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Bulk.series
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
