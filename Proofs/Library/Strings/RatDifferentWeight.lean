import StringsIX.RatDifferentSite

/-! Meromorphy of the one-site logarithmic derivatives, including
at the translated point used in the descent. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}

theorem translated_log (W : Q.Weights) (c : ℂ) :
    MeromorphicAt (fun z => logDeriv (phi W) (z+c)) 0 := by
  have hc : AnalyticAt ℂ (fun z => z+c) 0 := analyticAt_id.add analyticAt_const
  have h := phi_analytic W ((0:ℂ)+c)
  have hd : MeromorphicAt (fun z => deriv (phi W) (z+c)) 0 :=
    (h.deriv.comp (f:=fun z => z+c) (x:=0) hc).meromorphicAt
  have hv : MeromorphicAt (fun z => phi W (z+c)) 0 :=
    (h.comp (f:=fun z => z+c) (x:=0) hc).meromorphicAt
  exact hd.div hv

theorem translated_site (W : Q.Weights) (c : ℂ) :
    MeromorphicAt (fun z => site (phi W) W.η (W.s W.η) (z+c)) 0 := by
  have h := (MeromorphicAt.const (W.s W.η) (0:ℂ)).mul
    ((translated_log W (c+W.η)).sub (translated_log W (c-W.η)))
  apply h.congr
  exact Eventually.of_forall fun z => by
    simp only [site,Pi.mul_apply,Pi.sub_apply,add_assoc,add_sub_assoc]

theorem plus_meromorphic (W : Q.Weights) : MeromorphicAt (plus W) 0 :=
  translated_site W W.η

theorem minus_meromorphic (W : Q.Weights) : MeromorphicAt (minus W) 0 := by
  apply (translated_site W (-W.η)).congr
  exact Eventually.of_forall fun z => by rw [minus,sub_eq_add_neg]

theorem difference_meromorphic (W : Q.Weights) : MeromorphicAt (plus W - minus W) 0 :=
  (plus_meromorphic W).sub (minus_meromorphic W)

theorem translated_difference (W : Q.Weights) (c : ℂ) :
    MeromorphicAt (fun z => (plus W - minus W) (z+c)) 0 := by
  apply ((translated_site W (c+W.η)).sub (translated_site W (c-W.η))).congr
  exact Eventually.of_forall fun z => by
    simp only [plus,minus,Pi.sub_apply,add_assoc,add_sub_assoc]

#print axioms XXZ.AnnalsGibbs.Distinct.translated_log
#print axioms XXZ.AnnalsGibbs.Distinct.translated_site
#print axioms XXZ.AnnalsGibbs.Distinct.difference_meromorphic
#print axioms XXZ.AnnalsGibbs.Distinct.translated_difference
end XXZ.AnnalsGibbs.Distinct
end
