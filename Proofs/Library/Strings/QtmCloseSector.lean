import StringsIX.QtmCloseLine

/-! The number of down spins on the expanded sites agrees with
the sum of the grouped spin coordinates. The projector for this
number commutes with the original product even at a zero of the
factor removed in the symmetric restriction. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
namespace Expansion
open Function
variable {J : Type} (m : J → ℕ)
variable [DecidableEq J] [Fintype J] {a : List J} {W : Q.Weights}

def project (a : List J) (k : ℕ) (w : Vector m) : Vector m :=
  fun x => if number m a x = k then w x else 0

theorem number_coords (hn : a.Nodup) (ha : ∀ i, i ∈ a) (x : Points m → Bool) :
    number m a (coords m x) = numberDown x := by
  rw [←down_combine,down_count]
  exact count_complete _ (blocks_nodup m hn) (blocks_mem m ha) x

theorem project_lift (hn : a.Nodup) (ha : ∀ i, i ∈ a) (k : ℕ) (w : Vector m) :
    lift m (project m a k w) = restrictNumber k (lift m w) := by
  funext x
  simp only [lift,project,number_coords m hn ha,restrictNumber]

omit [DecidableEq J] [Fintype J] in
theorem project_scale (a : List J) (k : ℕ) (w : Vector m) (d : ℂ) :
    project m a k (d • w) = d • project m a k w := by
  funext x
  by_cases he : number m a x = k <;> simp [project,he]

theorem sector_at (hm : ∀ i, 0 < m i) (hs : W.s = sinh) (z : ℝ)
    (ξ : J → ℂ) (hn : a.Nodup) (ha : ∀ i, i ∈ a) {r : ℂ} (hr : divisor m W.η ξ a r ≠ 0)
    (k : ℕ) (w : Vector m) :
    raw m W.η z ξ a r (project m a k w) = project m a k (raw m W.η z ξ a r w) := by
  apply lift_injective m
  apply smul_right_injective _ hr
  change divisor m W.η ξ a r • lift m (raw m W.η z ξ a r (project m a k w)) =
    divisor m W.η ξ a r • lift m (project m a k (raw m W.η z ξ a r w))
  rw [←restrict_column m hm W hs,project_lift m hn ha,column_sector,restrict_column m hm W hs]
  rw [←lift_smul m (raw m W.η z ξ a r w),←project_lift m hn ha,project_scale,lift_smul]

theorem raw_sector (hm : ∀ i, 0 < m i) (hw : W.s W.η ≠ 0) (hs : W.s = sinh) (z : ℝ)
    (ξ : J → ℂ) (hn : a.Nodup) (ha : ∀ i, i ∈ a) (r : ℂ) (k : ℕ) (w : Vector m) :
    raw m W.η z ξ a r (project m a k w) = project m a k (raw m W.η z ξ a r w) := by
  funext x
  have hc (v : Vector m) : ContinuousAt (fun u => raw m W.η z ξ a u v x) r :=
    (raw_analytic m W.η z (p:=r) (ξ:=fun _ => ξ) a (y:=id) (w:=fun _ => v)
      (fun _ => analyticAt_const) analyticAt_id (fun _ => analyticAt_const) x).continuousAt
  have hp : ContinuousAt (fun u => project m a k (raw m W.η z ξ a u w) x) r := by
    unfold project
    split_ifs
    · exact hc w
    exact continuousAt_const
  refine continuous_ext (hc (project m a k w)) hp ?_
  filter_upwards [divisor_away m hw hs ξ a] with u hu
  exact congrFun (sector_at m hm hs z ξ hn ha hu k w) x

theorem raw_support (hm : ∀ i, 0 < m i) (hw : W.s W.η ≠ 0) (hs : W.s = sinh)
    {z : ℝ} {ξ : J → ℂ} (hn : a.Nodup) (ha : ∀ i, i ∈ a) {r : ℂ}
    {x : Config m} {w : Vector m} (h : LocalLine.Simple (raw m W.η z ξ a) x r w)
    (y : Config m) (hy : number m a y ≠ number m a x) : w y = 0 := by
  let k := number m a x
  have hp : raw m W.η z ξ a r (project m a k w) =
      raw m W.η z ξ a r w x • project m a k w := by
    rw [raw_sector m hm hw hs z ξ hn ha]
    conv_lhs => rw [h.eigen]
    rw [project_scale]
  have he := congrFun (h.unique _ hp) y
  simpa [project,k,hy,h.normalized] using he.symm

variable {n : ℕ} (d : Fin n → ℕ) {ζ δ : Variables n} {z : ℝ}

theorem paired_support (α : Angle) (hd : ∀ i, 0 < d i)
    {w : Vector (multiplicity d)}
    (h : LocalLine.Simple (matrix d α.η z ζ) (distinguished d) δ w)
    (y : Config (multiplicity d)) (hy : number (multiplicity d) (pairs n) y ≠ mass d) :
    w y = 0 := by
  have he : LocalLine.Simple (raw (multiplicity d) α.η z (centers α.η ζ δ) (pairs n))
      (distinguished d) 0 w := ⟨h.normalized,h.nonzero,h.eigen,h.unique⟩
  exact raw_support (multiplicity d) (W:=Q.hyperbolic α.t) (fun i => hd i.1)
    α.nonzero rfl (pairs_nodup n) mem_pairs he y (by rwa [number_pairs])

theorem expanded_support (α : Angle) (hd : ∀ i, 0 < d i)
    {w : Vector (multiplicity d)}
    (h : LocalLine.Simple (matrix d α.η z ζ) (distinguished d) δ w)
    (y : Points (multiplicity d) → Bool) (hy : numberDown y ≠ mass d) :
    lift (multiplicity d) w y = 0 := by
  refine paired_support d α hd h (coords (multiplicity d) y) ?_
  rwa [number_coords _ (pairs_nodup n) mem_pairs]

end Expansion
#print axioms XXZ.StringsIX.QtmClose.Expansion.number_coords
#print axioms XXZ.StringsIX.QtmClose.Expansion.raw_sector
#print axioms XXZ.StringsIX.QtmClose.Expansion.raw_support
#print axioms XXZ.StringsIX.QtmClose.Expansion.paired_support
#print axioms XXZ.StringsIX.QtmClose.Expansion.expanded_support
end XXZ.StringsIX.QtmClose
end
