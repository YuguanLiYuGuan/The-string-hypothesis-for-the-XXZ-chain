import StringsIX.LowerIXRow

/-! The lower term starts at grid index one. This introduces
one factor R at the open boundary and the exponent 1+(s-2) on
the periodic twist. Both physical fields are fixed. No coefficient
here depends on the length or on the chosen particle number. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open XXZ.StringsIX.Returns
open Finset

def lowerTwist (i : c.Core) :=
  (Q.twist c.b ^ (1+(c.s-2)))⁻¹ * Twisted.weight c.b (c.s-2) i

def lowerPref (κ : ℂ) :=
  c.R (κ,-κ) 1 * sinh (2*c.movingSite 1 κ + (c.s-2:ℕ)*c.eta κ) *
    (∏ l ∈ range (c.s-2), c.movingLeg c.d false (1+l) κ * c.movingLeg c.b false (1+l+1) κ) /
    ∏ l ∈ range (c.s-2+1), c.movingLeg c.b true (1+l) κ * c.movingLeg c.d true (1+l) κ

def lowerOuter (i : c.Core) (κ : ℂ) :=
  ∏ l ∈ range i.val, c.movingLeg c.b true (1+(c.s-2-l)) κ / c.movingLeg c.b false (1+l+1) κ

def lowerInner (j : c.Core) (κ : ℂ) :=
  ∏ l ∈ range j.val, c.movingLeg c.d true (1+l) κ / c.movingLeg c.d false (1+(c.s-2-1-l)) κ

def lowerWeight (i j : c.Core) (κ : ℂ) :=
  c.lowerPref κ * c.lowerOuter i κ * c.lowerInner j κ

def lowerMobile (i j : c.Core) (κ : ℂ) := c.lowerWeight i j κ / c.capRoot κ

def lowerTrace (n : ℕ) (κ : ℂ) : Product.Physical n :=
  if c.per then ∑ i, c.lowerTwist i • c.lowerPass 1 i i κ
  else ∑ i, ∑ j, c.lowerMobile i j κ • (c.lowerPass Fin.revPerm i j κ * c.lowerPass 1 j i κ)

theorem lowerTwist_eq (i : c.Core) :
    c.lowerTwist i = (Q.twist c.b ^ (c.s-1))⁻¹ * Q.twist c.b ^ i.val := by
  have hs := c.two_le
  rw [lowerTwist,Twisted.weight,show 1+(c.s-2) = c.s-1 by omega]

theorem lowerWeight_arc (r : ℝ) (i j : c.Core) :
    c.lowerWeight i j (c.arc r) =
      (c.ends r).weight (c.x (-c.arc r)) 1 (c.s-2) i j := by
  have hr : c.R (c.arc r,-c.arc r) 1 = (c.ends r).r (c.x (-c.arc r)) 1 :=
    c.R_at r (-c.arc r) 1
  simp only [lowerWeight,lowerPref,lowerOuter,lowerInner,hr,c.movingSite_arc,
    c.movingLeg_arc,c.eta_arc,Ends.weight,Ends.prefactor,Ends.outer,Ends.inner,
    Bool.false_eq_true,ite_false,ite_true]
  rfl

theorem lowerWeight_zero (i j : c.Core) :
    c.lowerWeight i j 0 = c.ends₀.weight c.v₀ 1 (c.s-2) i j := by
  have h := c.lowerWeight_arc c.t i j
  rw [arc_zero,neg_zero,x0] at h
  exact h

theorem lowerMobile_zero (hp : c.per = false) (i j : c.Core) :
    c.lowerMobile i j 0 =
      c.ends₀.weight c.v₀ 1 (c.s-2) i j / c.ends₀.coeff c.v₀ 0 := by
  rw [lowerMobile,c.lowerWeight_zero,c.capRoot_zero,c.open_cap hp]

theorem a_lowerPref : AnalyticAt ℂ c.lowerPref 0 := by
  have hu := c.a_movingSite 1
  have he := c.a_eta
  have hs : AnalyticAt ℂ
      (fun κ => sinh (2*c.movingSite 1 κ + (c.s-2:ℕ)*c.eta κ)) 0 := by fun_prop
  have hr : AnalyticAt ℂ (fun κ : ℂ => c.R (κ,-κ) 1) 0 :=
    (c.a_R 1).comp_of_eq (f:=fun κ : ℂ => (κ,-κ)) (by fun_prop) (by simp)
  unfold lowerPref
  apply AnalyticAt.div
  · exact (hr.mul hs).mul (Finset.analyticAt_fun_prod _ fun l _ =>
      (c.a_movingLeg c.d false (1+l)).mul (c.a_movingLeg c.b false (1+l+1)))
  · exact Finset.analyticAt_fun_prod _ fun l _ =>
      (c.a_movingLeg c.b true (1+l)).mul (c.a_movingLeg c.d true (1+l))
  exact Finset.prod_ne_zero_iff.mpr fun l _ =>
    mul_ne_zero (c.movingLeg_ne c.b true (1+l)) (c.movingLeg_ne c.d true (1+l))

theorem a_lowerOuter (i : c.Core) : AnalyticAt ℂ (c.lowerOuter i) 0 := by
  unfold lowerOuter
  exact Finset.analyticAt_fun_prod _ fun l _ => (c.a_movingLeg c.b true (1+(c.s-2-l))).div
    (c.a_movingLeg c.b false (1+l+1)) (c.movingLeg_ne c.b false (1+l+1))

theorem a_lowerInner (j : c.Core) : AnalyticAt ℂ (c.lowerInner j) 0 := by
  unfold lowerInner
  exact Finset.analyticAt_fun_prod _ fun l _ => (c.a_movingLeg c.d true (1+l)).div
    (c.a_movingLeg c.d false (1+(c.s-2-1-l))) (c.movingLeg_ne c.d false (1+(c.s-2-1-l)))

theorem a_lowerWeight (i j : c.Core) : AnalyticAt ℂ (c.lowerWeight i j) 0 :=
  (c.a_lowerPref.mul (c.a_lowerOuter i)).mul (c.a_lowerInner j)

theorem a_lowerMobile (i j : c.Core) : AnalyticAt ℂ (c.lowerMobile i j) 0 :=
  (c.a_lowerWeight i j).div c.a_capRoot (by rw [c.capRoot_zero]; exact c.cap_ne)

theorem diff_lowerMobile (i j : c.Core) : DifferentiableAt ℂ (c.lowerMobile i j) 0 :=
  (c.a_lowerMobile i j).differentiableAt

variable {n : ℕ}

theorem a_lowerPeriodic (i : c.Core) (x y : Bits n) :
    AnalyticAt ℂ (fun κ =>
      (c.lowerTwist i • c.lowerPass (1 : Equiv.Perm (Fin n)) i i κ) x y) 0 :=
  analyticAt_const.mul (c.a_lowerPass 1 i i x y)

theorem a_lowerOpen (i j : c.Core) (x y : Bits n) :
    AnalyticAt ℂ (fun κ : ℂ =>
      (c.lowerMobile i j κ • (c.lowerPass (Fin.revPerm (n:=n)) i j κ *
        c.lowerPass (1 : Equiv.Perm (Fin n)) j i κ) : Product.Physical n) x y) 0 :=
  (c.a_lowerMobile i j).mul (Finset.analyticAt_fun_sum _ fun u _ =>
    (c.a_lowerPass Fin.revPerm i j x u).mul (c.a_lowerPass 1 j i u y))

theorem a_lowerTrace (x y : Bits n) :
    AnalyticAt ℂ (fun κ => c.lowerTrace n κ x y) 0 := by
  cases hp : c.per
  · simp only [lowerTrace,hp,Bool.false_eq_true,ite_false,Matrix.sum_apply]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      Finset.analyticAt_fun_sum _ fun j _ => c.a_lowerOpen i j x y
  simp only [lowerTrace,hp,ite_true,Matrix.sum_apply]
  exact Finset.analyticAt_fun_sum _ fun i _ => c.a_lowerPeriodic i x y

theorem diff_lowerTrace (x y : Bits n) :
    DifferentiableAt ℂ (fun κ => c.lowerTrace n κ x y) 0 :=
  (c.a_lowerTrace x y).differentiableAt

#print axioms XXZ.StringsIX.Resonance.Model.lowerTwist_eq
#print axioms XXZ.StringsIX.Resonance.Model.lowerWeight_arc
#print axioms XXZ.StringsIX.Resonance.Model.lowerMobile_zero
#print axioms XXZ.StringsIX.Resonance.Model.a_lowerMobile
#print axioms XXZ.StringsIX.Resonance.Model.a_lowerTrace
end XXZ.StringsIX.Resonance.Model
end
