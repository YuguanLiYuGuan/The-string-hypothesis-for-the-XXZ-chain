import StringsIX.CoreSelected
import StringsIX.SpinImpAnalytic

/-! The physical returns as functions of the absolute spectral parameter u.
The auxiliary angle displacement κ is differentiated first, at zero.
The local square root is fixed at sinh(u/2), independently at each u. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open Filter hiding join
open Centered Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

variable (c : Model) {u : ℂ}

/-- Outside the domain of interest the value on the imaginary axis
is immaterial. This definition preserves the types of all site indices. -/
def returnModel (u : ℂ) : Model :=
  { c with w := (if u.re ≠ 0 then u else c.w), hw := by split; assumption; exact c.hw }

theorem returnModel_eq (hu : u.re ≠ 0) :
    c.returnModel u = c.onStrip u hu := by
  simp [returnModel,onStrip,hu]

theorem returnModel_w (hu : u.re ≠ 0) : (c.returnModel u).w = u := ite_eq_left hu

def returnRegion (c : Model) : Set ℂ :=
  {u | u.re ≠ 0 ∧ |u.im - Real.pi| < Real.pi / (c.s:ℝ)}

theorem returnRegion_open : IsOpen c.returnRegion :=
  (isOpen_ne_fun continuous_re continuous_const).inter
    (isOpen_lt (continuous_im.sub continuous_const).abs continuous_const)

theorem returnModel_strip (hc : c.p.Coprime c.s) (hu : u ∈ c.returnRegion) :
    (c.returnModel u).strip :=
  ⟨hc,by rw [c.returnModel_w hu.1]; exact hu.2⟩

attribute [local fun_prop] AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.fstA
  AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.sndA

theorem local_joint_analytic (hu : u.re ≠ 0) (xy : Letter) (i j : c.Height) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => (c.returnModel p.2).localBlock xy p.1 i j) (0,u) := by
  have hu' : sinh (u/2) ≠ 0 := by
    have h := (c.returnModel u).bulk_ne
    rwa [c.returnModel_w hu] at h
  let ratio := fun p : ℂ × ℂ => sinh ((p.2-p.1)/2) / sinh (p.2/2)
  let scale' := fun p : ℂ × ℂ => sinh (p.2/2) * exp (log (ratio p)/2)
  have hs : AnalyticAt ℂ (fun p : ℂ × ℂ => sinh (p.2/2)) (0,u) := by fun_prop
  have hr : AnalyticAt ℂ ratio (0,u) := by
    unfold ratio
    exact (show AnalyticAt ℂ (fun p : ℂ × ℂ => sinh ((p.2-p.1)/2)) (0,u) by
      fun_prop).div hs hu'
  have h1 : ratio (0,u) = 1 := by simp [ratio,div_self hu']
  have hd : AnalyticAt ℂ scale' (0,u) :=
    hs.mul (((hr.clog (by rw [h1]; exact one_mem_slitPlane)).div_const (c:=(2:ℂ))).cexp)
  have hne : scale' (0,u) ≠ 0 := by simpa [scale',h1] using hu'
  have hb : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      block c.s (c.eta p.1) ((p.2-p.1)/2) xy.1 xy.2 i j) (0,u) := by
    simp only [block,Spin.L,Matrix.of_apply,Spin.S,Spin.p,eta]
    fun_prop
  apply ((hd.inv hne).mul hb).congr
  have hx : ContinuousAt (fun p : ℂ × ℂ => p.2.re) (0,u) := by fun_prop
  filter_upwards [hx.eventually_ne hu] with p hp
  simp only [localBlock,scale,scaleRatio,c.returnModel_w hp]
  rfl

theorem local_origin_analytic (hu : u.re ≠ 0) (xy : Letter) (i j : c.Height) :
    AnalyticAt ℂ (fun v => (c.returnModel v).localBlock xy 0 i j) u :=
  (c.local_joint_analytic hu xy i j).comp (f:=fun v : ℂ => (0,v)) (by fun_prop)

theorem local_deriv_analytic (hu : u.re ≠ 0) (xy : Letter) (i j : c.Height) :
    AnalyticAt ℂ (fun v => derivM ((c.returnModel v).localBlock xy) i j) u :=
  AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.analytic_partial (c.local_joint_analytic hu xy i j)

theorem inside_run_analytic (hu : u.re ≠ 0) (a : Bool) (w : List Letter) (i j : c.Height) :
    AnalyticAt ℂ (fun v => run (Returns.inside (c.terminal a) (c.terminal (!a))
      (origin (c.returnModel v).localBlock)) w i j) u := by
  induction w generalizing i with
  | nil => exact analyticAt_const
  | cons xy w ih =>
    simp only [run_cons,Matrix.mul_apply]
    refine Finset.analyticAt_fun_sum _ fun k _ => AnalyticAt.mul ?_ (ih k)
    simp only [Returns.inside,Matrix.of_apply,origin]
    by_cases h : i = c.terminal a ∨ i = c.terminal (!a)
    · simp only [ite_eq_left h]; exact analyticAt_const
    simp only [ite_eq_right h]
    exact c.local_origin_analytic hu xy i k

theorem O_analytic (hu : u.re ≠ 0) (a : Bool) (n : ℕ) (x y : Bits n) :
    AnalyticAt ℂ (fun v => (c.returnModel v).O a n x y) u := by
  change AnalyticAt ℂ (fun v : ℂ => (c.returnModel v).Eword a (letters 1 x y) *
    Returns.scalar (c.inputD a) (letters 1 x y)) u
  refine AnalyticAt.mul ?_ analyticAt_const
  cases letters 1 x y with
  | nil => exact analyticAt_const
  | cons xy w =>
    simp only [Eword,Returns.E,Matrix.mul_apply]
    change AnalyticAt ℂ (fun v => ∑ k : c.Height,
      derivM ((c.returnModel v).localBlock xy) (c.terminal a) k *
      run (Returns.inside (c.terminal a) (c.terminal (!a))
        (origin (c.returnModel v).localBlock)) w k (c.terminal a)) u
    refine Finset.analyticAt_fun_sum (univ : Finset c.Height) fun k _ => ?_
    exact (c.local_deriv_analytic hu xy
      (c.terminal a) k).mul (c.inside_run_analytic hu a w k (c.terminal a))

#print axioms XXZ.StringsIX.Resonance.Model.local_joint_analytic
#print axioms XXZ.StringsIX.Resonance.Model.O_analytic
end XXZ.StringsIX.Resonance.Model
end
