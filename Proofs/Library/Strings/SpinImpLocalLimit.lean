import StringsIX.SpinImpStable
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! One sufficient analytic input to identify the limiting Taylor
coefficients. It is enough to have local uniform convergence of the
physical quotient in a complex neighbourhood of zero. On the real
axis the continuation of its limit is a separate condition. -/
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

def ratioC (W : Q.Weights) (z : ℝ) (R m : ℕ) (y : ℂ) (w : ℂ) :=
  partitionC (J W y) (gibbs (jointField R m z)) w /
  partitionC (ordinaryJ W) (gibbs (field R z)) w

theorem ratio_real (W : Q.Weights) (z : ℝ) (R m : ℕ) (y : ℂ) (b : ℝ) :
    Chain.ratio (model W) z R (m+1) y b = ratioC W z R m y b := by
  change Chain.partition (J W y) (jointField R m z) b /
    Chain.partition (ordinaryJ W) (field R z) b = _
  rw [physical_partition _ _ (commute_extra W z R m y),
    physical_partition _ _ (commute_basic W z R)]
  rfl

theorem partition_entire {I : Type} [DecidableEq I] [Fintype I] (A : Square I ℂ)
    (q : I → ℂ) (w : ℂ) : AnalyticAt ℂ (partitionC A q) w := by
  unfold partitionC
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]
  refine Finset.analyticAt_fun_sum _ (fun i _ => analyticAt_const.mul ?_)
  exact Differentiable.analyticAt (fun t => (time_step A i i t).differentiableAt) w

theorem derivative_convergence {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    {U : Set ℂ} (ho : IsOpen U) (h : TendstoLocallyUniformlyOn F f atTop U)
    (ha : ∀ᶠ R in atTop, DifferentiableOn ℂ (F R) U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun R => iteratedDeriv k (F R)) (iteratedDeriv k f) atTop U := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    apply ih.deriv _ ho
    filter_upwards [ha] with R hr
    exact fun w hw => ((analytic_iterate (hr.analyticAt (ho.mem_nhds hw)) k).differentiableAt.differentiableWithinAt)

/-- A sufficient condition stated entirely for the actual finite-volume
partition functions and their limit near zero. -/
def UniformAtZero (W : Q.Weights) (z : ℝ) (m : ℕ) (y : ℂ) (L : ℝ → ℂ) : Prop :=
  ∃ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧ 0 ∈ U ∧
    (fun t : ℝ => f t) =ᶠ[𝓝 (0:ℝ)] L ∧
    (∀ᶠ R in atTop, ∀ w ∈ U, partitionC (ordinaryJ W) (gibbs (field R z)) w ≠ 0) ∧
    TendstoLocallyUniformlyOn (fun R => ratioC W z R m y) f atTop U

theorem UniformAtZero.limit {L : ℝ → ℂ} (H : UniformAtZero W z m y L) (k : ℕ) :
    Tendsto (fun R => iteratedDeriv k (Chain.ratio (model W) z R (m+1) y) 0)
      atTop (𝓝 (iteratedDeriv k L 0)) := by
  obtain ⟨U,f,ho,h0,he,hn,h⟩ := H
  have hd : ∀ᶠ R in atTop, DifferentiableOn ℂ (ratioC W z R m y) U := by
    filter_upwards [hn] with R hr
    intro w hw
    exact (((partition_entire (J W y) (gibbs (jointField R m z)) w).div
      (partition_entire (ordinaryJ W) (gibbs (field R z)) w) (hr w hw)).differentiableAt.differentiableWithinAt)
  have hf := (h.differentiableOn hd ho).analyticAt (ho.mem_nhds h0)
  rw [←he.iteratedDeriv_eq k,restrict_jet hf]
  refine ((derivative_convergence ho h hd k).tendsto_at h0).congr' ?_
  filter_upwards [hd] with R hr
  rw [show Chain.ratio (model W) z R (m+1) y = _ from funext (ratio_real W z R m y),
    restrict_jet (hr.analyticAt (ho.mem_nhds h0))]

theorem bulk_of_uniform (ha : ∀ d y, Good W d y → AnalyticOnNhd ℝ (fun u => P.Z u d y) Set.univ)
    (hz : ∀ u y, P.Z u 0 y = 0)
    (h : ∀ m y, Good W (m+1) y → UniformAtZero W z m y (fun u => P.Z u (m+1) y)) :
    Bulk W P z where
  analytic := ha
  convention := hz
  limit := by
    intro d y hd hy
    cases d with
    | zero => omega
    | succ m => exact (h m y hy).limit

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.ratio_real
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.partition_entire
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.derivative_convergence
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.UniformAtZero.limit
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.bulk_of_uniform
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
