import StringsIX.HighestIXTrace

/-! The temperature jets of the physical highest weight variation,
including unrestricted return length. -/
noncomputable section
namespace XXZ.StringsIX.TraceLimit
open AnnalsGibbs Gibbs Gibbs.Bond Product Centered Centered.Cluster
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 630000

theorem mean_analytic (P : ChainOp) (b z Δ : ℝ) (n : ℕ) :
    AnalyticAt ℝ (fun t => mean (freeExponent t z Δ n) (P n)) b := by
  have hne (u : ℝ) : part 0 z Δ 1 n u ≠ 0 := by
    rw [part_real]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hf : AnalyticAt ℂ (numerator 0 z Δ 1 P n) (b:ℂ) :=
    (diff_num 0 z Δ 1 P n).differentiableOn.analyticAt (Filter.univ_mem)
  have hg : AnalyticAt ℂ (part 0 z Δ 1 n) (b:ℂ) :=
    (diff_num 0 z Δ 1 1 n).differentiableOn.analyticAt (Filter.univ_mem)
  refine ((hf.div hg (hne b)).restrictScalars.comp (Complex.ofRealCLM.analyticAt _)).congr ?_
  filter_upwards with u
  change numerator 0 z Δ 1 P n u / part 0 z Δ 1 n u = _
  rw [num_real,mul_div_cancel_right₀ _ (hne u),one_mul,zero_add]

theorem analytic_translates (c : Resonance.Model) (a : Bool) (b z Δ : ℝ) (n : ℕ) :
    AnalyticAt ℝ (fun t =>
      ∑ k ∈ range n, density t z Δ (c.localOps false a) k n) b := by
  let X : ChainOp := fun i => c.returnOp a (1 : Equiv.Perm (Fin i))
  have he : (fun t => ∑ k ∈ range n, density t z Δ (c.localOps false a) k n) =
      fun t => mean (freeExponent t z Δ n) (X n)/(n:ℂ) :=
    funext fun t => (c.return_mean_sum t z Δ n a).symm
  rw [he]
  exact (mean_analytic X b z Δ n).div_const

#print axioms mean_analytic
#print axioms analytic_translates
end XXZ.StringsIX.TraceLimit

namespace XXZ.StringsIX.Resonance.Opp.Absolute
open MeasureTheory Filter Set Complex Finset
open AnnalsGibbs Model Resonance.Opp.Primitive
open scoped Topology
set_option maxHeartbeats 750000
variable {c : Model} {z b : ℝ} {u : ℂ} {W : ℝ → ℝ → ℝ}

def physicalOdd (c : Model) (u : ℂ) (z : ℝ) (n : ℕ) :=
  (c.returnModel (Primitive.shift Real.pi u)).oddFirst z (Real.cos c.t) n

theorem highest_coeff (c : Model) (u : ℂ) (b z : ℝ) (n m : ℕ) :
    iteratedDeriv m (physicalOdd c u z n) b =
      iteratedDeriv m (translatesMean c u z false n n) b -
      iteratedDeriv m (translatesMean c u z true n n) b := by
  let d := c.returnModel (Primitive.shift Real.pi u)
  have he : physicalOdd c u z n =
      fun t => translatesMean c u z false n n t - translatesMean c u z true n n t :=
    funext fun t => d.oddFirst_eq t z (Real.cos c.t) n
  have h (a : Bool) : ContDiffAt ℝ m (translatesMean c u z a n n) b :=
    (TraceLimit.analytic_translates d a b z (Real.cos c.t) n).contDiffAt
  rw [he]
  exact iteratedDeriv_sub (h false) (h true)

theorem highest_limit (hs : c.strip) (hu : u ∈ band (Real.pi/c.s))
    (hc : BergamaschiChen (linkTemperature b z (Real.cos c.t))) (m : ℕ) :
    Tendsto (fun n => iteratedDeriv m (physicalOdd c u z n) b)
      atTop (𝓝 (iteratedDeriv m (fun t => returns c t z u) b)) := by
  simp_rw [highest_coeff]
  exact temperature_coeff hs hu hc (l:=fun n => n) tendsto_id m

theorem from_highest_coefficients (hs : c.strip)
    (hc : ∀ t : ℝ, BergamaschiChen (linkTemperature t z (Real.cos c.t)))
    (hw : ∀ t, Integrable (W t))
    (ha : ∀ x : ℝ, x ≠ 0 → AnalyticOnNhd ℝ
        (fun t => Odd.value (c.s/2) (W t) x) Set.univ)
    (hcoef : ∀ (x : ℝ), x ≠ 0 → ∀ m : ℕ,
      Tendsto (fun n => iteratedDeriv m (physicalOdd c x z n) 0)
        atTop (𝓝 (iteratedDeriv m (fun t => Odd.value (c.s/2) (W t) x) 0)))
    (b : ℝ) (hu : u ∈ band (Real.pi/c.s)) :
    returns c b z u = Odd.value (c.s/2) (W b) u := by
  apply from_spatial_coefficients hs hc hw ha _ b hu
  intro x hx m
  refine ⟨fun n => n,tendsto_id,?_⟩
  simpa only [highest_coeff] using hcoef x hx m

#print axioms highest_coeff
#print axioms highest_limit
#print axioms from_highest_coefficients
end XXZ.StringsIX.Resonance.Opp.Absolute
end
