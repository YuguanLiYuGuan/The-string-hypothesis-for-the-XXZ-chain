import StringsIX.CumulIXEcho
import StringsIX.CumulIXRemainder

/-! First equation in (cumulant). The left side is the mixed derivative
of the physical quantum transfer matrix eigenvalue. The right side uses
the pressure defined by the free chains. The only analytic input beyond
finite-volume identities is a uniform Taylor error for product-state
exponential moments. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}
open Bethe Gibbs
variable {W : Q.Weights} {Δ : ℝ}

theorem values_stable (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) :
    ∀ k, ∀ᶠ L in atTop, values (finite z Δ L) k = coefficient hW hw z k := by
  intro k
  filter_upwards [eventually_ge_atTop 2,eventually_gt_atTop k] with L hL hk
  exact periodic_exact hW hw hΔ z hL hk

theorem coefficient_zero (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) :
    coefficient hW hw z 0 = Real.log (spinSum z) := by
  rw [coefficient,show (univ : Finset (Fin 0)) = ∅ by simp]
  rw [Jets.empty]
  rw [leading_zero,Complex.ofReal_log (spinSum_pos z).le]

theorem cumulant (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (h : UniformRemainder (echo W z)) :
    AnalyticAt ℝ (limit z Δ) 0 ∧
      ∀ n, iteratedDeriv n (limit z Δ) 0 = coefficient hW hw z n :=
  identify_of_remainder h (affine hW hw hΔ z) (values_stable hW hw hΔ z) (finite_limit z Δ)

theorem periodic_convergence (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (h : UniformRemainder (echo W z)) (n : ℕ) :
    Tendsto (fun L => iteratedDeriv n (finite z Δ L) 0) atTop
      (𝓝 (iteratedDeriv n (limit z Δ) 0)) := by
  rw [(cumulant hW hw hΔ z h).2 n]
  exact tendsto_const_nhds.congr' ((values_stable hW hw hΔ z n).mono fun _ he => he.symm)

def p (z Δ : ℝ) (b : ℝ) := (Bond.pressure b Δ z : ℂ)

theorem offset_analytic (Δ : ℝ) : AnalyticAt ℝ (fun b : ℝ => (b:ℂ)*Δ) 0 :=
  (Complex.ofRealCLM.analyticAt _).mul analyticAt_const

theorem offset_deriv (Δ : ℝ) (n : ℕ) :
    iteratedDeriv n (fun b : ℝ => (b:ℂ)*Δ) 0 = if n=1 then (Δ:ℂ) else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have hd : deriv (fun b : ℝ => (b:ℂ)*Δ) = fun _ => (Δ:ℂ) := by
      funext b
      have he : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 b := by
        simpa only [Complex.ofReal_one] using! (hasDerivAt_id' b).ofReal_comp
      rw [(he.mul_const (Δ:ℂ)).deriv,one_mul]
    rw [iteratedDeriv_succ',hd,iteratedDeriv_const]
    simp

theorem p_analytic (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (h : UniformRemainder (echo W z)) :
    AnalyticAt ℝ (p z Δ) 0 := by
  have hp := (cumulant hW hw hΔ z h).1.sub (offset_analytic Δ)
  have he : limit z Δ - (fun b : ℝ => (b:ℂ)*Δ) = p z Δ := by
    funext b
    rw [Pi.sub_apply,limit,add_sub_cancel_right]
    rfl
  rwa [he] at hp

theorem pressure_deriv (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (h : UniformRemainder (echo W z)) (n : ℕ) :
    iteratedDeriv n (p z Δ) 0 + (if n=1 then (Δ:ℂ) else 0) =
      coefficient hW hw z n := by
  have hp := p_analytic hW hw hΔ z h
  rw [← offset_deriv,← iteratedDeriv_fun_add hp.contDiffAt (offset_analytic Δ).contDiffAt]
  exact (cumulant hW hw hΔ z h).2 n

theorem mixed_pressure (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (h : UniformRemainder (echo W z)) (n : ℕ) :
    Jets.mixed direction univ (fun b => log (leading hW hw z n b)) 0 =
      iteratedDeriv n (fun b : ℝ => (Bond.pressure b Δ z : ℂ)+(b:ℂ)*Δ) 0 :=
  ((cumulant hW hw hΔ z h).2 n).symm

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.values_stable
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.coefficient_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.cumulant
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.periodic_convergence
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.offset_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.offset_deriv
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.p_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.pressure_deriv
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.mixed_pressure
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end
