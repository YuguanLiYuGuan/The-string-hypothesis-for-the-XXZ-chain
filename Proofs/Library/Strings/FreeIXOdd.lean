import StringsIX.FreeIXResult
import StringsIX.HighestIXJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Fixed Taylor coefficient of the highest weight variation.
The thermodynamic limit of the finite spin traces is unconditional.
For its expression by the derivatives of the infinite return series
we use the specified bounds on real finite intervals. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)



open AnnalsGibbs.Gibbs Charge.Grid
variable {c} {z : ℝ}

def Branch.coefficient (v : Branch c z n) : ℂ :=
  Jets.mixed direction univ (Projected.leading (fun p => log (v.value p))) 0

theorem Branch.odd_trace (v : Branch c z n) (u : Branch c (-z) n)
    (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi) :
    Tendsto (fun L => iteratedDeriv n (c.oddFirst z (Real.cos c.t) L) 0) atTop
      (𝓝 (v.coefficient - u.coefficient)) := by
  have q := (v.free hp hw univ).sub (u.free hp hw univ)
  rw [Finset.card_univ,Fintype.card_fin] at q
  refine q.congr fun L => ?_
  let f (w t : ℝ) :=
    Centered.mean (Bond.freeExponent t w (Real.cos c.t) L) (c.returnOp false 1)
  have h (w : ℝ) : ContDiffAt ℝ n (fun t => f w t / (L:ℂ)) 0 :=
    ((TraceLimit.mean_analytic (fun i => c.returnOp false (1 : Equiv.Perm (Fin i)))
      0 w (Real.cos c.t) L).div_const).contDiffAt
  have he : c.oddFirst z (Real.cos c.t) L =
      fun t => f z t / (L:ℂ) - f (-z) t / (L:ℂ) := by
    funext t
    rw [oddFirst,(c.highestTrace_derivative t z _ _).deriv,
      (c.highestTrace_derivative t (-z) _ _).deriv]
  rw [he]
  have hd := iteratedDeriv_sub (h z) (h (-z))
  rw [iteratedDeriv_div_const,iteratedDeriv_div_const] at hd
  exact hd.symm

#print axioms Branch.odd_trace
end XXZ.StringsIX.Highest
end
