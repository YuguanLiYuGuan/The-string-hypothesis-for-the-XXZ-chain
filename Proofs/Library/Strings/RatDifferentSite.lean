import StringsIX.RatDifferentResidue
import StringsIX.RatDifferentPower
import AnnalsGibbs.QWeights
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The same one-site proof works for all three weights of Section 1,
with φ(z) = s(z/2) and [1] = s(η). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}

def phi (W : Q.Weights) (z : ℂ) := W.s (z/2)
def plus (W : Q.Weights) (z : ℂ) := site (phi W) W.η (W.s W.η) (z+W.η)
def minus (W : Q.Weights) (z : ℂ) := site (phi W) W.η (W.s W.η) (z-W.η)
def gap (W : Q.Weights) (b z : ℂ) := exp (b * (plus W z - minus W z))

theorem phi_deriv (W : Q.Weights) (z : ℂ) : HasDerivAt (phi W) (W.c (z/2) * (1/2)) z :=
  (W.deriv (z/2)).comp z ((hasDerivAt_id' z).div_const 2)

theorem phi_analytic (W : Q.Weights) (z : ℂ) : AnalyticAt ℂ (phi W) z :=
  Differentiable.analyticAt (fun w => (phi_deriv W w).differentiableAt) z

theorem opposite_residues (W : Q.Weights) (hw : W.s W.η ≠ 0) :
    Res (plus W) (-(W.s W.η)) ∧ Res (minus W) (W.s W.η) := by
  refine site_residues (W.s W.η) (phi_analytic W 0) ?_ ?_ (phi_analytic W _) (phi_analytic W _) ?_ ?_
  · simpa [phi] using W.zero
  · rw [(phi_deriv W 0).deriv,zero_div,W.one]
    norm_num
  · rw [phi,show 2 * W.η / 2 = W.η by ring]
    exact hw
  rw [phi,show -(2 * W.η) / 2 = -W.η by ring,W.symm.odd_s]
  exact neg_ne_zero.mpr hw

theorem gap_independent (W : Q.Weights) (hw : W.s W.η ≠ 0) (hb : b ≠ 0) :
    PowerIndependent (gap W b) := by
  obtain ⟨hp,hm⟩ := opposite_residues W hw
  exact exponential_difference (f:=plus W) (g:=minus W) hb (neg_ne_zero.mpr hw) hp
    (by rw [neg_neg]; exact hm)

#print axioms XXZ.AnnalsGibbs.Distinct.phi_deriv
#print axioms XXZ.AnnalsGibbs.Distinct.phi_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.opposite_residues
#print axioms XXZ.AnnalsGibbs.Distinct.gap_independent
end XXZ.AnnalsGibbs.Distinct
end
