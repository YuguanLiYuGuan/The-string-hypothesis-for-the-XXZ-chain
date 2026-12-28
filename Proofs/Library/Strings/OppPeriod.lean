import StringsIX.OppTwist
import StringsIX.OppSpin

/-! The differentiated periodic product as a sum over the two
auxiliary indices. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Product.ScalarQuotient Product.PassNorm
open Complex Matrix Finset Filter WithLp
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1050000
variable {M L : ℕ}


theorem twist_diff (M L : ℕ) (η u G : ℂ) (φ : ℝ) (x y : Bits L) :
    DifferentiableAt ℂ (fun z => twistPass M L η u G z φ x y) 0 := by
  simp only [periodic_expansion,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact DifferentiableAt.fun_sum (fun i _ => (pair_diff M L η u G 1 i i x y).const_mul _)

theorem twist_diff_sum (M L : ℕ) (η u G d : ℂ) (φ : ℝ) :
    derivM (fun z => twistPass M L η u G z φ) -
      ((L:ℂ)*d) • twistPass M L η u G 0 φ =
      ∑ i, twistW M φ i • Opp.error M L η u G d 1 i i := by
  let A := fun (i : DoubleIndex M M) (z : ℂ) => twistW M φ i • Opp.pair M L η u G z 1 i i
  have hd (i x y) : DifferentiableAt ℂ (fun z => A i z x y) 0 :=
    (pair_diff M L η u G 1 i i x y).const_mul _
  have e : (fun z => twistPass M L η u G z φ) = fun z => ∑ i, A i z :=
    funext fun z => periodic_expansion M L η u G z φ
  rw [e,derivM_sum A hd,periodic_expansion,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [Opp.error,smul_sub,smul_comm ((L:ℂ)*d)]
  congr 1
  ext x y
  exact ((pair_diff M L η u G 1 i i x y).hasDerivAt.const_mul (twistW M φ i)).deriv

#print axioms twist_diff
#print axioms twist_diff_sum
end XXZ.StringsIX.Resonance.Opp

namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix
set_option maxHeartbeats 700000
variable (c : Model)

def oppG := Spin.scalar (c.s-1) (anisotropy c.t) (c.w/2)

theorem opposite_periodic (hp : c.per) (z : ℂ) :
    c.oppositeSpin z =
      Opp.twistPass (c.s-1) c.L (anisotropy c.t) (c.w/2) c.oppG z c.b := by
  have h (j) : c.h (0,0) j = Twisted.edge c.t c.b c.L (c.w/2) j := by
    have e := c.h_at c.t 0 j
    rw [atW0,hp,if_pos rfl,x0] at e
    exact e
  have a : c.x (z/2) = c.w/2 + z/4 := by unfold x; ring
  have b : c.x (-z/2) = c.w/2 - z/4 := by unfold x; ring
  have d : c.s-1+1 = c.s := by have := c.hs; omega
  simp only [oppositeSpin,fullFusion,hp,ite_true,nodeDen,h,a,b,oppG,
    Opp.periodic_normalized,d]

theorem opposite_periodic_diff (hp : c.per) (x y : Bits c.L) :
    DifferentiableAt ℂ (fun z => c.oppositeSpin z x y) 0 := by
  simp only [c.opposite_periodic hp]
  exact Opp.twist_diff ..

def opposite_error (d : ℂ) := derivM c.oppositeSpin -
  (c.multiplicity*(c.L:ℂ)*d) • c.oppositeSpin 0

theorem periodic_error (hp : c.per) (d : ℂ) :
    c.opposite_error d =
      ∑ i, Opp.twistW (c.s-1) c.b i •
        Opp.error (c.s-1) c.L (anisotropy c.t) (c.w/2) c.oppG d 1 i i := by
  have h := funext (c.opposite_periodic hp)
  rw [opposite_error,multiplicity,hp,if_pos rfl,one_mul,h]
  exact Opp.twist_diff_sum ..

#print axioms opposite_periodic
#print axioms opposite_periodic_diff
#print axioms periodic_error
end XXZ.StringsIX.Resonance.Model
end
