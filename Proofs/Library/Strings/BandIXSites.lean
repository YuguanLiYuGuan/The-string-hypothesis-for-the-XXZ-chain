import StringsIX.BandIXOps

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Metric
namespace SeriesEnd
variable {W : Q.Weights} {b z Δ ρ C K x y : ℝ} {a : ℂ} {d n m k l : ℕ}
variable {r : Bool} {P Q : ChainOp} {D F : Square (Fin d) ℂ} {X Y H : JointOp d}

theorem at_site (d : ℕ) (r : Bool) {i : ℕ} (hi : i < k) (a b : Bool) :
    Bound k (up d (unitAt r i a b)) 1 := by
  cases r
  · exact (Bound.pure (.site hi a b) .one (small_one d)).congr (Eventually.of_forall fun n => by
      simp [atom,up,second_one])
  exact (Bound.pure .one (.site hi a b) (small_one d)).congr (Eventually.of_forall fun n => by
    simp [atom,up,second_one])

theorem at_sz (d : ℕ) (r : Bool) {i : ℕ} (hi : i < k) :
    Bound k (up d (fun R => Sz R (site r i R))) 1 := by
  refine ((((at_site d r hi false false).sub (at_site d r hi true true)).real (1/2)).le (by norm_num)).congr ?_
  filter_upwards with R
  ext x u
  by_cases h : x.2=u.2 <;>
    simp [up,unitAt,Sz,extend,Matrix.blockDiagonal_apply,h]

def pairCost (Δ : ℝ) := ‖star (phase 0)‖ + ‖phase 0‖ + |2*Δ| * (1 + |(1:ℝ)/4|)

theorem at_pair (d : ℕ) (Δ : ℝ) (r s : Bool) {i j : ℕ} (hi : i < k) (hj : j < k) :
    Bound k (up d (fun R => Gibbs.Bond.pair 1 Δ 0 R (site r i R) (site s j R))) (pairCost Δ) := by
  have h1 := ((at_site d r hi false true).mul (at_site d s hj true false)).smul
    (star (phase 0))
  have h2 := ((at_site d r hi true false).mul (at_site d s hj false true)).smul
    (phase 0)
  have h3 := (((at_sz d r hi).mul (at_sz d s hj)).sub
    ((bound_one d k).real (1/4))).real (2*Δ)
  refine (((h1.add h2).add h3).le (by unfold pairCost; norm_num)).congr ?_
  filter_upwards with R
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,
    up,unitAt,Gibbs.Bond.pair,one_smul]
  rw [extend_mul,extend_mul,extend_mul]
  rw [← extend_one (D:=Fin d) (I:=Spins R)]
  ext x u
  simp only [extend,Matrix.blockDiagonal_apply,Matrix.smul_apply, Matrix.add_apply,Matrix.sub_apply]
  split <;> simp

#print axioms at_site
#print axioms at_sz
#print axioms at_pair
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
