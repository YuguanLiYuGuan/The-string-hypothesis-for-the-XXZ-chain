import StringsIX.SeamIXProduct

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

variable {R m d : ℕ} {W : Q.Weights} {b z Δ : ℝ} {y : ℂ}

open Metric

namespace Seam
variable {α : Fin d → ℂ} {A B U V : JointOp d} {P Q : ChainOp} {r s : ℝ}

theorem related_site (α : Fin d → ℂ) (p : Bool) (i : ℕ) (a : Bool) :
    Related α (up d (unitAt p i a a)) (up d (unitAt p i a a)) := by
  cases p
  · exact neutral_left (side_site false i a a) (by simpa using grade_site i a a)
  exact neutral_right (side_site true i a a)

theorem related_sz (α : Fin d → ℂ) (p : Bool) (i : ℕ) :
    let A := up d (fun R => Sz R (site p i R))
    Related α A A := by
  have he : ∀ᶠ R in atTop,
      ((1/2:ℝ) • (up d (unitAt p i false false) - up d (unitAt p i true true))) R =
        up d (fun N => Sz N (site p i N)) R := by
    filter_upwards with R
    ext x u
    by_cases h : x.2=u.2 <;> simp [up,unitAt,Sz,extend,Matrix.blockDiagonal_apply,h]
  exact (((related_site α p i false).sub (related_site α p i true)).real (1/2)).congr he he

theorem related_exchange (α : Fin d → ℂ) (p : Bool) (i j : ℕ) (a b : Bool) :
    let A := up d (unitAt p i a b) * up d (unitAt p j b a)
    Related α A A := by
  have he : up d (unitAt p i a b) * up d (unitAt p j b a) =
      up d (unitAt p i a b * unitAt p j b a) := by
    funext R
    rw [Pi.mul_apply,up,up,up,Pi.mul_apply,extend_mul]
  dsimp only
  rw [he]
  have hp := (side_site p i a b).mul (side_site p j b a)
  cases p
  · have hh := (grade_site i a b).mul (grade_site j b a)
    rw [show spinZ a - spinZ b + (spinZ b - spinZ a) = 0 by ring] at hh
    exact neutral_left hp hh
  exact neutral_right hp

theorem related_pair (α : Fin d → ℂ) (p : Bool) (i j : ℕ) (Δ : ℝ) :
    let A := up d (fun R => Gibbs.Bond.pair 1 Δ 0 R (site p i R) (site p j R))
    Related α A A := by
  have h1 := (related_exchange α p i j false true).smul (star (Gibbs.Bond.phase 0))
  have h2 := (related_exchange α p i j true false).smul (Gibbs.Bond.phase 0)
  have h3 := (((related_sz α p i).mul (related_sz α p j)).sub
    ((related_one α).real (1/4))).real (2*Δ)
  refine ((h1.add h2).add h3).congr ?_ ?_
  all_goals
    filter_upwards with R
    simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,
      up,unitAt,Gibbs.Bond.pair,one_smul]
    rw [extend_mul,extend_mul,extend_mul]
    rw [← extend_one (D:=Fin d) (I:=Spins R)]
    ext x u
    simp only [extend,Matrix.blockDiagonal_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply]
    split <;> simp

#print axioms related_sz
#print axioms related_exchange
#print axioms related_pair
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
