import StringsIX.ImpxIXPhysical
import AnnalsGibbs.CovBond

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

/-- On the first spins the commutator with total Sz has real eigenvalue r.
We allow finitely many chains shorter than the support. -/
def Grade (P : ChainOp) (r : ℝ) : Prop :=
  ∀ᶠ R in atTop, totalSz R * P R - P R * totalSz R = (r:ℂ) • P R

theorem grade_one : Grade 1 0 := by
  filter_upwards with R
  simp

theorem grade_site (i : ℕ) (a b : Bool) :
    Grade (unitAt false i a b) (spinZ a - spinZ b) := by
  filter_upwards [eventually_gt_atTop i] with R hR
  exact E_charge (⟨i,hR⟩ : Fin R) a b

theorem Grade.mul (h : Grade P r) (h' : Grade Q s) : Grade (P*Q) (r+s) := by
  filter_upwards [h,h'] with R hp hq
  rw [Pi.mul_apply,Complex.ofReal_add,add_smul,←smul_mul_assoc,←mul_smul_comm,
    ←hp,←hq,sub_mul,mul_sub]
  simp only [Matrix.mul_assoc]
  abel

def scale (α : Fin d → ℂ) (r : ℝ) (v : Fin d → ℂ) : Fin d → ℂ :=
  fun j => Complex.exp (α j*r)*v j

theorem scale_mul (α : Fin d → ℂ) (r s : ℝ) (v w : Fin d → ℂ) :
    diagonal (scale α r v) * diagonal (scale α s w) = diagonal (scale α (r+s) (v*w)) := by
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [scale,Pi.mul_apply,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

theorem scale_zero (α : Fin d → ℂ) (v : Fin d → ℂ) : scale α 0 v = v := by
  ext i
  simp [scale]

/-- Relate an observable with the extra diagonal twist to the same
observable without the twist. Only one of the two ends is twisted. -/
inductive Related (α : Fin d → ℂ) : JointOp d → JointOp d → Prop
  | elem (P Q : ChainOp) (r : ℝ) (v : Fin d → ℂ)
      (hp : Side false P) (hq : Side true Q) (hg : Grade P r) :
      Related α (atom P Q (diagonal (scale α r v))) (atom P Q (diagonal v))
  | add {A B U V : JointOp d} : Related α A B → Related α U V → Related α (A+U) (B+V)
  | smul {A B : JointOp d} : Related α A B → ∀ c : ℂ, Related α (c • A) (c • B)
  | congr {A B U V : JointOp d} : Related α A B → (∀ᶠ R in atTop, A R = U R) →
      (∀ᶠ R in atTop, B R = V R) → Related α U V

theorem related_one (α : Fin d → ℂ) : Related α 1 1 := by
  have h := Related.elem (α:=α) 1 1 0 1 (side_one _) (side_one _) grade_one
  simpa only [scale_zero,diagonal_one',atom_id] using h

theorem related_zero (α : Fin d → ℂ) : Related α 0 0 := by
  simpa only [zero_smul] using (related_one α).smul 0

theorem Related.sub (h : Related α A B) (h' : Related α U V) :
    Related α (A-U) (B-V) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (h'.smul (-1))

#print axioms grade_site
#print axioms Grade.mul
#print axioms scale_mul
#print axioms related_one
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
