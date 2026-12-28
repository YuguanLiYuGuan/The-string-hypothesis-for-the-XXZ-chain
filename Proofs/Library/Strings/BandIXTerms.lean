import StringsIX.SeamIXHot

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

inductive Word (r : Bool) (k : ℕ) : ChainOp → Prop where
  | one : Word r k 1
  | site {i : ℕ} (hi : i < k) (a b : Bool) : Word r k (unitAt r i a b)
  | mul {P Q : ChainOp} : Word r k P → Word r k Q → Word r k (P*Q)

theorem Word.mono (hp : Word r k P) (h : k ≤ l) : Word r l P := by
  induction hp with
  | one => exact .one
  | site hi a b => exact .site (hi.trans_le h) a b
  | mul _ _ i j => exact .mul i j

theorem Word.form (hp : Word r k P) (hl : k ≤ l) (m : ℕ) :
    P (l+m) = leftPart r l m (P l) := by
  induction hp with
  | one => exact (map_one _).symm
  | @site i hi a b =>
    have he : XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.site r i l < l := by unfold XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.site; split <;> omega
    simp only [unitAt,left_E _ _ he]
    congr 1
    cases r <;> simp [XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.site,leftStart] <;> omega
  | mul _ _ i j => rw [Pi.mul_apply,Pi.mul_apply,i,j,map_mul]

theorem Word.side (hp : Word r k P) : Side r P :=
  (eventually_ge_atTop k).mono fun _ h => hp.form h

def Small (D : Square (Fin d) ℂ) := ∀ i, ∑ j, ‖D i j‖ ≤ 1

theorem small_one (d : ℕ) : Small (1 : Square (Fin d) ℂ) := by
  intro i
  simp [Matrix.one_apply,apply_ite norm]

theorem small_single (i j : Fin d) : Small (Matrix.single i j (1:ℂ)) := by
  intro p
  by_cases h : i=p <;> simp [Matrix.single_apply,h,apply_ite norm]

theorem Small.mul (h : Small D) (g : Small F) : Small (D*F) := by
  intro i
  simp only [Matrix.mul_apply]
  refine (sum_le_sum fun j _ => (norm_sum_le ..).trans (sum_le_sum fun l _ =>
    norm_mul_le (D i l) (F l j))).trans ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum fun l _ => ?_) (h i)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (norm_nonneg _) (g _)

inductive Bound (k : ℕ) : JointOp d → ℝ → Prop where
  | pure {P Q : ChainOp} {D : Square (Fin d) ℂ} : Word false k P → Word true k Q → Small D → Bound k (atom P Q D) 1
  | zero : Bound k 0 0
  | add {X Y : JointOp d} {x y : ℝ} : Bound k X x → Bound k Y y → Bound k (X+Y) (x+y)
  | smul {X : JointOp d} {x : ℝ} (z : ℂ) : Bound k X x → Bound k (z • X) (‖z‖ * x)
  | weaken {X Y : JointOp d} {x y : ℝ} : Bound k X x → (∀ᶠ n in atTop, X n = Y n) → x ≤ y → Bound k Y y

theorem Bound.nonneg (h : Bound k X x) : 0 ≤ x := by
  induction h with
  | pure => exact zero_le_one
  | zero => exact le_rfl
  | add _ _ ih jh => exact add_nonneg ih jh
  | smul _ _ ih => exact mul_nonneg (norm_nonneg _) ih
  | weaken _ _ h ih => exact ih.trans h

theorem Bound.rise (h : Bound k X x) (hkl : k ≤ l) : Bound l X x := by
  induction h with
  | pure hp hq hs => exact .pure (hp.mono hkl) (hq.mono hkl) hs
  | zero => exact .zero
  | add _ _ i j => exact i.add j
  | smul z _ i => exact .smul z i
  | weaken _ eq le i => exact i.weaken eq le

#print axioms Word.mono
#print axioms Word.form
#print axioms Word.side
#print axioms small_one
#print axioms small_single
#print axioms Small.mul
#print axioms Bound.nonneg
#print axioms Bound.rise
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
