import StringsIX.CenterResult
import AnnalsGibbs.ShiftResult

/-! Cutting a word at a single site. For the operator norm this costs
nothing, for either thermal norm it costs just the square root of the
free-state comparison constant. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Filter hiding join
variable {S : Product.State} {B C K : ℝ}


def embL (r : Bool) (n m : ℕ) : Physical n →⋆ₙₐ[ℂ] Physical (n+m) where
  toFun A := join r A (1:Physical m)
  map_zero' := by ext i j; simp [join]
  map_add' A B := by ext i j; simp [join,add_mul]
  map_mul' A B := by simp [join_mul]
  map_star' A := by simp only [Matrix.star_eq_conjTranspose,join_adjoint,conjTranspose_one]
  map_smul' t A := by
    ext i j
    simp only [join,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
    rw [show (MonoidHom.id ℂ) t = t from rfl,mul_assoc]

def embR (r : Bool) (n m : ℕ) : Physical m →⋆ₙₐ[ℂ] Physical (n+m) where
  toFun A := join r (1:Physical n) A
  map_zero' := by ext i j; simp [join]
  map_add' A B := by ext i j; simp [join,mul_add]
  map_mul' A B := by simp [join_mul]
  map_star' A := by simp only [Matrix.star_eq_conjTranspose,join_adjoint,conjTranspose_one]
  map_smul' t A := by
    ext i j
    simp only [join,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
    rw [show (MonoidHom.id ℂ) t = t from rfl,mul_left_comm]

theorem norm_join (r : Bool) (A : Physical n) (B : Physical m) :
    ‖join r A B‖ ≤ ‖A‖ * ‖B‖ := by
  have e : join r A B = embL r n m A * embR r n m B := by
    change _ = join r A (1:Physical m) * join r (1:Physical n) B
    rw [join_mul,mul_one,one_mul]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul
    (NonUnitalStarAlgHom.norm_apply_le (embL r n m) A)
    (NonUnitalStarAlgHom.norm_apply_le (embR r n m) B) (norm_nonneg _) (norm_nonneg _))

theorem weighted_cut (hk : 0 ≤ K) (h : Cut S K) (r : Bool) (A : Physical n) (B : Physical m) :
    freeNorm S (join r A B) ≤ √K * freeNorm S A * freeNorm S B := by
  refine (Real.sqrt_le_sqrt (h r n m A B)).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg hk (weighted_nonneg _ _)),Real.sqrt_mul hk]
  rfl

structure Control (S : Product.State) (A : Physical n) (B C : ℝ) : Prop where
  op : ‖A‖ ≤ B
  forward : freeNorm S A ≤ C
  backward : freeNorm S Aᴴ ≤ C

theorem Control.bound {A : Physical n} (h : Control S A B C) : 0 ≤ B :=
  (norm_nonneg _).trans h.op
theorem Control.cost {A : Physical n} (h : Control S A B C) : 0 ≤ C :=
  (Real.sqrt_nonneg _).trans h.forward

theorem Control.attach {A : Physical n} {Y : Physical m} {D E : ℝ}
    (hA : Control S A B C) (hY : Control S Y D E) (hk : 0 ≤ K) (h : Cut S K) (r : Bool) :
    Control S (join r A Y) (B*D) (√K*C*E) := by
  refine ⟨(norm_join r A Y).trans (mul_le_mul hA.op hY.op (norm_nonneg _) hA.bound),?_,?_⟩
  · exact (weighted_cut hk h r A Y).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hA.forward (Real.sqrt_nonneg _))
      hY.forward (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hA.cost))
  rw [join_adjoint]
  exact (weighted_cut hk h r Aᴴ Yᴴ).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hA.backward (Real.sqrt_nonneg _))
    hY.backward (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hA.cost))

theorem Control.sum {ι : Type} [Fintype ι] {A : ι → Physical n}
    (hC : 0 ≤ C) (h : ∀ i, Control S (A i) B C) :
    Control S (∑ i, A i) (Fintype.card ι * B) (Fintype.card ι * C) := by
  refine ⟨(norm_sum_le _ _).trans ?_,ScalarQuotient.freeNorm_sum _ hC (fun i => (h i).forward),?_⟩
  · simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).op)
  rw [Matrix.conjTranspose_sum]
  exact ScalarQuotient.freeNorm_sum _ hC (fun i => (h i).backward)

#print axioms Control.attach
#print axioms Control.sum
end XXZ.StringsIX.Resonance.Model
end
