import StringsIX.SeamIXCharge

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

theorem Related.mul (h : Related α A B) (h' : Related α U V) :
    Related α (A*U) (B*V) := by
  induction h with
  | add _ _ i j =>
    rw [add_mul,add_mul]
    exact i.add j
  | smul _ c i =>
    rw [smul_mul_assoc,smul_mul_assoc]
    exact i.smul c
  | congr _ ha hb i =>
    exact i.congr (ha.mono fun R h => by rw [Pi.mul_apply,Pi.mul_apply,h])
      (hb.mono fun R h => by rw [Pi.mul_apply,Pi.mul_apply,h])
  | elem P Q r v hp hq hg =>
    induction h' with
    | add _ _ i j =>
      rw [mul_add,mul_add]
      exact i.add j
    | smul _ c i =>
      rw [mul_smul_comm,mul_smul_comm]
      exact i.smul c
    | congr _ ha hb i =>
      exact i.congr (ha.mono fun R h => by rw [Pi.mul_apply,Pi.mul_apply,h])
        (hb.mono fun R h => by rw [Pi.mul_apply,Pi.mul_apply,h])
    | elem S T r' w hs ht hg' =>
      refine (Related.elem (P*S) (Q*T) (r+r') (v*w) (hp.mul hs) (hq.mul ht)
        (hg.mul hg')).congr ?_ ?_
      · rw [←scale_mul]
        exact (atom_mul hq hs _ _).mono fun _ h => h.symm
      · rw [show diagonal (v*w) = diagonal v * diagonal w from (diagonal_mul_diagonal v w).symm]
        exact (atom_mul hq hs _ _).mono fun _ h => h.symm

theorem Related.real (h : Related α A B) (c : ℝ) : Related α (c • A) (c • B) := by
  have he (X : JointOp d) : c • X = (c:ℂ) • X := by
    ext R i j
    simp [Complex.real_smul]
  rw [he,he]
  exact h.smul _

theorem related_sum {ι : Type} (s : Finset ι) (F G : ι → JointOp d)
    (h : ∀ i ∈ s, Related α (F i) (G i)) :
    Related α (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using related_zero α
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem neutral_left (hp : Side false P) (hg : Grade P 0) :
    Related α (up d P) (up d P) := by
  have h := Related.elem (α:=α) P 1 0 1 hp (side_one _) hg
  rw [scale_zero,diagonal_one'] at h
  exact h.congr (Eventually.of_forall fun n => by simp [atom,up,second_one])
    (Eventually.of_forall fun n => by simp [atom,up,second_one])

theorem neutral_right (hq : Side true Q) :
    Related α (up d Q) (up d Q) := by
  have h := Related.elem (α:=α) 1 Q 0 1 (side_one _) hq grade_one
  rw [scale_zero,diagonal_one'] at h
  exact h.congr (Eventually.of_forall fun n => by simp [atom,up,second_one])
    (Eventually.of_forall fun n => by simp [atom,up,second_one])

#print axioms Related.mul
#print axioms related_sum
#print axioms neutral_left
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
