import AnnalsGibbs.OpenReflection

/-! The C B term in the lower diagonal entry is evaluated by moving C
through the return monodromy, before applying it to the vacuum. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ}

variable {l : List (Fin L)} (hl : l.Nodup) (hall : ∀ i, i ∈ l)
variable (η : ℂ) (θ : Fin L → ℂ) (q u : ℂ)

def bulk (θ : Fin L → ℂ) (u : ℂ) := ∏ j, (sinh (u-θ j) * sinh (u+θ j))
def t (η u : ℂ) := sinh (u+u+η)
def r (η u : ℂ) := sinh (u+u+η+η)

theorem lower_b :
    t η u * b q (-u) - sinh η * b q u = sinh (u+u) * b q (-u-η) := by
  rw [show -u-η = -(u+η) by ring]
  simp only [b,t,cosh_neg,sinh_neg,sinh_add,cosh_add]
  linear_combination (cosh u + q * sinh u) * sinh η * cosh_sq_sub_sinh_sq u

theorem upper_b :
    t η u * b q (u+η) + sinh η * b q (-u-η) = r η u * b q u := by
  have h := lower_b η q (-u-η)
  rw [show -(-u-η) = u+η by ring,show u+η-η = u by ring,t,
    show -u-η+(-u-η)+η = -(u+u+η) by ring,show -u-η+(-u-η) = -(u+u+η+η) by ring,
    sinh_neg,sinh_neg] at h
  unfold t r
  linear_combination -h

theorem diagonal (l : List (Fin L)) :
    (monodromy l η θ q u false false =
      b q u • (T l η θ u false false * back l η θ u false false) +
      b q (-u) • (T l η θ u false true * back l η θ u true false)) ∧
    (monodromy l η θ q u true true =
      b q u • (T l η θ u true false * back l η θ u false true) +
      b q (-u) • (T l η θ u true true * back l η θ u true true)) := by
  rw [factor]
  simp only [Matrix.mul_apply (M := T l η θ u * K L η q u),
    Matrix.mul_apply (M := T l η θ u),Fintype.sum_bool]
  simp [K,Block.full,Block.ends,mul_smul_comm,smul_mul_assoc,add_comm]

set_option maxHeartbeats 1000000 in
include hl hall in
theorem vacuum :
    (monodromy l η θ q u false false *ᵥ vac L = (b q u * bulk θ (u+η)) • vac L) ∧
    ((t η u • monodromy l η θ q u true true - sinh η • monodromy l η θ q u false false)
      *ᵥ vac L = (sinh (u+u) * b q (-u-η) * bulk θ u) • vac L) := by
  have h := congrArg (fun X : Pair L => X (false,true) (true,false))
    (mixed hl η θ u u)
  rw [LRL,RLR] at h
  simp [R] at h
  have hr := List.nodup_reverse.mpr hl
  have ha := ABA.vacuum hl hall η θ u
  have hb := ABA.vacuum hr (fun i => by simpa using hall i) η (-θ) u
  have a : T l η θ u false false *ᵥ vac L = (∏ j, sinh (u+η-θ j)) • vac L := ha.1
  have d : T l η θ u true true *ᵥ vac L = (∏ j, sinh (u-θ j)) • vac L := ha.2
  have a' : back l η θ u false false *ᵥ vac L = (∏ j, sinh (u+η+θ j)) • vac L := by
    simpa only [back,T,Block.full,of_apply,ite_true,ite_false,Bool.false_eq_true,Pi.neg_apply,sub_neg_eq_add] using hb.1
  have d' : back l η θ u true true *ᵥ vac L = (∏ j, sinh (u+θ j)) • vac L := by
    simpa only [back,T,Block.full,of_apply,ite_true,ite_false,Bool.false_eq_true,Pi.neg_apply,sub_neg_eq_add] using hb.2
  have c := (vacuum_list hl η θ u).2.2
  have c' : back l η θ u true false *ᵥ vac L = 0 := (vacuum_list hr η (-θ) u).2.2
  obtain ⟨m,n⟩ := diagonal η θ q u l
  have k := congrArg (fun X : Op L => X *ᵥ vac L) h
  simp only [add_mulVec,smul_mulVec,← mulVec_mulVec,a,d,a',d',c,mulVec_smul,mulVec_zero,
    smul_smul,smul_zero,zero_add,add_zero] at k
  rw [m,n,bulk,bulk,Finset.prod_mul_distrib,Finset.prod_mul_distrib,← lower_b η q u, t]
  simp only [sub_mulVec,add_mulVec,smul_mulVec,← mulVec_mulVec,a',d',c',mulVec_smul,
    a,d,mulVec_zero,smul_smul,smul_zero,add_zero]
  constructor
  · module
  · linear_combination (norm := module) -(b q u) • k

#print axioms vacuum

end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
