import AnnalsGibbs.ActionResult

/-! Two independent auxiliary spins. Matrix products use the original
unnormalized entries of the six-vertex matrix. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ}

abbrev Pair (L : ℕ) := Matrix (Bool × Bool) (Bool × Bool) (Op L)

def left (P : Row L) : Pair L := Matrix.of fun a b => if a.2 = b.2 then P a.1 b.1 else 0
def right (P : Row L) : Pair L := Matrix.of fun a b => if a.1 = b.1 then P a.2 b.2 else 0
def rmat (L : ℕ) (η u : ℂ) : Pair L := Matrix.of fun a b => R η u a.1 a.2 b.1 b.2 • 1

variable (P Q : Row L) (X : Pair L) (a b c d : Bool) (η u : ℂ)

theorem left_mul :
    (left P * X) (a,b) (c,d) = ∑ i, P a i * X (i,b) (c,d) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [left,of_apply,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero,Finset.sum_ite_irrel]

theorem mul_left :
    (X * left P) (a,b) (c,d) = ∑ i, X (a,b) (i,d) * P i c := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [left,of_apply,mul_ite,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero,Finset.sum_ite_irrel]

theorem right_mul :
    (right P * X) (a,b) (c,d) = ∑ j, P b j * X (a,j) (c,d) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [right,of_apply,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero,Finset.sum_ite_irrel]

theorem mul_right :
    (X * right P) (a,b) (c,d) = ∑ j, X (a,b) (c,j) * P j d := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [right,of_apply,mul_ite,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero,Finset.sum_ite_irrel]

theorem rmat_mul :
    (rmat L η u * X) (a,b) (c,d) = ∑ i, ∑ j, R η u a b i j • X (i,j) (c,d) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [rmat,of_apply,
    smul_mul_assoc,one_mul]

theorem mul_rmat :
    (X * rmat L η u) (a,b) (c,d) = ∑ i, ∑ j, R η u i j c d • X (a,b) (i,j) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [rmat,of_apply,
    mul_smul_comm,mul_one]

theorem left_map : left (P * Q) = left P * left Q := by
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  rw [left_mul]
  by_cases h : b = d <;> simp [left,h,Matrix.mul_apply (M := P)]

theorem right_map : right (P * Q) = right P * right Q := by
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  rw [right_mul]
  by_cases h : a = c <;> simp [right,h,Matrix.mul_apply (M := P)]

theorem LR : (left P * right Q) (a,b) (c,d) = P a c * Q b d := by
  rw [left_mul]
  simp [right,mul_ite]

theorem RL : (right Q * left P) (a,b) (c,d) = Q b d * P a c := by
  rw [right_mul]
  simp [left,mul_ite]

theorem lifts (h : ∀ i j k m, Commute (P i j) (Q k m)) : Commute (left P) (right Q) := by
  show left P * right Q = right Q * left P
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  rw [LR,RL,(h _ _ _ _).eq]

theorem lift_RTT (h : RTT η u P Q) :
    rmat L η u * (left P * right Q) = right Q * left P * rmat L η u := by
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  simp only [rmat_mul,mul_rmat,LR,RL]
  exact h a b c d

theorem LRL :
    (left P * rmat L η u * right Q) (a,b) (c,d) =
      ∑ j, ∑ i, R η u i b c j • (P a i * Q j d) := by
  simp only [mul_right,left_mul,Finset.sum_mul,rmat,of_apply,
    mul_smul_comm,mul_one,smul_mul_assoc]

theorem RLR :
    (right Q * rmat L η u * left P) (a,b) (c,d) =
      ∑ i, ∑ j, R η u a j i d • (Q b j * P i c) := by
  simp only [mul_left,right_mul,Finset.sum_mul,rmat,of_apply,
    mul_smul_comm,mul_one,smul_mul_assoc]

#print axioms lift_RTT

end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
