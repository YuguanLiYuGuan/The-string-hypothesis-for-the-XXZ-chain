import AnnalsGibbs.LimitVIIWeights

/-! Homogeneous transfer matrices. The two open-chain parameters are
the coefficients of the normalized odd local weight at the ends. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
set_option maxHeartbeats 850000
variable {L M : ℕ} {l : List (Fin L)}

def site (i : Fin L) (z η u : ℂ) : Row L :=
  (Block.full (s z η)
    ⟨Matrix.diagonal fun r => if i ∈ r then s z u else s z (u+η),
      lower i,(lower i)ᵀ,
      Matrix.diagonal fun r => if i ∈ r then s z (u+η) else s z u⟩)

def row (l : List (Fin L)) (z η u : ℂ) : Row L :=
  (l.map fun i => site i z η u).prod

def per (M : ℕ) (l : List (Fin L)) (z η w u : ℂ) : Matrix (Sector L M) (Sector L M) ℂ :=
  let F := row l z η u
  (F false false + w • F true true).submatrix Subtype.val Subtype.val

def b (z p u : ℂ) := c z u + p * s z u

def diag (l : List (Fin L)) (z η q u : ℂ) (a : Bool) : Op L :=
  let F := row l z η u
  let G := row l.reverse z η u
  b z q u • (F a false * G false a) + b z q (-u) • (F a true * G true a)

def op (M : ℕ) (l : List (Fin L)) (z η p q u : ℂ) : Matrix (Sector L M) (Sector L M) ℂ :=
  (b z p (u+η) • diag l z η q u false +
    b z p (-u-η) • diag l z η q u true).submatrix Subtype.val Subtype.val

variable {z : ℂ}

theorem site_scale (hz : z ≠ 0) (i : Fin L) (η u : ℂ) :
    site i z η u = z⁻¹ • S i (z*η) (z*u) := by
  ext a d r t
  cases a <;> cases d <;>
    simp only [site,S,Block.full,Block.site,Matrix.of_apply,Bool.false_eq_true,
      ite_false,ite_true,Matrix.smul_apply,smul_eq_mul,diagonal_apply,s_ne hz,mul_add]
  all_goals first | exact mul_assoc _ _ _ | split_ifs <;> simp

theorem row_scale (hz : z ≠ 0) (l : List (Fin L)) (η u : ℂ) :
    row l z η u = (z⁻¹)^l.length • T l (z*η) 0 (z*u) := by
  induction l with
  | nil => simp [row,T_nil]
  | cons i l ih =>
    rw [show row (i::l) z η u = site i z η u * row l z η u by simp [row]]
    rw [site_scale hz,ih,T_cons,Pi.zero_apply,sub_zero,smul_mul_assoc,
      mul_smul_comm,smul_smul,List.length_cons,pow_succ']

theorem per_scale (hz : z ≠ 0) (M : ℕ) (l : List (Fin L)) (η w u : ℂ) :
    per M l z η w u = (z⁻¹)^l.length • transfer M l (z*η) 0 w (z*u) := by
  unfold per
  rw [row_scale hz]
  simp only [Matrix.smul_apply,smul_comm w ((z⁻¹)^l.length),← smul_add]
  rfl

theorem b_scale (hz : z ≠ 0) (p u : ℂ) :
    b z p u = Open.b (p*z⁻¹) (z*u) := by rw [b,s_ne hz,c,Open.b,mul_assoc]

theorem diag_scale (hz : z ≠ 0) (l : List (Fin L)) (η q u : ℂ) (a : Bool) :
    diag l z η q u a = (z⁻¹)^(2*l.length) •
      Open.monodromy l (z*η) 0 (q*z⁻¹) (z*u) a a := by
  have h : (z⁻¹)^(2*l.length) = (z⁻¹)^l.length * (z⁻¹)^l.length := by rw [two_mul,pow_add]
  simp only [diag,row_scale hz,List.length_reverse,Matrix.smul_apply,
    b_scale hz,mul_neg,smul_mul_assoc,mul_smul_comm,smul_smul,h]
  cases a
  · rw [(Open.diagonal (z*η) 0 (q*z⁻¹) (z*u) l).1]
    simp only [Open.back,neg_zero,smul_add,smul_smul]
    congr 2 <;> ring
  · rw [(Open.diagonal (z*η) 0 (q*z⁻¹) (z*u) l).2]
    simp only [Open.back,neg_zero,smul_add,smul_smul]
    congr 2 <;> ring

theorem op_scale (hz : z ≠ 0) (M : ℕ) (l : List (Fin L)) (η p q u : ℂ) :
    op M l z η p q u = (z⁻¹)^(2*l.length) •
      Open.transfer M l (z*η) 0 (p*z⁻¹) (q*z⁻¹) (z*u) := by
  simp only [op,b_scale hz,mul_neg,mul_sub,mul_add,diag_scale hz,
    smul_comm (Open.b _ _) ((z⁻¹)^(2*l.length)),← smul_add]
  rfl

#print axioms site_scale
#print axioms row_scale
#print axioms per_scale
#print axioms b_scale
#print axioms diag_scale
#print axioms op_scale
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
end
