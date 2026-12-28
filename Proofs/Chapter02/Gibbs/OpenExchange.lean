import AnnalsGibbs.OpenVacuum

/-! Exchanges before and after removal of the A term from D.
Only three components of the reflection equation are needed. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ}

def X (u v : ℂ) := sinh (u-v)
def Y (η u v : ℂ) := sinh (u+v+η)
def A (P : Row L) := P false false
def B (P : Row L) := P false true
def D (P : Row L) := P true true
def E (η u : ℂ) (P : Row L) := t η u • D P - sinh η • A P

variable {η u v : ℂ} {P Q : Row L}

theorem raw_AB (h : RE η v u Q P) :
    (X u v * Y η u v) • (A P * B Q) =
      (sinh (u-v-η) * sinh (u+v)) • (B Q * A P) +
      (sinh η * sinh (u+v)) • (B P * A Q) - (sinh η * X u v) • (B P * D Q) := by
  have k := congrArg (fun W : Pair L => W (false,false) (true,false)) h
  rw [rmat_mul,mul_rmat] at k
  simp [LRL,RLR,R] at k
  rw [show v-u+η = -(u-v-η) by ring,show v-u = -(u-v) by ring,add_comm v u,
    sinh_neg,sinh_neg] at k
  unfold X Y A B D
  linear_combination (norm := module) k

theorem raw_DB (h : RE η u v P Q) :
    (X u v * sinh (u+v)) • (D P * B Q) =
      (sinh (u-v+η) * sinh η) • (A Q * B P) +
      (sinh (u-v+η) * Y η u v) • (B Q * D P) -
      (sinh η * sinh η) • (A P * B Q) - (sinh η * Y η u v) • (B P * D Q) := by
  have k := congrArg (fun W : Pair L => W (true,false) (true,true)) h
  rw [rmat_mul,mul_rmat] at k
  simp [LRL,RLR,R] at k
  unfold X Y A B D
  linear_combination (norm := module) k

theorem raw_BB (h : RE η u v P Q) (hx : sinh (u-v+η) ≠ 0) (hy : sinh (u+v) ≠ 0) :
    Commute (B P) (B Q) := by
  have k := congrArg (fun W : Pair L => W (false,false) (true,true)) h
  rw [rmat_mul,mul_rmat] at k
  simp [LRL,RLR,R] at k
  exact smul_right_injective _ hy (smul_right_injective _ hx k)

theorem plus (a b e : ℂ) :
    sinh (a+e) * sinh (b+e) - sinh a * sinh b = sinh e * sinh (a+b+e) := by
  simp only [sinh_add,cosh_add]
  linear_combination sinh a * sinh b * cosh_sq_sub_sinh_sq e

theorem det (a b e : ℂ) :
    sinh (a+e) * sinh b - sinh a * sinh (b+e) = sinh e * sinh (b-a) := by
  simp only [sinh_add,sinh_sub]
  ring

private theorem lift_eq (Z : Op L) {x y : ℂ} (h : x = y) : x • Z = y • Z := by rw [h]

set_option maxHeartbeats 1600000 in
theorem raw_EB (h : RE η u v P Q) (k : RE η v u Q P)
    (hx : X u v ≠ 0) (hy : sinh (u+v) ≠ 0) :
    (X u v * Y η u v) • (E η u P * B Q) =
      (sinh (u-v+η) * sinh (u+v+η+η)) • (B Q * E η u P) +
      (sinh η * r η u * sinh (u-v+η)) • (B P * A Q) -
      (sinh η * r η u * Y η u v) • (B P * D Q) := by
  have d := raw_DB h
  have a := raw_AB k
  have a' := raw_AB h
  unfold X Y at a'
  rw [show v-u-η = -(u-v+η) by ring,show v-u = -(u-v) by ring,add_comm v u,
    sinh_neg,sinh_neg] at a'
  have hA := plus (u-v) (u+v) η
  rw [show u-v+(u+v)+η = u+u+η by ring] at hA
  have hB := det (u-v) (u+u+η) η
  rw [show u+u+η-(u-v) = u+v+η by ring] at hB
  have hC := plus (u-v-η) (u+v+η) η
  rw [sub_add_cancel,show u-v-η+(u+v+η)+η = u+u+η by ring] at hC
  have hE := det (u+v) (u+u+η) η
  rw [show u+u+η-(u+v) = u-v+η by ring] at hE
  have hF := plus (u+v) (-(u+v+η+η)) η
  rw [show -(u+v+η+η)+η = -(u+v+η) by ring,show u+v+ -(u+v+η+η)+η = -η by ring,
    sinh_neg,sinh_neg,sinh_neg] at hF
  apply smul_right_injective _ (mul_ne_zero hx hy)
  dsimp only
  simp only [X,Y,t,r,E,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm] at d a ⊢
  linear_combination (norm := module)
    (sinh (u-v) * sinh (u+v+η) * sinh (u+u+η)) • d -
    (sinh η * sinh (u-v+η) * sinh (u+u+η)) • a' -
    (sinh η * sinh (u-v+η) * sinh (u+v+η)) • a +
    (sinh (u-v) * sinh (u+v+η) * sinh η) • lift_eq (A P * B Q) hA +
    (sinh η * sinh (u-v+η) * sinh (u+v)) • lift_eq (B P * A Q) hB +
    (sinh η * sinh (u-v+η) * sinh (u+v)) • lift_eq (B Q * A P) hC -
    (sinh (u-v) * sinh (u+u+η) * sinh (u-v+η)) • lift_eq (B Q * D P) hF -
    (sinh (u-v) * sinh (u+v+η) * sinh η) • lift_eq (B P * D Q) hE

#print axioms raw_AB
#print axioms raw_DB
#print axioms raw_EB
#print axioms raw_BB

end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
