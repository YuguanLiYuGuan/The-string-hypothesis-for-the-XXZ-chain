import StringsIX.SpinImpTensor

/-! Factor the scalar weight of a closed path on a product space.
Each trace is taken in the same order in the thermal variables. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Finset
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
variable {I D T 𝕜 : Type} [CommSemiring 𝕜]
variable [Fintype I] [Fintype D] [Fintype T] [DecidableEq I] [DecidableEq D] [DecidableEq T]

def weighted (z : I → 𝕜) (A : Fin n → Square I 𝕜) :=
  Matrix.trace (Matrix.diagonal z * direct A)

def weight (z : I → 𝕜) (x : Fin n → I × I) :=
  weighted z (fun i => unitAt (x i))

theorem weighted_sum (z : I → 𝕜) (A : Fin n → Square I 𝕜) :
    weighted z A = ∑ x : Fin n → I × I, weight z x * ∏ i, A i (x i).1 (x i).2 := by
  rw [weighted,expand_direct,Finset.mul_sum,Matrix.trace_sum]
  exact sum_congr rfl fun x _ => by
    rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_comm]
    rfl

/-- The product of one distinguished diagonal factor and R ordinary ones. -/
def allWeights (R : ℕ) (v : D → 𝕜) (z : I → 𝕜) (x : (Fin R → I) × D) :=
  v x.2 * ∏ j, z (x.1 j)

def joint (E : Square D 𝕜) (A : Fin R → Square I 𝕜) : Square ((Fin R → I) × D) 𝕜 :=
  Matrix.of fun x u => E x.2 u.2 * tensor A x.1 u.1

omit [DecidableEq I] [DecidableEq D] in
theorem joint_mul (E F : Square D 𝕜) (A B : Fin R → Square I 𝕜) :
    joint E A * joint F B = joint (E*F) (fun j => A j * B j) := by
  ext ⟨x,i⟩ ⟨u,k⟩
  rw [joint,joint,joint,←tensor_mul,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.of_apply,
    Matrix.mul_apply,Matrix.mul_apply]
  conv_rhs => rw [Finset.mul_sum]
  exact sum_congr rfl fun y _ => by
    rw [Finset.sum_mul]
    exact sum_congr rfl fun l _ => by simp only [Matrix.of_apply];ac_rfl

omit [DecidableEq I] [DecidableEq D] in
theorem joint_trace (E : Square D 𝕜) (A : Fin R → Square I 𝕜) :
    Matrix.trace (joint E A) = Matrix.trace E * ∏ j, Matrix.trace (A j) := by
  rw [←tensor_trace]
  simp only [Matrix.trace,Matrix.diag_apply,joint,Matrix.of_apply,Fintype.sum_prod_type]
  conv_rhs => rw [Finset.mul_sum]
  exact sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm

omit [Fintype I] [Fintype D] in
theorem joint_diag (R : ℕ) (v : D → 𝕜) (z : I → 𝕜) :
    Matrix.diagonal (allWeights R v z) = joint (Matrix.diagonal v)
      (fun _ => Matrix.diagonal z) := by
  ext ⟨x,i⟩ ⟨u,k⟩
  by_cases h : x = u
  · subst u
    by_cases e : i = k <;> simp [joint,tensor,Matrix.diagonal_apply,e,allWeights]
  rw [Matrix.diagonal_apply_ne _ (by simp [h]),joint,Matrix.of_apply,tensor,Matrix.of_apply]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j)
    (Matrix.diagonal_apply_ne z hj))).symm

omit [Fintype I] [Fintype D] in
theorem joint_unit (x u : Fin R → I) (i k : D) :
    (unitAt ((x,i),(u,k)) : Square ((Fin R → I) × D) 𝕜) =
      joint (unitAt (i,k)) (fun j => unitAt (x j,u j)) := by
  ext ⟨x',i'⟩ ⟨u',k'⟩
  simp only [joint,tensor,Matrix.of_apply,unitAt,Matrix.single_apply,Prod.mk.injEq]
  by_cases h : x=x' ∧ u=u'
  · obtain ⟨rfl,rfl⟩ := h
    simp
  have e : ∃ j, ¬(x j=x' j ∧ u j=u' j) := by
    by_contra! he
    exact h ⟨funext fun j => (he j).1,funext fun j => (he j).2⟩
  obtain ⟨j,hj⟩ := e
  rw [ite_eq_right (fun he => h ⟨he.1.1,he.2.1⟩),prod_eq_zero (mem_univ j) (ite_eq_right hj),mul_zero]

omit [Fintype I] [Fintype D] in
theorem joint_one : joint (1:Square D 𝕜) (fun _ : Fin R => (1:Square I 𝕜)) = 1 := by
  ext ⟨x,i⟩ ⟨u,k⟩
  by_cases h : x=u <;> simp [joint,tensor_one,Matrix.one_apply,h]

theorem joint_direct (E : Fin n → Square D 𝕜) (A : Fin R → Fin n → Square I 𝕜) :
    direct (fun i => joint (E i) (fun j => A j i)) =
      joint (direct E) (fun j => direct (A j)) := by
  induction n with
  | zero => simp [direct,joint_one]
  | succ n ih =>
    simp only [direct_succ,ih (fun i => E i.succ) (fun j i => A j i.succ),joint_mul]

abbrev Choices (n : ℕ) (I : Type) := Fin n → I × I

def gather : (Choices n D × (Fin R → Choices n I)) ≃ Choices n ((Fin R → I) × D) where
  toFun a i := (((fun j => (a.2 j i).1),(a.1 i).1),((fun j => (a.2 j i).2),(a.1 i).2))
  invFun x := (fun i => ((x i).1.2,(x i).2.2),fun j i => ((x i).1.1 j,(x i).2.1 j))
  left_inv _ := rfl
  right_inv _ := rfl

theorem factor_weight (v : D → 𝕜) (z : I → 𝕜) (a : Choices n D) (b : Fin R → Choices n I) :
    weight (allWeights R v z) (gather (a,b)) = weight v a * ∏ j, weight z (b j) := by
  simp only [weight,weighted,gather,Equiv.coe_fn_mk,joint_diag,joint_unit]
  rw [joint_direct (fun i => (unitAt (a i) : Square D 𝕜))
    (fun j i => unitAt (b j i)),joint_mul,joint_trace]

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.weighted_sum
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.joint_mul
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.joint_trace
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.joint_diag
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.joint_unit
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.joint_direct
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.factor_weight
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end

/-! Changes of the labels of spins and uniform normalization of each
thermal pair commute with the finite products and traces. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Finset
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
variable {I D T 𝕜 : Type} [CommSemiring 𝕜]
variable [Fintype I] [Fintype D] [Fintype T] [DecidableEq I] [DecidableEq D] [DecidableEq T]

omit [DecidableEq I] [DecidableEq D] in
theorem rename_trace (e : D ≃ I) (A : Square I 𝕜) :
    Matrix.trace (A.submatrix e e) = Matrix.trace A :=
  Equiv.sum_comp e (fun i => A i i)

theorem rename_pow (e : D ≃ I) (A : Square I 𝕜) (R : ℕ) :
    (A.submatrix e e)^R = (A^R).submatrix e e := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [pow_succ,ih,pow_succ,Matrix.submatrix_mul_equiv]

theorem rename_direct (e : D ≃ I) (A : Fin n → Square I 𝕜) :
    direct (fun i => (A i).submatrix e e) = (direct A).submatrix e e := by
  induction n with
  | zero => simp [direct]
  | succ n ih =>
    rw [direct_succ,direct_succ A,ih (fun i => A i.succ),Matrix.submatrix_mul_equiv]

omit [Fintype I] [Fintype D] in
theorem rename_diag (e : D ≃ I) (z : I → 𝕜) :
    Matrix.diagonal (fun i => z (e i)) = (Matrix.diagonal z).submatrix e e := by
  ext i j
  simp [Matrix.diagonal_apply]

theorem rename_weighted (e : D ≃ I) (z : I → 𝕜) (A : Fin n → Square I 𝕜) :
    weighted (fun i => z (e i)) (fun i => (A i).submatrix e e) = weighted z A := by
  rw [weighted,rename_diag e z,rename_direct,Matrix.submatrix_mul_equiv,rename_trace]
  rfl

theorem weighted_scale (z : I → 𝕜) (A : Fin n → Square I 𝕜) (c : 𝕜) :
    weighted z (fun i => c • A i) = c ^ n * weighted z A := by
  rw [weighted,direct_smul (fun _ => c),Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    prod_const,card_univ,Fintype.card_fin]
  rfl

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.rename_trace
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.rename_pow
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.rename_direct
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.rename_diag
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.rename_weighted
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.weighted_scale
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
