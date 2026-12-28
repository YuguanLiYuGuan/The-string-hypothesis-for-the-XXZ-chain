import XXZ.PhaseThreeRadiusGlobal
import XXZ.PhaseThreePrimitiveCompanion

/-! Coefficient Wronskian on the spin space. Adapted from
Lean 4.19 XXZ.PhysicalOperatorWronskian 10–74,
PhysicalWronskianCompanion 13–73, PhysicalBaxterResidual 18–23,
PhysicalWronskianRealBasis 10–183 and PhysicalWronskianOnLine 9–63.
The physical matrix is the current exterior operator. -/
noncomputable section
open Complex Polynomial Matrix Finset Module
namespace XXZ.Arithmetic.Exterior.Wronskian
open WronskianFusionEndpoint

section Coefficients
variable {B : Type*} [Ring B] [Algebra ℂ B]

def difference (q : ℂ) (i j : ℕ) := (q⁻¹)^i*q^j-q^i*(q⁻¹)^j
def term (q : ℂ) (A : ℕ → B) (i j : ℕ) : B :=
  difference q i j • A j + if j=0 then 0 else difference q i (j-1) • A (j-1)
def pair (q : ℂ) (A : ℕ → B) (k : ℕ) : B :=
  ∑ i : Fin (k+1), ((q⁻¹)^i.val*q^(k-i.val)) • (A i.val * A (k-i.val))
def target (L : ℕ) (q : ℂ) (A : ℕ → B) (k : ℕ) : B :=
  (2*((X-1)^(2*L+1) : ℂ[X]).coeff k) • (1:B) -
    (2:ℂ) • ((if k=0 then 0 else pair q A (k-1))-pair q A k)
def Row (L : ℕ) (q : ℂ) (A P : ℕ → B) (k : ℕ) : Prop :=
  ∑ i : Fin (k+1), P i.val * term q A i.val (k-i.val)=target L q A k

def coefficient (L : ℕ) (q : ℂ) (A : ℕ → B) (k : ℕ) : B :=
  match k with
  | 0 => 0
  | j+1 => (difference q (j+1) 0)⁻¹ •
      (target L q A (j+1) - ∑ i : Fin (j+1), coefficient L q A i.val * term q A i.val (j+1-i.val))
termination_by k
decreasing_by exact i.isLt

def truncate (L : ℕ) (q : ℂ) (A : ℕ → B) (k : ℕ) :=
  if k≤L then coefficient L q A k else 0

end Coefficients

def matrixCoeff {I : Type*} (T : Matrix I I ℂ[X]) (k : ℕ) := T.map (fun P => P.coeff k)
def spinA (n : ℕ) (η : ℂ) := matrixCoeff (baxter n η)

def Full (n : ℕ) (η : ℂ) : Prop :=
  ∀ k, Row (2*n) (exp (-η)) (spinA n η) (truncate (2*n) (exp (-η)) (spinA n η)) k

section Reconstruction
variable {B : Type*} [Ring B] [Algebra ℂ B]

theorem pivot_ne {q : ℂ} (hq : q≠0) (sm : ‖q‖<1) {k : ℕ} (pos : 0<k) :
    difference q k 0≠0 := by
  simp only [difference,pow_zero,mul_one]
  intro h
  have e := congrArg norm (sub_eq_zero.mp h)
  simp only [norm_pow,norm_inv,inv_pow] at e
  have lt := pow_lt_one₀ (norm_nonneg q) sm pos.ne'
  have gt := (one_lt_inv₀ (pow_pos (norm_pos_iff.mpr hq) k)).mpr lt
  linarith

theorem recovered {L : ℕ} {q : ℂ} (hq : q≠0) (sm : ‖q‖<1) {A P : ℕ→B}
    (a0 : A 0=1) (p0 : P 0=0) (rows : ∀ i, Row L q A P i) (k : ℕ) :
    coefficient L q A k=P k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa only [coefficient] using p0.symm
    | succ k =>
      have row := rows (k+1)
      unfold Row at row
      rw [Fin.sum_univ_castSucc] at row
      simp only [Fin.val_castSucc,Fin.val_last,Nat.sub_self] at row
      have diag : term q A (k+1) 0=difference q (k+1) 0 • (1:B) := by simp [term,a0]
      rw [diag,mul_smul_comm,mul_one] at row
      have e := sub_eq_of_eq_add (row.symm.trans (add_comm ..))
      rw [coefficient]
      simp_rw [fun i : Fin (k+1) => ih i.val i.isLt]
      rw [e,smul_smul,inv_mul_cancel₀ (pivot_ne hq sm (by omega)),one_smul]

end Reconstruction

namespace Scalar
def shift (z : ℂ) (P : ℂ[X]) := P.comp (C z * X)
def contribution (q : ℂ) (A : ℂ[X]) (j : ℕ) : ℂ[X] :=
  (X+1)*(C ((q⁻¹)^j)*shift q A-C (q^j)*shift q⁻¹ A)

def linearPart (q : ℂ) (A P : ℂ[X]) : ℂ[X] :=
  (X+1)*(shift q⁻¹ P*shift q A-shift q P*shift q⁻¹ A)

def target (L : ℕ) (q : ℂ) (A : ℂ[X]) : ℂ[X] :=
  C 2*(X-1)^(2*L+1)-C 2*(X-1)*shift q⁻¹ A*shift q A

theorem physical_equation_iff (L : ℕ) (q : ℂ) (A P : ℂ[X]) :
    ClearedWronskian L q A P ↔ linearPart q A P=target L q A := by
  constructor
  · intro w
    apply Polynomial.funext
    intro x
    simp only [linearPart,target,shift,eval_add,eval_sub,eval_pow,eval_mul,eval_comp,eval_X,eval_one,eval_C]
    linear_combination -(w x)
  · intro eq x
    have e := congrArg (Polynomial.eval x) eq
    simp only [linearPart,target,shift,eval_add,eval_sub,eval_pow,eval_mul,eval_comp,eval_X,eval_one,eval_C] at e
    linear_combination -e

private theorem shift_monomial (q c : ℂ) (j : ℕ) :
    shift q (monomial j c)=C c*C (q^j)*X^j := by
  rw [←C_mul_X_pow_eq_monomial]
  simp only [shift,mul_comp,C_comp,pow_comp,X_comp,mul_pow,map_pow]
  ring

private theorem linear_monomial (q : ℂ) (A : ℂ[X]) (j : ℕ) (c : ℂ) :
    linearPart q A (monomial j c)=X^j*(C c*contribution q A j) := by
  simp [linearPart,shift_monomial,contribution]
  ring

theorem row (q : ℂ) (A P : ℂ[X]) (k : ℕ) :
    (linearPart q A P).coeff k=∑ j : Fin (k+1), P.coeff j.val*(contribution q A j.val).coeff (k-j.val) := by
  let B := fun j => contribution q A j
  have coeff_mono j (c : ℂ) :
      (linearPart q A (monomial j c)).coeff k =
        if j≤k then c*(B j).coeff (k-j) else 0 := by
    rw [linear_monomial,coeff_X_pow_mul']
    simp only [coeff_C_mul,B]
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    have id : linearPart q A (f+g)=linearPart q A f+linearPart q A g := by
      simp only [linearPart,shift,add_comp]
      ring
    simp only [id,coeff_add,hf,hg,add_mul,sum_add_distrib]
  | monomial j c =>
    rw [coeff_mono]
    by_cases hj : j≤k
    · let i : Fin (k+1) := ⟨j,by omega⟩
      rw [ite_eq_left hj,sum_eq_single i]
      · simp [i,coeff_monomial,B]
      · intro l _ ln
        simp [coeff_monomial,show j≠l.val from fun e => ln (Fin.ext e.symm)]
      · simp
    · rw [ite_eq_right hj]
      symm
      apply sum_eq_zero
      intro i _
      simp [coeff_monomial,show j≠i.val from fun e => hj (e ▸ Nat.le_of_lt_succ i.isLt)]
end Scalar

private theorem coeffProduct (P Q : ℂ[X]) (k : ℕ) :
    (P*Q).coeff k = ∑ i : Fin (k+1), P.coeff i.val * Q.coeff (k-i.val) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j), Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Finset.mem_range.mp hj]

variable {I : Type*} [Fintype I] [DecidableEq I]

private def Acts (v : I → ℂ) (A : Matrix I I ℂ) (c : ℂ) : Prop := A.mulVec v = c • v

omit [DecidableEq I] in
private theorem act_zero (v : I → ℂ) : Acts v 0 0 := by simp [Acts]
private theorem act_one (v : I → ℂ) : Acts v 1 1 := by simp [Acts]

omit [DecidableEq I] in
private theorem act_add {v : I → ℂ} {A B : Matrix I I ℂ} {a b : ℂ}
    (ha : Acts v A a) (hb : Acts v B b) : Acts v (A+B) (a+b) := by
  simp only [Acts,Matrix.add_mulVec,add_smul]
  rw [show A.mulVec v=_ from ha,show B.mulVec v=_ from hb]

omit [DecidableEq I] in
private theorem act_sub {v : I → ℂ} {A B : Matrix I I ℂ} {a b : ℂ}
    (ha : Acts v A a) (hb : Acts v B b) : Acts v (A-B) (a-b) := by
  simp only [Acts,Matrix.sub_mulVec,sub_smul]
  rw [show A.mulVec v=_ from ha,show B.mulVec v=_ from hb]

omit [DecidableEq I] in
private theorem act_mul {v : I → ℂ} {A B : Matrix I I ℂ} {a b : ℂ}
    (ha : Acts v A a) (hb : Acts v B b) : Acts v (A*B) (a*b) := by
  simp only [Acts,←Matrix.mulVec_mulVec,show B.mulVec v=_ from hb,Matrix.mulVec_smul,
    show A.mulVec v=_ from ha,smul_smul,mul_comm b a]

omit [DecidableEq I] in
private theorem act_smul {v : I → ℂ} {A : Matrix I I ℂ} {a : ℂ}
    (c : ℂ) (ha : Acts v A a) : Acts v (c • A) (c • a) := by
  simp only [Acts,Matrix.smul_mulVec,show A.mulVec v=_ from ha,smul_smul,smul_eq_mul]

omit [DecidableEq I] in
private theorem act_sum {J : Type*} (s : Finset J) {v : I → ℂ} {A : J → Matrix I I ℂ}
    {a : J → ℂ} (h : ∀ j, Acts v (A j) (a j)) :
    Acts v (∑ j ∈ s,A j) (∑ j ∈ s,a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using act_zero v
  | insert j s hj ih => rw [sum_insert hj,sum_insert hj];exact act_add (h j) ih

private theorem term_acts {v : I → ℂ} {A : ℕ → Matrix I I ℂ} {a : ℕ → ℂ}
    (h : ∀ j, Acts v (A j) (a j)) (q : ℂ) (i j : ℕ) :
    Acts v (term q A i j) (term q a i j) := by
  unfold term
  apply act_add (act_smul _ (h _))
  split_ifs
  · exact act_zero _
  · exact act_smul _ (h _)

private theorem pair_acts {v : I → ℂ} {A : ℕ → Matrix I I ℂ} {a : ℕ → ℂ}
    (h : ∀ j, Acts v (A j) (a j)) (q : ℂ) (k : ℕ) :
    Acts v (pair q A k) (pair q a k) :=
  act_sum _ fun _ => act_smul _ (act_mul (h _) (h _))

private theorem target_acts {v : I → ℂ} {A : ℕ → Matrix I I ℂ} {a : ℕ → ℂ}
    (h : ∀ j, Acts v (A j) (a j)) (L : ℕ) (q : ℂ) (k : ℕ) :
    Acts v (target L q A k) (target L q a k) := by
  unfold target
  apply act_sub (act_smul _ (act_one _))
  apply act_smul
  apply act_sub _ (pair_acts h _ _)
  split_ifs
  · exact act_zero _
  · exact pair_acts h _ _

/-- Matrix in the original spin coordinates whose action is diagonal in b. -/
def inBasis (b : Basis I ℂ (I → ℂ)) (a : I → ℂ) : Matrix I I ℂ :=
  LinearMap.toMatrix' (b.constr ℂ fun i => a i • b i)

theorem inBasis_apply (b : Basis I ℂ (I → ℂ)) (a : I → ℂ) (i : I) :
    (inBasis b a).mulVec (b i) = a i • b i := by
  rw [inBasis,←Matrix.toLin'_apply,Matrix.toLin'_toMatrix',Basis.constr_basis]

private theorem mat_ext (b : Basis I ℂ (I → ℂ)) {A B : Matrix I I ℂ}
    (h : ∀ i, A.mulVec (b i) = B.mulVec (b i)) : A=B := by
  apply Matrix.toLin'.injective
  exact b.ext h

/-- A scalar Wronskian on each basis line implies the operator rows in the
original spin coordinates. No restrictions on coincidences among the characters. -/
theorem basis_lift (L : ℕ) (q : ℂ) (A : ℕ → Matrix I I ℂ) (b : Basis I ℂ (I → ℂ))
    (a p : I → ℂ[X]) (ev : ∀ i k, (A k).mulVec (b i) = (a i).coeff k • b i)
    (zero : ∀ i, (p i).eval 0=0) (deg : ∀ i, (p i).natDegree≤L)
    (row : ∀ i k, Row L q (a i).coeff (p i).coeff k) :
    ∃ P : ℕ → Matrix I I ℂ, P 0=0 ∧ (∀ k, L<k → P k=0) ∧ ∀ k, Row L q A P k := by
  let P := fun k => inBasis b (fun i => (p i).coeff k)
  refine ⟨P,mat_ext b (fun i => ?_),fun k hk => mat_ext b (fun i => ?_),fun k => mat_ext b (fun i => ?_)⟩
  · simp only [P,inBasis_apply,coeff_zero_eq_eval_zero,zero,zero_smul,Matrix.zero_mulVec]
  · simp only [P,inBasis_apply,coeff_eq_zero_of_natDegree_lt ((deg i).trans_lt hk),zero_smul,Matrix.zero_mulVec]
  · have h (j) : Acts (b i) (A j) ((a i).coeff j) := ev i j
    have l := act_sum (univ : Finset (Fin (k+1))) (fun j => act_mul
      (show Acts (b i) (P j.val) ((p i).coeff j.val) from inBasis_apply ..)
      (term_acts h q j.val (k-j.val)))
    have r := target_acts h L q k
    unfold Acts at l r
    rw [l,r,row i k]

private theorem coeff_contribution (q : ℂ) (A : ℂ[X]) (i j : ℕ) :
    (Scalar.contribution q A i).coeff j = term q A.coeff i j := by
  let B := C ((q⁻¹)^i)*Scalar.shift q A-C (q^i)*Scalar.shift q⁻¹ A
  have hb (l : ℕ) : B.coeff l = difference q i l*A.coeff l := by
    simp only [B,coeff_sub,coeff_C_mul,Scalar.shift,comp_C_mul_X_coeff,difference]
    ring
  change ((X+1)*B).coeff j = _
  rw [add_mul,one_mul,coeff_add]
  cases j with
  | zero => simp [hb,term]
  | succ l => simp [coeff_X_mul,hb,term,add_comm]

private theorem coeff_pair (q : ℂ) (A : ℂ[X]) (k : ℕ) :
    (Scalar.shift q⁻¹ A*Scalar.shift q A).coeff k = pair q A.coeff k := by
  rw [coeffProduct]
  apply sum_congr rfl
  intro i _
  simp only [Scalar.shift,comp_C_mul_X_coeff,smul_eq_mul]
  ring

private theorem coeff_target (L : ℕ) (q : ℂ) (A : ℂ[X]) (k : ℕ) :
    (Scalar.target L q A).coeff k = target L q A.coeff k := by
  let B := Scalar.shift q⁻¹ A*Scalar.shift q A
  have e : Scalar.target L q A =
      C 2*(X-1)^(2*L+1)-C 2*(X*B-B) := by unfold Scalar.target B;ring
  have h (j : ℕ) : B.coeff j = pair q A.coeff j := coeff_pair q A j
  rw [e,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_sub,h]
  cases k with
  | zero => simp [target]
  | succ k => simp [coeff_X_mul,h,target]

theorem scalar_wronskian_iff_rows (L : ℕ) (q : ℂ) (A P : ℂ[X]) :
    WronskianFusionEndpoint.ClearedWronskian L q A P ↔ ∀ k, Row L q A.coeff P.coeff k := by
  rw [Scalar.physical_equation_iff,show ∀ x y : ℂ[X], x = y ↔ ∀ j, x.coeff j = y.coeff j from
    fun _ _ => ⟨fun e _ => by rw [e],fun h => by ext j; exact h j⟩]
  simp only [Scalar.row q A P,coeff_contribution,coeff_target,Row]

theorem basis_lift_wronskian (L : ℕ) (q : ℂ) (A : ℕ → Matrix I I ℂ) (b : Basis I ℂ (I → ℂ))
    (a p : I → ℂ[X]) (ev : ∀ i k, (A k).mulVec (b i) = (a i).coeff k • b i)
    (zero : ∀ i, (p i).eval 0=0) (deg : ∀ i, (p i).natDegree≤L)
    (wr : ∀ i, WronskianFusionEndpoint.ClearedWronskian L q (a i) (p i)) :
    ∃ P : ℕ → Matrix I I ℂ, P 0=0 ∧ (∀ k, L<k → P k=0) ∧ ∀ k, Row L q A P k :=
  basis_lift L q A b a p ev zero deg fun i => (scalar_wronskian_iff_rows ..).mp (wr i)

omit [DecidableEq I] in
/-- Pointwise action of a polynomial matrix determines the action of every
coefficient matrix on the same vector, including the zero coefficients. -/
theorem coefficients_on_line (T : Matrix I I ℂ[X]) (A : ℂ[X]) (v : I → ℂ)
    (ev : ∀ x, (T.map (Polynomial.eval x)).mulVec v = A.eval x • v) (k : ℕ) :
    (matrixCoeff T k).mulVec v = A.coeff k • v := by
  funext i
  have e : ∑ j, T i j*C (v j) = A*C (v i) := by
    apply Polynomial.funext
    intro x
    simpa only [eval_finsetSum,eval_mul,eval_C,Matrix.map_apply,
      Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] using congrFun (ev x) i
  simpa only [finsetSum_coeff,coeff_mul_C,matrixCoeff,Matrix.map_apply,Matrix.mulVec,
    dotProduct,Pi.smul_apply,smul_eq_mul] using congrArg (fun P : ℂ[X] => P.coeff k) e

/-- Subtracting P(0)A puts each companion in the zero-constant gauge. -/
theorem basis_companions (L : ℕ) (q : ℂ) (A : ℕ → Matrix I I ℂ) (b : Basis I ℂ (I → ℂ))
    (a p : I → ℂ[X]) (ev : ∀ i k, (A k).mulVec (b i) = (a i).coeff k • b i)
    (norm : ∀ i, (a i).eval 0=1) (da : ∀ i, (a i).natDegree≤L)
    (dp : ∀ i, (p i).natDegree≤L) (wr : ∀ i, WronskianFusionEndpoint.ClearedWronskian L q (a i) (p i)) :
    ∃ P : ℕ → Matrix I I ℂ, P 0=0 ∧ (∀ k, L<k → P k=0) ∧ ∀ k, Row L q A P k := by
  let r := fun i => p i - C ((p i).eval 0)*a i
  apply basis_lift_wronskian _ _ _ b a r ev
  · intro i
    simp [r,norm i]
  · intro i
    exact (natDegree_sub_le ..).trans (max_le (dp i) ((natDegree_C_mul_le ..).trans (da i)))
  · intro i y
    have eq := wr i y
    simp only [r,eval_sub,eval_mul,eval_C]
    linear_combination eq

private theorem coefficient_acts {I : Type*} [Fintype I] [DecidableEq I]
    {v : I→ℂ} {A : ℕ→Matrix I I ℂ} {a : ℕ→ℂ} (h : ∀ k,Acts v (A k) (a k)) (L : ℕ) (q : ℂ) :
    ∀ k,Acts v (coefficient L q A k) (coefficient L q a k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa only [coefficient] using act_zero v
    | succ k =>
      rw [coefficient,coefficient]
      apply act_smul
      apply act_sub (target_acts h L q _)
      exact act_sum univ fun i => act_mul (ih i.val i.isLt) (term_acts h q _ _)

/-- Restriction of the operator Wronskian to any common eigenline, without
regularity of the polynomial zeros or simplicity of the eigencharacter. -/
theorem scalar_of_matrix {I : Type*} [Fintype I] [DecidableEq I]
    {v : I→ℂ} (nv : v≠0) {A : ℕ→Matrix I I ℂ} (a : ℂ[X])
    (h : ∀ k,(A k).mulVec v=a.coeff k • v) (L : ℕ) (q : ℂ)
    (rows : ∀ k, Row L q A (truncate L q A) k) :
    ∃ P : ℂ[X], P.natDegree≤L ∧ P.eval 0=0 ∧ ClearedWronskian L q a P := by
  classical
  let p := truncate L q a.coeff
  let P : ℂ[X] := ∑ j ∈ range (L+1),monomial j (p j)
  have deg : P.natDegree≤L := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hi))
  have coeff (i) : P.coeff i=p i := by
    simp only [P,finsetSum_coeff,coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b hb ne
      simp [ne]
    · intro hm
      have bd : ¬i≤L := by simp at hm;omega
      simp [p,truncate,bd]
  have acts : ∀ j, Acts v (A j) (a.coeff j) := h
  have hp (j) : Acts v (truncate L q A j) (p j) := by
    by_cases le : j≤L
    · simp only [p,truncate,ite_eq_left le]
      exact coefficient_acts acts L q j
    · simpa only [p,truncate,ite_eq_right le] using act_zero v
  refine ⟨P,deg,?_,(scalar_wronskian_iff_rows ..).mpr ?_⟩
  · rw [←coeff_zero_eq_eval_zero,coeff]
    simp [p,truncate,coefficient]
  · intro j
    have l := act_sum (univ : Finset (Fin (j+1))) (fun i => act_mul (hp i.val) (term_acts acts q i.val (j-i.val)))
    have r := target_acts acts L q j
    change (∑ i : Fin (j+1), truncate L q A i.val*term q A i.val (j-i.val)).mulVec v=
      (∑ i : Fin (j+1),p i.val*term q a.coeff i.val (j-i.val)) • v at l
    rw [rows j] at l
    apply smul_left_injective ℂ nv
    simp only [coeff]
    exact l.symm.trans r
end XXZ.Arithmetic.Exterior.Wronskian
