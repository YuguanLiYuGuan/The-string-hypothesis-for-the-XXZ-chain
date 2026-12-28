import XXZ.Step37RealBasis

/-! Step 60, free point §5, (9). Work only to the order needed for
the first coefficient. A polynomial P need only specialize to a
projector E at X=0. When A(0)E=EA(0)=0, the linear coefficient of
A P² = P A P is E A'(0) E. Allowing powers of P makes these
calculations multiplicative. The lifts need not be idempotent. -/
noncomputable section
open Polynomial Finset Matrix
namespace XXZ.Step60.Free
open Step37
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P A B : Matrix ι ι ℂ[X]} {a b : ℂ} {k l : ℕ}

def ev : Matrix ι ι ℂ[X] →+* Matrix ι ι ℂ :=
  (evalRingHom 0).mapMatrix

theorem ev_apply (M : Matrix ι ι ℂ[X]) (i j : ι) :
    ev M i j = (M i j).eval 0 := rfl

def diff (M : Matrix ι ι ℂ[X]) := ev (M.map derivative)

theorem diff_mul (A B : Matrix ι ι ℂ[X]) :
    diff (A*B) = diff A * ev B + ev A * diff B := by
  have h : (A*B).map derivative = A.map derivative * B + A * B.map derivative := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,derivative_mul,
      sum_add_distrib]
  rw [diff,h,map_add,map_mul,map_mul]
  rfl

private theorem div_X (h : ev A = 0) : ∃ B : Matrix ι ι ℂ[X], A = (X:ℂ[X]) • B := by
  have hd (i j) : X ∣ A i j := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    exact congrArg (fun M => M i j) h
  choose B hB using hd
  exact ⟨Matrix.of B, Matrix.ext fun i j => hB i j⟩

private theorem eval_div_X (B : Matrix ι ι ℂ[X]) : diff ((X:ℂ[X]) • B) = ev B := by
  apply Matrix.ext
  intro i j
  rw [diff,ev_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,ev_apply]
  simp

/-- The coefficient at order k on the chosen column. All lower ones
vanish on multiplication by a sufficiently large power of P. -/
def Projected (P A : Matrix ι ι ℂ[X]) (k : ℕ) (a : ℂ) : Prop :=
  ∃ (r : ℕ) (M : Matrix ι ι ℂ[X]), A * P^(r+1) = (X:ℂ[X])^k • M ∧ ev M = a • ev P

namespace Projected

theorem value (h : ev A * ev P = a • ev P) : Projected P A 0 a :=
  ⟨0,A*P,by simp, by rw [map_mul,h]⟩

theorem first (hc : Commute P A) (hz : ev A * ev P = 0)
    (h : ev P * diff A * ev P = a • ev P) : Projected P A 1 a := by
  have h' : ev P * ev A = 0 := by rw [←map_mul,hc.eq,map_mul,hz]
  have q : A * P^(1+1) = P*A*P := by rw [sq,←mul_assoc,hc.eq]
  obtain ⟨B,hB⟩ := div_X (A := P*A*P) (by rw [map_mul,map_mul,h',zero_mul])
  refine ⟨1,B,by rw [q,hB,pow_one],?_⟩
  rw [←eval_div_X,hB.symm,diff_mul,diff_mul,map_mul,h',zero_mul,add_zero,add_mul,
    Matrix.mul_assoc _ (ev A),hz,mul_zero,zero_add,h]

theorem mul (ha : Projected P A k a) (hb : Projected P B l b)
    (hp : IsIdempotentElem (ev P)) (hc : Commute P B) :
    Projected P (A*B) (k+l) (a*b) := by
  obtain ⟨r,M,hM,eM⟩ := ha
  obtain ⟨s,N,hN,eN⟩ := hb
  refine ⟨r+1+s,M*N,?_,?_⟩
  · rw [show r+1+s+1 = (r+1)+(s+1) by omega,pow_add,←mul_assoc,Matrix.mul_assoc A B,
      ← (hc.pow_left _).eq,← Matrix.mul_assoc A,hM,Matrix.mul_assoc,hN,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_add]
  · rw [map_mul,eM,eN,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hp.eq]

theorem down (ha : Projected P A (k+1) a) : Projected P A k 0 := by
  obtain ⟨r,M,hM,-⟩ := ha
  refine ⟨r,(X:ℂ[X]) • M,by rw [hM,pow_succ,smul_smul],?_⟩
  rw [zero_smul]
  apply Matrix.ext
  intro i j
  change (X * M i j).eval 0 = 0
  simp

private theorem cancel (ha : Projected P ((X:ℂ[X]) • A) (k+1) a) : Projected P A k a := by
  obtain ⟨r,M,hM,eM⟩ := ha
  refine ⟨r,M,?_,eM⟩
  rw [Matrix.smul_mul,pow_succ' X,←smul_smul] at hM
  apply Matrix.ext
  intro i j
  exact mul_left_cancel₀ (show (X : ℂ[X]) ≠ 0 from X_ne_zero)
    (congrArg (fun B => B i j) hM)

private theorem eval_zero (ha : Projected P A 0 a)
    (hp : IsIdempotentElem (ev P)) : ev A * ev P = a • ev P := by
  obtain ⟨r,M,hM,eM⟩ := ha
  simp only [pow_zero,one_smul] at hM
  rw [←hM,map_mul,map_pow,hp.pow_succ_eq] at eM
  exact eM

theorem lower (ha : Projected P A k a) (hlt : l < k) : Projected P A l 0 := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    rcases (Nat.le_of_lt_succ hlt).eq_or_lt with h|h
    · subst l; exact ha.down
    exact ih ha.down h

theorem collect (P : ι → Matrix ι ι ℂ[X]) (hp : ∀ i, IsIdempotentElem (ev (P i)))
    (hu : (∑ i, ev (P i)) = 1) (v : ι → ℂ) (h : ∀ i, Projected (P i) A k (v i)) :
    ∃ M : Matrix ι ι ℂ[X], A = (X:ℂ[X])^k • M ∧ ∀ i, ev M * ev (P i) = v i • ev (P i) := by
  induction k generalizing A with
  | zero =>
    exact ⟨A,by simp,fun i => (h i).eval_zero (hp i)⟩
  | succ k ih =>
    have hz : ev A = 0 := by
      rw [←mul_one (ev A),←hu,Matrix.mul_sum]
      exact sum_eq_zero fun i _ => by rw [((h i).lower (Nat.zero_lt_succ _)).eval_zero (hp i),zero_smul]
    obtain ⟨B,rfl⟩ := div_X hz
    obtain ⟨M,hM,hv⟩ := ih (A := B) (fun i => (h i).cancel)
    exact ⟨M,by rw [hM,smul_smul,pow_succ'],hv⟩

end Projected

private theorem scale_gram (M : ι → Matrix ι ι ℂ[X]) (k : ι → ℕ) :
    traceGram (fun i => (X:ℂ[X])^(k i) • M i) = X^(2*∑ i, k i) * traceGram M := by
  unfold traceGram
  simp only [Matrix.smul_mul]
  simp only [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  have h := Matrix.det_mul_column (fun i => (X:ℂ[X])^(k i))
    (Matrix.of fun i j => X^(k j) * (M i * M j).trace)
  refine h.trans ?_
  erw [Matrix.det_mul_row (fun i => (X:ℂ[X])^(k i))
    (Matrix.of fun i j => (M i * M j).trace),←mul_assoc,prod_pow_eq_pow_sum,
    ←pow_add,two_mul]

private theorem joint_gram (M E : ι → Matrix ι ι ℂ)
    (hu : ∑ i, E i = 1) (ht : ∀ i, (E i).trace = 1)
    (v : ι → ι → ℂ) (hv : ∀ i j, M i * E j = v i j • E j) :
    traceGram M = (Matrix.of v).det ^ 2 := by
  have h : (Matrix.of fun i j => (M i * M j).trace) =
      (Matrix.of v) * (Matrix.of v).transpose := by
    apply Matrix.ext
    intro i j
    rw [Matrix.of_apply,←mul_one (M i * M j),←hu,Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_apply]
    refine sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_assoc,hv,Matrix.mul_smul,hv,Matrix.trace_smul,Matrix.trace_smul,ht,
      smul_eq_mul,smul_eq_mul,mul_one,mul_comm]
    rfl
  rw [traceGram,h,det_mul,det_transpose,sq]

/-- The coefficient computation in (9), also valid if the claimed
coefficient is zero. Only linear terms in the individual transfer
values are needed to use this result. -/
theorem projected_gram (P U : ι → Matrix ι ι ℂ[X])
    (hp : ∀ j, IsIdempotentElem (ev (P j))) (hu : ∑ j, ev (P j) = 1)
    (ht : ∀ j, (ev (P j)).trace = 1) (k : ι → ℕ) (v : ι → ι → ℂ)
    (hv : ∀ i j, Projected (P j) (U i) (k i) (v i j)) :
    (∀ r < 2*∑ i, k i, (traceGram U).coeff r = 0) ∧
    (traceGram U).coeff (2*∑ i, k i) = (Matrix.of v).det^2 := by
  choose M hM hm using fun i => Projected.collect P hp hu (v i) (hv i)
  rw [funext hM,scale_gram]
  constructor
  · intro r hr
    rw [coeff_X_pow_mul',ite_eq_right (not_le.mpr hr)]
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
  change evalRingHom (0 : ℂ) (traceGram M) = _
  rw [←traceGram_map]
  exact joint_gram (fun i => ev (M i)) _ hu ht v hm

end XXZ.Step60.Free
