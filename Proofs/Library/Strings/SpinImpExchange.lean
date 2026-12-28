import StringsIX.SpinImpWeight

/-! Equality of the two orders of tracing a finite rectangular product.
The local entries may vary from one thermal pair to the next.
In particular there is no spectral assumption in this calculation. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Finset
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
variable {I D T 𝕜 : Type} [CommSemiring 𝕜]
variable [Fintype I] [Fintype D] [Fintype T] [DecidableEq I] [DecidableEq D] [DecidableEq T]

abbrev Gate (I T 𝕜 : Type) := I → I → Square T 𝕜

def vertical (z : I → 𝕜) (P : Fin n → Gate I T 𝕜) : Square (Fin n → T) 𝕜 :=
  ∑ a : Choices n I, weight z a • tensor (fun i => P i (a i).1 (a i).2)

omit [Fintype T] [DecidableEq T] in
theorem vertical_apply (z : I → 𝕜) (P : Fin n → Gate I T 𝕜) (x u : Fin n → T) :
    vertical z P x u = weighted z
      (fun i => Matrix.of fun j k => P i j k (x i) (u i)) := by
  rw [weighted_sum]
  simp only [vertical,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,tensor,Matrix.of_apply]

def horizontal (R : ℕ) (E : Gate D T 𝕜) (K : Gate I T 𝕜) :
    Square ((Fin R → I) × D) 𝕜 :=
  Matrix.of fun x u => Matrix.trace (E x.2 u.2 * back (fun j => K (x.1 j) (u.1 j)))

theorem back_const {M : Type} [Semiring M] (R : ℕ) (c : M) :
    back (fun _ : Fin R => c) = c^R := by
  induction R with
  | zero => simp [back]
  | succ R ih => rw [back_succ,ih,pow_succ]

theorem vertical_power (R : ℕ) (z : I → 𝕜) (P : Fin n → Gate I T 𝕜) :
    vertical z P ^ R =
      ∑ b : Fin R → Choices n I, (∏ j, weight z (b j)) •
        tensor (fun i => back (fun j => P i (b j i).1 (b j i).2)) := by
  rw [←back_const]
  unfold vertical
  rw [back_sum (fun (_ : Fin R) (a : Choices n I) =>
    weight z a • tensor (fun i => P i (a i).1 (a i).2))]
  exact sum_congr rfl fun b _ => by
    rw [back_smul (fun j => weight z (b j)),
      tensor_back (fun j i => P i (b j i).1 (b j i).2)]

theorem exchange (R : ℕ) (v : D → 𝕜) (z : I → 𝕜) (E : Fin n → Gate D T 𝕜)
    (K : Fin n → Gate I T 𝕜) :
    weighted (allWeights R v z) (fun i => horizontal R (E i) (K i)) =
      Matrix.trace (vertical v E * vertical z K ^ R) := by
  rw [weighted_sum,←Equiv.sum_comp gather,Fintype.sum_prod_type,
    vertical_power,vertical,Finset.sum_mul,Matrix.trace_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum,Matrix.trace_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [factor_weight,Matrix.smul_mul,Matrix.mul_smul,smul_smul,tensor_mul,
    Matrix.trace_smul,smul_eq_mul,tensor_trace]
  rfl

def plain (R : ℕ) (K : Gate I T 𝕜) : Square (Fin R → I) 𝕜 :=
  Matrix.of fun x u => Matrix.trace (back fun j => K (x j) (u j))

def ordinaryWeights (R : ℕ) (z : I → 𝕜) (x : Fin R → I) := ∏ j, z (x j)

def collectSites : (Fin R → Choices n I) ≃ Choices n (Fin R → I) where
  toFun b i := (fun j => (b j i).1,fun j => (b j i).2)
  invFun a j i := ((a i).1 j,(a i).2 j)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype I] in
theorem tensor_diag (R : ℕ) (z : I → 𝕜) :
    Matrix.diagonal (ordinaryWeights R z) = tensor (fun _ => Matrix.diagonal z) := by
  ext x u
  by_cases h : x=u
  · subst u
    simp [ordinaryWeights,tensor]
  rw [Matrix.diagonal_apply_ne _ h,tensor,Matrix.of_apply]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact (prod_eq_zero (mem_univ j) (Matrix.diagonal_apply_ne z hj)).symm

omit [Fintype I] in
theorem tensor_unit (x u : Fin R → I) :
    (unitAt (x,u) : Square (Fin R → I) 𝕜) = tensor (fun j => unitAt (x j,u j)) := by
  ext x' u'
  simp only [tensor,Matrix.of_apply,unitAt,Matrix.single_apply]
  by_cases h : x=x' ∧ u=u'
  · obtain ⟨rfl,rfl⟩ := h
    simp
  have e : ∃ j, ¬(x j=x' j ∧ u j=u' j) := by
    by_contra! he
    exact h ⟨funext fun j => (he j).1,funext fun j => (he j).2⟩
  obtain ⟨j,hj⟩ := e
  rw [ite_eq_right h,prod_eq_zero (mem_univ j) (ite_eq_right hj)]

theorem tensor_direct (A : Fin R → Fin n → Square I 𝕜) :
    direct (fun i => tensor (fun j => A j i)) = tensor (fun j => direct (A j)) := by
  induction n with
  | zero => simp [direct,tensor_one]
  | succ n ih =>
    simp only [direct_succ,ih (fun j i => A j i.succ),tensor_mul]

theorem factor_plain (z : I → 𝕜) (b : Fin R → Choices n I) :
    weight (ordinaryWeights R z) (collectSites b) = ∏ j, weight z (b j) := by
  simp only [weight,weighted,collectSites,Equiv.coe_fn_mk,tensor_diag,tensor_unit]
  rw [tensor_direct (fun j i => (unitAt (b j i) : Square I 𝕜)),tensor_mul,tensor_trace]

theorem exchange_plain (R : ℕ) (z : I → 𝕜) (K : Fin n → Gate I T 𝕜) :
    weighted (ordinaryWeights R z) (fun i => plain R (K i)) =
      Matrix.trace (vertical z K ^ R) := by
  rw [weighted_sum,←Equiv.sum_comp collectSites,vertical_power,Matrix.trace_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [factor_plain,Matrix.trace_smul,smul_eq_mul,tensor_trace]
  rfl

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.vertical_apply
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.vertical_power
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.exchange
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.tensor_diag
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.tensor_unit
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.tensor_direct
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.factor_plain
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.exchange_plain
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
