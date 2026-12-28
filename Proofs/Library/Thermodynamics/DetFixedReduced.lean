import XXZ.PhaseFourDetFixedLines

/-! The h coefficients remain in the monomial basis. Their Vandermonde
evaluation cancels the Vandermonde determinant of the root columns. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step68.Shift
open Step61.Chart Step61.Auxiliary Step65.Orbits.Nodes Step65.Orbits.Rational
variable {a : Shape} {v h : Fin a.M → ℂ} {Γ : ℂ[X]}

theorem coord_h {q : ℕ} (v h : Fin q → ℂ) (j : Fin q) (t : ℂ) :
    coords v (h+t • Pi.single j 1)=coords v h+t • Pi.single (Sum.inr j) 1 := by
  funext i
  rcases i with i|i <;> simp [coords,Pi.single_apply]

theorem row_h (hr : Regular a.η Γ v) (hE : a.EAt Γ (coords v h)=0)
    (i j : Fin a.M) (e : Bool) :
    row a.η Γ v i e (dE a Γ v h (Pi.single (Sum.inr j) 1))=
      -((lower h).eval (base (v i)))⁻¹*(base (v i))^j.val := by
  let x := fun t : ℂ => a.EAt Γ (coords v (h+t • Pi.single j 1))
  have he : x 0=0 := by simp [x,hE]
  have hd : HasDerivAt x (dE a Γ v h (Pi.single (Sum.inr j) 1)) 0 := by
    simp only [x,coord_h]
    exact (a.analytic_EAt Γ (coords v h)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line_has_deriv _ _) (by simp)
  have hu : AnalyticAt ℂ (fun _ : ℂ => y a.η (v i) e) 0 := analyticAt_const
  have hy := eval_move hd he hu
  have hz := (((((hasDerivAt_id' (0:ℂ)).mul_const (base (v i)^j.val)).const_add
    ((lower h).eval (base (v i)))).neg).mul_const (U a.η v 1 i e)).sub_const
    (Γ.eval (y a.η (v i) e))
  simp only [x,coord_eval,lower_shift,lower_basis,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hy
  have hh := hy.unique hz
  rw [row,hh,coord_equal hE,one_mul]
  have hl := regular_h hr hE i
  have hf := hr.factors i e
  field_simp

end XXZ.Step68.Shift

end

/-! Row evaluation at all shifted points and the two column groups. -/
noncomputable section
open Polynomial Matrix Complex Finset
namespace XXZ.Step68.Shift
open Step61.Chart Step61.Auxiliary Step65.Orbits.Nodes Step65.Orbits.Rational
  Step70.Volume
variable {q : ℕ}

def pairIndex (q : ℕ) : Var q 0 ≃ Fin q × Bool where
  toFun := Sum.elim (fun i => (i,true)) (fun i => (i,false))
  invFun := fun (i,e) => if e then .inl i else .inr i
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨i,e⟩;cases e <;> rfl

def enum (q : ℕ) := (baseIndex q).symm.trans (pairIndex q)
def points (η : ℂ) (v : Fin q → ℂ) := values η v ∘ pairIndex q
def raw (η : ℂ) (v : Fin q → ℂ) :=
  Matrix.of fun i j => points η v i ^ (baseIndex q j).val
def view (η : ℂ) (Γ : ℂ[X]) (v : Fin q → ℂ) :=
  diagonal (fun i => (-Γ.eval (points η v i))⁻¹) * raw η v

theorem raw_det (η : ℂ) (v : Fin q → ℂ) :
    (raw η v).det=(vandermonde (values η v ∘ enum q)).det := by
  let V := vandermonde (values η v ∘ enum q)
  have he : raw η v = V.submatrix (baseIndex q) (baseIndex q) := by
    ext i j
    simp [V,raw,points,vandermonde_apply,enum]
  rw [he,det_submatrix_equiv_self]

theorem view_det (η : ℂ) (Γ : ℂ[X]) (v : Fin q → ℂ) :
    ‖(view η Γ v).det‖ = (both η v Γ)⁻¹ * ‖(vandermonde (values η v ∘ enum q)).det‖ := by
  rw [view,det_mul,det_diagonal,raw_det,norm_mul,norm_prod]
  congr 1
  simp only [norm_inv,norm_neg,prod_inv_distrib]
  have he := (pairIndex q).prod_comp (fun i => ‖Γ.eval (values η v i)‖)
  rw [Fintype.prod_prod_type] at he
  simpa only [both,points,Function.comp_apply,Fintype.prod_bool,norm_mul,values] using
    congrArg (fun z : ℝ => z⁻¹) he

theorem raw_eval (η : ℂ) (v : Fin q → ℂ) (x : Values q 0) (i : Var q 0) :
    (raw η v *ᵥ x) i = (basePoly q x).eval (points η v i) := by
  have he := eval_vector (base_degree x) (fun j => x ((baseIndex q).symm j))
    (fun i => by simp [base_coeff]) (points η v i)
  rw [←he,←(baseIndex q).sum_comp]
  simp only [mulVec,dotProduct,raw,Matrix.of_apply,Equiv.symm_apply_apply,mul_comm]

theorem view_eval (η : ℂ) (Γ : ℂ[X]) (v : Fin q → ℂ) (x : Values q 0) (i : Var q 0) :
    (view η Γ v *ᵥ x) i=row η Γ v (pairIndex q i).1 (pairIndex q i).2 x := by
  rw [view,←mulVec_mulVec,mulVec_diagonal,raw_eval,mul_comm,←div_eq_mul_inv]
  rfl

def col (v : Fin q → ℂ) : Var q 0 → Values q 0 :=
  Sum.elim (direction v) (fun j => Pi.single (.inr j) 1)

theorem col_matrix (v : Fin q → ℂ) :
    cols (col v)=fromBlocks (differential (base ∘ v) 1) 0 0 1 := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [cols,col,direction,Pi.single_apply,Matrix.one_apply]

theorem col_det {v : Fin q → ℂ} (hr : Function.Injective (base ∘ v)) :
    ‖(cols (col v)).det‖=‖(vandermonde (base ∘ v)).det‖ := by
  rw [col_matrix,det_fromBlocks_zero₁₂,det_one,mul_one,differential_det hr]
  simp

def lowBlock (v h : Fin q → ℂ) :=
  diagonal (fun i => -((lower h).eval (base (v i)))⁻¹) * vandermonde (base ∘ v)

theorem low_det (v h : Fin q → ℂ) :
    ‖(lowBlock v h).det‖ = (inside v (lower h))⁻¹ * ‖(vandermonde (base ∘ v)).det‖ := by
  simp only [lowBlock,det_mul,det_diagonal,norm_mul,norm_prod,norm_neg,norm_inv,
    ←prod_inv_distrib,inside]

theorem det_diff (A B D : Matrix (Fin q) (Fin q) ℂ) :
    (fromBlocks A D B D).det=(A-B).det*D.det := by
  let F := fromBlocks (1:Matrix (Fin q) (Fin q) ℂ) (-1) 0 (1:Matrix (Fin q) (Fin q) ℂ)
  have hh : F.det=1 := by simp [F]
  have he : F * fromBlocks A D B D = fromBlocks (A-B) 0 B D := by
    simp [F,fromBlocks_multiply,sub_eq_add_neg]
  rw [← one_mul (fromBlocks A D B D).det,←hh,←det_mul,he,det_fromBlocks_zero₁₂]

end XXZ.Step68.Shift

end

/-! Step68_jacobian (3) before applying the shift product (4). -/
noncomputable section
open Polynomial Matrix
namespace XXZ.Step68.Shift
open Step61.Chart Step61.Auxiliary Step65.Orbits.Nodes Step65.Orbits.Rational
variable {a : Shape} {v h : Fin a.M → ℂ} {Γ : ℂ[X]}

def comparison (a : Shape) (Γ : ℂ[X]) (v h : Fin a.M → ℂ) :=
  view a.η Γ v * (LinearMap.toMatrix' (dE a Γ v h).toLinearMap * cols (col v))

theorem comparison_entry (a : Shape) (Γ : ℂ[X]) (v h : Fin a.M → ℂ)
    (i j : Var a.M 0) :
    comparison a Γ v h i j =
      row a.η Γ v (pairIndex a.M i).1 (pairIndex a.M i).2 (dE a Γ v h (col v j)) := by
  rw [comparison,mul_cols,mul_cols]
  simp only [cols,Matrix.of_apply,LinearMap.toMatrix'_mulVec,view_eval]
  rfl

def highBlock (a : Shape) (Γ : ℂ[X]) (v h : Fin a.M → ℂ) (e : Bool) :=
  Matrix.of fun i j => row a.η Γ v i e (dE a Γ v h (direction v j))

theorem comparison_eq (hr : Regular a.η Γ v) (hE : a.EAt Γ (coords v h)=0) :
    comparison a Γ v h = fromBlocks (highBlock a Γ v h true) (lowBlock v h)
      (highBlock a Γ v h false) (lowBlock v h) := by
  ext i j
  rw [comparison_entry]
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · rw [fromBlocks_apply₁₂,lowBlock,diagonal_mul,vandermonde_apply]
    exact row_h hr hE i j true
  · rfl
  rw [fromBlocks_apply₂₂,lowBlock,diagonal_mul,vandermonde_apply]
  exact row_h hr hE i j false

theorem comparison_det (hr : Regular a.η Γ v) (hE : a.EAt Γ (coords v h)=0) :
    (comparison a Γ v h).det=(G a.η Γ v).det*(lowBlock v h).det := by
  have he : highBlock a Γ v h true-highBlock a Γ v h false=G a.η Γ v := by
    ext i j
    exact (G_eq hr hE i j).symm
  rw [comparison_eq hr hE,det_diff,he]

theorem before_shift (hr : Regular a.η Γ v) (hE : a.EAt Γ (coords v h)=0) :
    (both a.η v Γ)⁻¹ * ‖(vandermonde (values a.η v ∘ enum a.M)).det‖ *
      ‖(dE a Γ v h).toLinearMap.det‖ =
      ‖(G a.η Γ v).det‖ * (inside v (lower h))⁻¹ := by
  have he := congrArg (‖·‖) (comparison_det hr hE)
  rw [comparison,det_mul,det_mul,LinearMap.det_toMatrix',norm_mul,norm_mul,norm_mul,
    view_det,col_det hr.roots,low_det,←mul_assoc,←mul_assoc] at he
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr hr.roots)) he

end XXZ.Step68.Shift
