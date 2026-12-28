import XXZ.PhaseFourDetGramInput

/-! Step70_det §§4.1,4.3, the two changes of variables. The selected
rows are put into disjoint pairs plus an arbitrary set of untouched
rows. The determinant and the action on a vector are both explicit. -/
noncomputable section
open Polynomial Finset Matrix
namespace XXZ.Step70.Volume
variable {d h p a q b : ℕ} {P : ℂ[X]}

abbrev OrderPairs (p a d : ℕ) := ((Fin p ⊕ Fin p) ⊕ Fin a) ≃ Fin d

def mix (e : OrderPairs p a d) (γ : Fin p → ℂ) :=
  reindex e e (fromBlocks (fromBlocks (diagonal γ) 0 1 (-1:Matrix (Fin p) (Fin p) ℂ))
    0 0 (1:Matrix (Fin a) (Fin a) ℂ))

theorem mix_det (e : OrderPairs p a d) (γ : Fin p → ℂ) :
    ‖(mix e γ).det‖=∏ i, ‖γ i‖ := by
  rw [mix,det_reindex_self,det_fromBlocks_zero₁₂,det_fromBlocks_zero₁₂,det_diagonal,
    det_neg,det_one,det_one]
  simp [norm_prod]

theorem mix_action (e : OrderPairs p a d) (γ : Fin p → ℂ) (x : Fin d → ℂ) :
    let u : Fin p → ℂ := fun i => x (e (.inl (.inl i)))
    let v : Fin p → ℂ := fun i => x (e (.inl (.inr i)))
    (∀ i, (mix e γ *ᵥ x) (e (.inl (.inl i))) = γ i * u i) ∧
    (∀ i, (mix e γ *ᵥ x) (e (.inl (.inr i))) = u i - v i) ∧
    ∀ j, (mix e γ *ᵥ x) (e (.inr j)) = x (e (.inr j)) := by
  simp [mix,reindex_apply,submatrix_mulVec_equiv,fromBlocks_mulVec,
    neg_mulVec,mulVec_diagonal,sub_eq_add_neg]

def normalize (c : Fin d → ℂ) := diagonal (fun i => (-c i)⁻¹)

theorem normalize_det (c : Fin d → ℂ) :
    ‖(normalize c).det‖=(∏ i, ‖c i‖)⁻¹ := by
  simp [normalize,det_diagonal,norm_prod,prod_inv_distrib]

def target (e : OrderPairs p a d) (γ : Fin p → ℂ) (h : ℕ) (y c : Fin d → ℂ) :=
  mix e γ * (normalize c * evaluate y h)

theorem target_rows (e : OrderPairs p a d) (γ : Fin p → ℂ) (h : ℕ)
    (hP : P.IsMonicOfDegree d) (y c : Fin d → ℂ) (hy : ∀ i, P.IsRoot (y i)) :
    rows (target e γ h y c) =
      ‖(vandermonde y).det‖ * columns (multiply d h P) *
      (∏ i, ‖γ i‖) / (∏ i, ‖c i‖) := by
  rw [target,rows_mul,rows_mul,mix_det,normalize_det,evaluate_rows hP h y hy,
    div_eq_mul_inv]
  ring

theorem target_action (e : OrderPairs p a d) (γ : Fin p → ℂ)
    (y c : Fin d → ℂ) (x : Fin d ⊕ Fin h → ℂ) :
    target e γ h y c *ᵥ x =
      mix e γ *ᵥ (fun i => (∑ j, x j*powers d h (y i) j)/(-c i)) := by
  rw [target,←mulVec_mulVec,←mulVec_mulVec]
  apply congrArg (mix e γ *ᵥ ·)
  funext i
  rw [normalize,mulVec_diagonal,div_eq_mul_inv,mul_comm]
  apply congrArg (· * _)
  simp only [mulVec,dotProduct,evaluate,Fintype.sum_sum_type,fromCols_apply_inl,
    fromCols_apply_inr,Matrix.of_apply,powers,Sum.elim_inl,Sum.elim_inr,vandermonde_apply]
  simp only [mul_comm]

def changeT (r ξ t' : Fin q → ℂ) := interpolation r (fun i => -t' i * ξ i)

def inputMap (b : ℕ) (F : ℂ[X]) (r ξ t t' : Fin q → ℂ) :=
  source b F r ξ t (changeT r ξ t')

theorem input_variation (b : ℕ) (F : ℂ[X]) {r : Fin q → ℂ} (hr : Function.Injective r)
    (ξ t t' : Fin q → ℂ) (x : Fin q ⊕ Fin q → ℂ) :
    let u := x ∘ Sum.inl
    let v := x ∘ Sum.inr
    let w := inputMap b F r ξ t t' *ᵥ x
    ((w ∘ Sum.inl) = multiply b q F *ᵥ (differential r ξ *ᵥ u)) ∧
    (∀ j, w (.inr (.inr j))=0) ∧
    ∀ i, (vandermonde r *ᵥ (fun j => w (.inr (.inl j)))) i =
      t i * v i - t' i * ξ i * u i := by
  dsimp only [inputMap,source,changeT]
  rw [fromBlocks_mulVec,Matrix.zero_mulVec,add_zero,fromRows_mulVec,fromRows_mulVec,
    Matrix.zero_mulVec,Matrix.zero_mulVec]
  refine ⟨?_,?_,?_⟩
  · rw [mulVec_mulVec];rfl
  · simp
  · intro i
    change (vandermonde r *ᵥ ((interpolation r (fun i => -t' i*ξ i) *ᵥ (x ∘ Sum.inl)) +
      (interpolation r t *ᵥ (x ∘ Sum.inr)))) i = _
    rw [mulVec_add,mulVec_mulVec,mulVec_mulVec,interpolate hr,interpolate hr,
      Pi.add_apply,mulVec_diagonal,mulVec_diagonal]
    ring

theorem inputMap_columns (b : ℕ) (F : ℂ[X]) {r t : Fin q → ℂ} (hr : Function.Injective r)
    (ht : ∀ i, t i ≠ 0) (ξ t' : Fin q → ℂ) :
    columns (inputMap b F r ξ t t') =
      columns (multiply b q F)*(∏ i, ‖ξ i‖)*(∏ i, ‖t i‖) := by
  rw [inputMap,input_formula b F hr ht]
  simp only [norm_mul,prod_mul_distrib,mul_assoc]

theorem pair_scaling (e : Fin d ≃ Fin q × Bool) (c : Fin q × Bool → ℂ) :
    (∏ i : Fin d, ‖(c ∘ e) i‖) = ∏ i, ‖c (i,true)*c (i,false)‖ := by
  rw [show (∏ i : Fin d, ‖(c ∘ e) i‖) = ∏ i, ‖c i‖ from e.prod_comp (fun i => ‖c i‖),
    Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,norm_mul]

variable {I J K L : Type}

theorem columns_reindex [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype K] [Fintype L] [DecidableEq L]
    (A : Matrix I J ℂ) (f : K ≃ I) (g : L ≃ J) :
    columns (A.submatrix f g)=columns A := by
  unfold columns
  rw [conjTranspose_submatrix,←submatrix_mul Aᴴ A g f g f.bijective,
    det_submatrix_equiv_self]

theorem rows_reindex [Fintype I] [Fintype J] [DecidableEq I]
    [Fintype K] [Fintype L] [DecidableEq K]
    (A : Matrix I J ℂ) (f : K ≃ I) (g : L ≃ J) :
    rows (A.submatrix f g)=rows A := by
  unfold rows
  rw [conjTranspose_submatrix,←submatrix_mul A Aᴴ f g f g.bijective,
    det_submatrix_equiv_self]

theorem volumes [Fintype I] [Fintype J] [DecidableEq J]
    (e : OrderPairs p a d) (γ : Fin p → ℂ)
    (ui : I ≃ ((Fin b ⊕ Fin q) ⊕ (Fin q ⊕ Fin b))) (uj : J ≃ (Fin q ⊕ Fin q))
    (vj : J ≃ Fin d) (vi : I ≃ (Fin d ⊕ Fin h))
    (F : ℂ[X]) {r t : Fin q → ℂ} (hr : Function.Injective r)
    (ht : ∀ i, t i ≠ 0) (ξ t' : Fin q → ℂ)
    (hP : P.IsMonicOfDegree d) (y c : Fin d → ℂ) (hy : ∀ i, P.IsRoot (y i)) :
    columns ((inputMap b F r ξ t t').submatrix ui uj) *
      rows ((target e γ h y c).submatrix vj vi) =
    columns (multiply b q F) * columns (multiply d h P) *
    (∏ i, ‖ξ i‖) * (∏ i, ‖t i‖) * ‖(vandermonde y).det‖ * (∏ i, ‖γ i‖) /
      (∏ i, ‖c i‖) := by
  rw [columns_reindex,rows_reindex,inputMap_columns b F hr ht,target_rows e γ h hP y c hy]
  ring

end XXZ.Step70.Volume
