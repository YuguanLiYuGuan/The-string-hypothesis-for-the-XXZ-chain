import XXZ.PhaseFourDetGram
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel

/-! The Gram determinant lower bound used in Step70_det (13). The
last column is made orthogonal to its predecessors by subtracting
their linear combination. The upper bound uses the same operation. -/
noncomputable section
open Matrix Complex Finset
open scoped ComplexConjugate
namespace XXZ.Step70.Volume
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {h : ℕ}

def size (x : I → ℂ) := Real.sqrt (∑ i, ‖x i‖^2)

theorem size_nonneg (x : I → ℂ) : 0 ≤ size x := Real.sqrt_nonneg _

theorem scalar (A : Matrix I (Fin 1) ℂ) :
    (Aᴴ*A) 0 0=↑(∑ i, ‖A i 0‖^2) := by
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]

theorem scalar_size (A : Matrix I (Fin 1) ℂ) : columns A=size (fun i => A i 0) := by
  rw [columns,size,det_fin_one,scalar,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))]

theorem scalar_normal (A : Matrix I (Fin 1) ℂ) : (Aᴴ*A) 0 0=↑(columns A^2) := by
  rw [scalar,scalar_size,size,Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]

theorem col_reindex {K : Type} [Fintype K] [DecidableEq K]
    (A : Matrix I J ℂ) (e : K ≃ J) : columns (A.submatrix id e)=columns A := by
  unfold columns
  rw [conjTranspose_submatrix,←submatrix_mul Aᴴ A e id e Function.bijective_id,
    det_submatrix_equiv_self]

theorem columns_prod (B : Matrix I J ℂ) (D : Matrix I (Fin 1) ℂ) (ho : Bᴴ*D=0) :
    columns (fromCols B D) = columns B * columns D := by
  apply (sq_eq_sq₀ (columns_nonneg _) (mul_nonneg (columns_nonneg _) (columns_nonneg _))).mp
  rw [columns_sq,mul_pow,columns_sq,columns_sq,
    conjTranspose_fromCols_eq_fromRows_conjTranspose,fromRows_mul_fromCols,ho,
    det_fromBlocks_zero₁₂,norm_mul]

theorem decrease (D U : Matrix I (Fin 1) ℂ) (h : Uᴴ*D=0) : columns D ≤ columns (D-U) := by
  have ht : Dᴴ*U=0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero]
      using congrArg Matrix.conjTranspose h
  have he : (D-U)ᴴ*(D-U)=Dᴴ*D+Uᴴ*U := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,h,ht]
    abel
  have hh := congrArg (fun A => A 0 0) he
  rw [Matrix.add_apply,scalar_normal,scalar_normal,scalar_normal,←Complex.ofReal_add,
    Complex.ofReal_inj] at hh
  apply le_of_sq_le_sq _ (columns_nonneg _)
  rw [hh]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem orthogonal (B : Matrix I J ℂ) (D : Matrix I (Fin 1) ℂ) (hp : 0 < columns B) :
    ∃ X : Matrix J (Fin 1) ℂ, columns (fromCols B D)=columns B*columns (D+B*X) ∧
      columns (D+B*X) ≤ columns D := by
  let G := Bᴴ*B
  have hg : IsUnit G.det := isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp
    (show ‖G.det‖ ≠ 0 by rw [show ‖G.det‖=columns B^2 from (columns_sq _).symm]
                         exact pow_ne_zero 2 hp.ne'))
  let X := G⁻¹ * (-(Bᴴ*D))
  have ho : Bᴴ*(D+B*X)=0 := by
    rw [Matrix.mul_add,←Matrix.mul_assoc]
    change Bᴴ*D+G*(G⁻¹*_)=_
    rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hg,Matrix.one_mul,add_neg_cancel]
  let T := fromBlocks (1:Matrix J J ℂ) X 0 (1:Matrix (Fin 1) (Fin 1) ℂ)
  have ht : T.det=1 := by unfold T; rw [det_fromBlocks_zero₂₁,det_one,det_one,one_mul]
  have he : fromCols B D * T=fromCols B (D+B*X) := by
    unfold T
    rw [fromCols_mul_fromBlocks,Matrix.mul_one,Matrix.mul_zero,add_zero,Matrix.mul_one,add_comm]
  refine ⟨X,?_,?_⟩
  · rw [←columns_prod _ _ ho,←he,columns_mul,ht,norm_one,mul_one]
  simpa only [add_sub_cancel_right] using decrease (D+B*X) (B*X)
    (by rw [conjTranspose_mul,Matrix.mul_assoc,ho,Matrix.mul_zero])

def initial (A : Matrix I (Fin (h+1)) ℂ) := A.submatrix id Fin.castSucc
def last (A : Matrix I (Fin (h+1)) ℂ) : Matrix I (Fin 1) ℂ :=
  Matrix.of fun i _ => A i (Fin.last h)

omit [Fintype I] in
theorem append (A : Matrix I (Fin (h+1)) ℂ) (v : Fin h → ℂ) (a : ℂ) :
    A *ᵥ (Fin.snoc v a : Fin (h+1) → ℂ) =
    fun i => initial A i ⬝ᵥ v + A i (Fin.last h)*a := by
  funext i
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  rfl

theorem partition (A : Matrix I (Fin (h+1)) ℂ) :
    columns (fromCols (initial A) (last A))=columns A := by
  have hh : fromCols (initial A) (last A)=
      A.submatrix id (finSumFinEquiv : Fin h ⊕ Fin 1 ≃ Fin (h+1)) := by
    ext i j
    rcases j with j|j
    · rfl
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    rfl
  rw [hh,col_reindex]

def topUnit (j : Fin h) (v : Fin h → ℂ) : Prop :=
  v j=1 ∧ ∀ i : Fin h, j < i → v i=0

theorem estimates {p b : ℝ} (A : Matrix I (Fin h) ℂ) (hp : 0 < p)
    (hl : ∀ j v, topUnit j v → p ≤ size (A *ᵥ v))
    (hu : ∀ j, size (fun i => A i j) ≤ b) :
    p^h ≤ columns A ∧ columns A ≤ b^h := by
  induction h with
  | zero => simp [columns]
  | succ h ih =>
    have hh (j) (v : Fin h → ℂ) (hv : topUnit j v) :
        p ≤ size (initial A *ᵥ v) := by
      have hx : topUnit j.castSucc (Fin.snoc v 0) := by
        refine ⟨by simp [hv.1],?_⟩
        intro i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp
        simp
        exact hv.2 k
      have h₀ := hl _ _ hx
      rw [append] at h₀
      simpa only [mul_zero,add_zero] using! h₀
    obtain ⟨hb,hc⟩ := ih (initial A) hh (fun j => hu j.castSucc)
    have hn := lt_of_lt_of_le (pow_pos hp h) hb
    obtain ⟨X,h₁,h₂⟩ := orthogonal _ (last A) hn
    have h₃ : p ≤ columns (last A+initial A*X) := by
      rw [scalar_size]
      have hv : topUnit (Fin.last h) (Fin.snoc (fun i => X i 0) 1) := by
        refine ⟨by simp, fun i hi => False.elim ((Fin.le_last i).not_gt hi)⟩
      have hx := hl _ _ hv
      rw [append] at hx
      simpa only [Matrix.add_apply,last,Matrix.of_apply,mul_one,add_comm,
        Matrix.mul_apply,dotProduct] using hx
    have h₄ : columns (last A) ≤ b := by rw [scalar_size];exact hu _
    rw [←partition,h₁,pow_succ,pow_succ]
    exact ⟨mul_le_mul hb h₃ hp.le hn.le,
      mul_le_mul hc (h₂.trans h₄) (columns_nonneg _) (hn.le.trans hc)⟩

end XXZ.Step70.Volume
