import XXZ.FcHomogeneous
import XXZ.FcWronskianArguments
import XXZ.FcSpectral

/-! Inputs for (F) at generic inhomogeneous sites. The target concerns
the homogeneous coefficient algebra over the rational function field.
No joint simplicity at the homogeneous site is an input. -/
noncomputable section
open Polynomial Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37
open Step33 FcWronskian

namespace FcExpr

variable {α ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_mem (p : FcExpr α) (U : Subalgebra ℂ (Matrix ι ι ℂ))
    (X : α → Matrix ι ι ℂ) (h : ∀ a, X a ∈ U) : p.matrix X ∈ U := by
  induction p with
  | const c => exact U.smul_mem U.one_mem c
  | var i => exact h i
  | add _ _ h k => exact U.add_mem h k
  | mul _ _ h k => exact U.mul_mem h k

theorem matrix_diff {κ : Type*} [Fintype κ] (p : FcExpr α)
    (X : (κ → ℂ) → α → Matrix ι ι ℂ) (a : κ → ℂ)
    (h : ∀ i, DifferentiableAt ℂ (fun y => X y i) a) :
    DifferentiableAt ℂ (fun y => p.matrix (X y)) a := by
  induction p with
  | const c => exact differentiableAt_const _
  | var i => exact h i
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

end FcExpr

abbrev FcParameter := {u : ℝ // 0 < u}
abbrev FcMat (n : ℕ) := Matrix (Word n) (Word n) ℂ

/-- In the coordinates of (F), the inhomogeneities enter as sinh² θ.
The site polynomial is s^(2n) at zero shifts. -/
def fcSiteCoordinates (n : ℕ) (θ : Fin (2*n) → ℂ) (i : Index n) : ℂ :=
  (∏ j, (X - C (Complex.sinh (θ j) ^ 2))).coeff (finSumFinEquiv i).val

theorem fcSiteCoordinates_zero (n : ℕ) : fcSiteCoordinates n 0 = 0 := by
  funext i
  have hl : (finSumFinEquiv i).val < 2*n := by
    rw [two_mul]
    exact (finSumFinEquiv i).isLt
  simp [fcSiteCoordinates, coeff_X_pow, hl.ne]

/-- The equality of the low coordinates is exactly the original
polynomial equation. The top coefficient on each side is 1. -/
theorem fcSiteCoordinates_iff (n : ℕ) (θ : Fin (2*n) → ℂ) (z : ℂ)
    (w : Index n → ℂ) :
    mapCoeff n z w = fcSiteCoordinates n θ ↔
    site n z w = ∏ j, (X - C (Complex.sinh (θ j) ^ 2)) := by
  let p : ℂ[X] := ∏ j, (X - C (Complex.sinh (θ j) ^ 2))
  have hm : p.Monic := monic_prod_X_sub_C _ _
  have hd : p.natDegree = n+n := by
    unfold p
    rw [natDegree_prod_of_monic]
    · simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, two_mul]
    · exact fun i _ => monic_X_sub_C _
  constructor
  · intro he
    rw [site_reconstruct,he]
    change _ = p
    ext i
    rcases lt_trichotomy i (n+n) with h | rfl | h
    · let j : Fin (n+n) := ⟨i,h⟩
      change (input (n+n) 1 (fcSiteCoordinates n θ ∘ finSumFinEquiv.symm)).coeff j.val =
        p.coeff j.val
      rw [input_low, Function.comp_apply, fcSiteCoordinates, Equiv.apply_symm_apply]
    · rw [input_top]
      exact (hd ▸ hm.coeff_natDegree).symm
    · rw [input_high _ _ _ i h, coeff_eq_zero_of_natDegree_lt (hd.trans_lt h)]
  · intro he
    funext i
    rw [mapCoeff, he, fcSiteCoordinates]

/-- Only generic sites require a physical realization. A simultaneous
eigenvector at such sites suffices. The frame is oriented from the physical
space to the space with matrices depending on site coefficients. -/
structure SiteData (n : ℕ) (η : ℝ) where
  good : Set (Index n → ℂ)
  dense : closure good ∈ 𝓝 0
  shifts : (Index n → ℂ) → Fin (2*n) → ℂ
  coords : ∀ y ∈ good, fcSiteCoordinates n (shifts y) = y
  fibres : ∀ y ∈ good, ∃ w : Word n → Index n → ℂ, Function.Injective w ∧
    ∀ i, mapCoeff n (Complex.cosh η) (w i) = y
  A : (Index n → ℂ) → FcParameter → FcMat n
  diff : ∀ᶠ y in 𝓝 (0 : Index n → ℂ), ∀ u, DifferentiableAt ℂ (fun a => A a u) y
  homogeneous : ∀ u, A 0 u = Bethe.inhomogeneousSectorTransfer (2*n) n η 0 u.val
  frame : ∀ y ∈ good, ∃ S : FcMat n, IsUnit S ∧
    ∀ u, A y u * S = S * Bethe.inhomogeneousSectorTransfer (2*n) n η (shifts y) u.val
  tau : (Index n → ℂ) → (Index n → ℂ) → FcParameter → ℂ
  bethe : ∀ y ∈ good, ∀ w, mapCoeff n (Complex.cosh η) w =
    fcSiteCoordinates n (shifts y) → ∃ v : Word n → ℂ, v ≠ 0 ∧
      ∀ u : FcParameter, Bethe.inhomogeneousSectorTransfer (2*n) n η (shifts y) u.val *ᵥ v =
        tau y w u • v

/-- The two recursions supply a single family of polynomial expressions
which works at every good site. -/
structure SiteInputs (n : ℕ) (η : ℝ) extends SiteData n η where
  recover : Index n → FcExpr (Index n ⊕ FcParameter)
  recovery : ∀ y ∈ good, ∀ w, mapCoeff n (Complex.cosh η) w = y →
    ∀ j, (recover j).eval (Sum.elim y (tau y w)) = w j

namespace SiteInputs
variable {n : ℕ} {η : ℝ} (H : SiteInputs n η)

def inputs (y : Index n → ℂ) : Index n ⊕ FcParameter → FcMat n :=
  Sum.elim (fun i => y i • 1) (H.A y)

def operators (y : Index n → ℂ) (j : Index n) : FcMat n :=
  (H.recover j).matrix (H.inputs y)

theorem generic :
    H.good ⊆ fcRegular (mapCoeff n (Complex.cosh η)) H.operators := by
  intro y hy
  obtain ⟨S,hu,hS⟩ := H.frame y hy
  obtain ⟨w,hw,he⟩ := H.fibres y hy
  choose v hv hv' using fun i => H.bethe y hy (w i) ((he i).trans (H.coords y hy).symm)
  refine ⟨fun i => S *ᵥ v i, w, ?_, hw, he, ?_⟩
  · intro i hi
    exact hv i (Matrix.mulVec_injective_iff_isUnit.mpr hu (hi.trans (mulVec_zero _).symm))
  intro i j
  have hvr : ∀ k, H.inputs y k *ᵥ (S *ᵥ v i) =
      Sum.elim y (H.tau y (w i)) k • (S *ᵥ v i) := by
    rintro (a | u)
    · simp [inputs, smul_mulVec]
    · change H.A y u *ᵥ (S *ᵥ v i) = H.tau y (w i) u • (S *ᵥ v i)
      rw [mulVec_mulVec, hS, ← mulVec_mulVec, hv', mulVec_smul]
  have hj := ((H.recover j).eigen (l := 0) (by intro k; simp) hvr).2
  rw [H.recovery y hy (w i) (he i) j] at hj
  exact hj

include H in
theorem fullRank (hη : 0 < η) : FullRank n := by
  apply fullRank_of_dense_realization n (2 * Real.cosh η) (mapCoeff n (Complex.cosh η))
    (expressions n (Complex.cosh η)) (mapCoeff_eq n (Complex.cosh η)) H.operators 0
  · filter_upwards [H.diff] with y hy
    intro j
    apply (H.recover j).matrix_diff
    rintro (i | u)
    · change DifferentiableAt ℂ (fun a : Index n → ℂ => a i • (1 : FcMat n)) y
      exact (differentiableAt_apply (𝕜 := ℂ) i y).smul (differentiableAt_const _)
    · exact hy u
  · intro j
    apply (H.recover j).matrix_mem
    rintro (i | u)
    · exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
    · change H.A 0 u ∈ _
      rw [H.homogeneous]
      exact fc_homogeneous_mem n hη u.property
  · exact Filter.mem_of_superset H.dense (closure_mono H.generic)

end SiteInputs
end XXZ.Step37
