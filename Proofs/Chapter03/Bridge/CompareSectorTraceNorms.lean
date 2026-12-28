import Bridge.StepsLocalMean
import StringsIX.BoundaryNode
import AnnalsGibbs.ClaudeTBARes6

/-!
**(3.6)**, 03_gibbs.tex:176-186, for the finite chains.  Let ρ and ρ' be the normalized Gibbs states in the sector N = M of two
chains with the same b and Δ and with different boundary terms; each of them is open with two end fields or periodic with a twist.

* `sector_compare`: ρ ≤ Cρ', and ‖ρ^{1/2}Aρ^{1/2}‖₁ ≤ C‖ρ'^{1/2}Aρ'^{1/2}‖₁ for every operator A on the sector.  The constant C
  depends only on a bound of the parameters, not on L, M and the twists.
* `sector_sqrt`: ‖ρ^{1/2}ρ'^{-1/2}‖ ≤ √C.
* `sector_mean`: if A is diagonal in an orthonormal basis of eigenvectors at the second boundary, the right side is C times the
  Gibbs mean of the absolute eigenvalues of A.  No common basis of the two chains is used.

The comparison of the states is `Boundary.gibbs_domination` in StringsIX, the inequality for the norms is `Res.sand`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open Finset
open scoped InnerProductSpace ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.Boundary Matrix
open Step61.Site.Fusion.Spin.Pass (Bits)

variable {I J : Type} [Fintype I] [Fintype J] {L M : ℕ}

/-- The inner product of two vectors of the sector and of their images in the full space. -/
theorem lift_dot (u v : EuclideanSpace ℂ (SectorWords L M)) :
    star (liftVector u).ofLp ⬝ᵥ (liftVector v).ofLp = ⟪u, v⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm (v.ofLp), dotProduct, dotProduct,
    ← Fintype.sum_subtype_add_sum_subtype (fun w : Bits L => Bethe.numberDown w = M), add_comm,
    Finset.sum_eq_zero (fun j _ => by simp [liftVector, j.property]), zero_add]
  exact sum_congr rfl fun j _ => by simp [liftVector, j.property]

/-- ⟨ρv, v⟩ = Σ_i p_i|⟨e_i, v⟩|² for the operator ρ with the eigenvalues p_i in the basis e_i. -/
theorem quad_diagB {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (e : OrthonormalBasis I ℂ V) (p : I → ℝ) (v : V) :
    ⟪Res.diagB e (fun i => (p i : ℂ)) v, v⟫_ℂ = ((∑ i, p i * ‖⟪e i, v⟫_ℂ‖^2 : ℝ) : ℂ) := by
  unfold Res.diagB
  rw [sum_apply, sum_inner, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_apply, InnerProductSpace.rankOne_apply, smul_smul, inner_smul_left, map_mul, Complex.conj_ofReal, mul_assoc,
    Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]

theorem unit_diagB {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (e : OrthonormalBasis I ℂ V) {c : I → ℂ}
    (hc : ∀ i, c i ≠ 0) : IsUnit (Res.diagB e c) := by
  have h1 : ∀ i, (1 : V →L[ℂ] V) (e i) = (1:ℂ) • e i := fun i => by simp
  refine ⟨⟨Res.diagB e c, Res.diagB e fun i => (c i)⁻¹, ?_, ?_⟩, rfl⟩ <;> rw [Res.diagB_mul, Res.eq_diagB e h1] <;> congr 1 <;>
    funext i
  · exact mul_inv_cancel₀ (hc i)
  · exact inv_mul_cancel₀ (hc i)

/-- The normalized Gibbs state in the sector N = M: the operator with the eigenvalues e^{-bE_i}/Σ_j e^{-bE_j} in the orthonormal
basis e_i of eigenvectors of the Hamiltonian. -/
def sectorState (b : ℝ) (e : SectorBasis I L M) (E : I → ℝ) :
    EuclideanSpace ℂ (SectorWords L M) →L[ℂ] EuclideanSpace ℂ (SectorWords L M) :=
  Res.diagB e fun i => ((boltzmann (fun i => -b * E i) i : ℝ) : ℂ)

/-- **(3.6) for the finite chains**: ρ ≤ Cρ' and ‖ρ^{1/2}Aρ^{1/2}‖₁ ≤ C‖ρ'^{1/2}Aρ'^{1/2}‖₁ for the normalized Gibbs states in the
sector N = M at two boundaries.  C depends only on the bound R of the parameters. -/
theorem sector_compare (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ b Δ gL gR φ gL' gR' φ' : ℝ, |b| ≤ R → |Δ| ≤ R → |gL| ≤ R → |gR| ≤ R →
    |gL'| ≤ R → |gR'| ≤ R → ∀ (periodic periodic' : Bool) (L M : ℕ) {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
      [Nonempty J] (e : SectorBasis I L M) (E : I → ℝ) (e' : SectorBasis J L M) (E' : J → ℝ), Eigen Δ gL gR φ periodic e E →
      Eigen Δ gL' gR' φ' periodic' e' E' →
      sectorState b e E ≤ (C : ℂ) • sectorState b e' E' ∧
      ∀ A, Res.wN (sectorState b e E) A ≤ C * Res.wN (sectorState b e' E') A := by
  have hC : 0 < cost (16*(0 + pairBound R R) + (2*R*R + 2*R*R)) := by unfold cost; positivity
  refine ⟨cost (16*(0 + pairBound R R) + (2*R*R + 2*R*R)), hC,
    fun b Δ gL gR φ gL' gR' φ' hb hΔ hgL hgR hgL' hgR' periodic periodic' L M I J _ _ _ _ e E e' E' he he' => ?_⟩
  have hR : 0 ≤ R := (abs_nonneg b).trans hb
  have h3 : ∀ g : ℝ, |g| ≤ R → |2*b*g| ≤ 2*R*R := fun g hg => by
    rw [abs_mul, abs_mul, abs_two]
    gcongr
  have hbd : ∀ g g' : ℝ, |g| ≤ R → |g'| ≤ R → bound b 0 Δ g g' ≤ 16*(0 + pairBound R R) + (2*R*R + 2*R*R) := fun g g' hg hg' =>
    add_le_add (mul_le_mul_of_nonneg_left (add_le_add abs_zero.le (pairBound_mono hb hΔ)) (by norm_num))
      (add_le_add (h3 g hg) (h3 g' hg'))
  have h := gibbs_domination e e' E E' b Δ gL gR φ gL' gR' φ' _ periodic periodic' (hbd gL gR hgL hgR)
    (hbd gL' gR' hgL' hgR') he he'
  generalize cost (16*(0 + pairBound R R) + (2*R*R + 2*R*R)) = C at h hC ⊢
  have h1 : sectorState b e E ≤ (C : ℂ) • sectorState b e' E' := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
    intro v
    have h4 := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (liftVector v).ofLp)).1
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, energy, energy, ← Complex.ofReal_mul,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h4
    simp only [StringsIX.Boundary.vec, lift_dot, norm_inner_symm v] at h4
    unfold sectorState
    rw [sub_apply, smul_apply, inner_sub_left, inner_smul_left, Complex.conj_ofReal, quad_diagB, quad_diagB, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, RCLike.re_eq_complex_re, Complex.ofReal_re]
    exact ⟨rfl, h4⟩
  refine ⟨h1, Res.sand (Res.diagB_nonneg e fun i => boltzmann_nonneg _ i) (Res.diagB_nonneg e' fun i => boltzmann_nonneg _ i)
    (unit_diagB e' fun i => Complex.ofReal_ne_zero.2 (div_pos (Real.exp_pos _) (sum_weight_pos _)).ne') hC.le h1⟩

/-- (3.6) for an operator that is diagonal in a basis of eigenvectors at the second boundary (03_gibbs.tex:184-186): the right
side is the Gibbs mean of the absolute eigenvalues. -/
theorem sector_mean (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ b Δ gL gR φ gL' gR' φ' : ℝ, |b| ≤ R → |Δ| ≤ R → |gL| ≤ R → |gR| ≤ R →
    |gL'| ≤ R → |gR'| ≤ R → ∀ (periodic periodic' : Bool) (L M : ℕ) {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
      [Nonempty J] (e : SectorBasis I L M) (E : I → ℝ) (e' : SectorBasis J L M) (E' : J → ℝ), Eigen Δ gL gR φ periodic e E →
      Eigen Δ gL' gR' φ' periodic' e' E' →
      ∀ (A : EuclideanSpace ℂ (SectorWords L M) →L[ℂ] EuclideanSpace ℂ (SectorWords L M)) (a : J → ℂ),
        (∀ j, A (e' j) = a j • e' j) →
      Res.wN (sectorState b e E) A ≤ C * ∑ j, boltzmann (fun j => -b * E' j) j * ‖a j‖ := by
  obtain ⟨C, hC, H⟩ := sector_compare R
  refine ⟨C, hC, fun b Δ gL gR φ gL' gR' φ' hb hΔ hgL hgR hgL' hgR' periodic periodic' L M I J _ _ _ _ e E e' E' he he' A a
    ha => ?_⟩
  have h := (H b Δ gL gR φ gL' gR' φ' hb hΔ hgL hgR hgL' hgR' periodic periodic' L M e E e' E' he he').2 A
  rwa [Res.wN_diag (ρ := sectorState b e' E') (p := fun j => boltzmann (fun j => -b * E' j) j) e'
    (fun j => boltzmann_nonneg _ j) (Res.diagB_apply e' _) ha] at h

/-- If ρ ≤ Cρ' and S is a right inverse of ρ'^{1/2}, then ‖ρ^{1/2}S‖ ≤ √C. -/
theorem sqrt_norm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ρ ρ' S : V →L[ℂ] V} (h0 : 0 ≤ ρ)
    (h0' : 0 ≤ ρ') {C : ℝ} (hC : 0 ≤ C) (h : ρ ≤ (C : ℂ) • ρ') (hS : CFC.sqrt ρ' * S = 1) : ‖CFC.sqrt ρ * S‖ ≤ √C := by
  have sq : ∀ {T : V →L[ℂ] V} (_ : 0 ≤ T) (y : V), ‖CFC.sqrt T y‖ ^ 2 = (⟪T y, y⟫_ℂ).re := fun {T} hT y => by
    nth_rw 2 [← CFC.sqrt_mul_sqrt_self T hT]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, (CFC.sqrt_nonneg T).isSelfAdjoint.star_eq]
    rfl
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C) fun x => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x))
  have h1 := (ContinuousLinearMap.le_def.1 h).re_inner_nonneg_left (S x)
  rw [sub_apply, inner_sub_left, map_sub, smul_apply, inner_smul_left, Complex.conj_ofReal,
    show RCLike.re ((C:ℂ) * ⟪ρ' (S x), S x⟫_ℂ) = C * (⟪ρ' (S x), S x⟫_ℂ).re from Complex.re_ofReal_mul _ _] at h1
  have h2 : ‖CFC.sqrt ρ' (S x)‖ ^ 2 = ‖x‖ ^ 2 := by rw [← mul_apply_eq_comp, hS, one_apply_eq_self]
  rw [mul_pow, Real.sq_sqrt hC, mul_apply_eq_comp, sq h0, ← h2, sq h0']
  exact sub_nonneg.1 h1

/-- ‖ρ^{1/2}ρ'^{-1/2}‖ ≤ √C in the sector N = M (03_gibbs.tex:179), with the constant of `sector_compare`. -/
theorem sector_sqrt (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ b Δ gL gR φ gL' gR' φ' : ℝ, |b| ≤ R → |Δ| ≤ R → |gL| ≤ R → |gR| ≤ R →
    |gL'| ≤ R → |gR'| ≤ R → ∀ (periodic periodic' : Bool) (L M : ℕ) {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
      [Nonempty J] (e : SectorBasis I L M) (E : I → ℝ) (e' : SectorBasis J L M) (E' : J → ℝ), Eigen Δ gL gR φ periodic e E →
      Eigen Δ gL' gR' φ' periodic' e' E' →
      IsUnit (CFC.sqrt (sectorState b e' E')) ∧
      ‖CFC.sqrt (sectorState b e E) * Ring.inverse (CFC.sqrt (sectorState b e' E'))‖ ≤ √C := by
  obtain ⟨C, hC, H⟩ := sector_compare R
  refine ⟨C, hC, fun b Δ gL gR φ gL' gR' φ' hb hΔ hgL hgR hgL' hgR' periodic periodic' L M I J _ _ _ _ e E e' E' he he' => ?_⟩
  have h0' : 0 ≤ sectorState b e' E' := Res.diagB_nonneg e' fun i => boltzmann_nonneg _ i
  have hu : IsUnit (CFC.sqrt (sectorState b e' E')) := (CFC.isUnit_sqrt_iff _ h0').2
    (unit_diagB e' fun i => Complex.ofReal_ne_zero.2 (div_pos (Real.exp_pos _) (sum_weight_pos _)).ne')
  exact ⟨hu, sqrt_norm (Res.diagB_nonneg e fun i => boltzmann_nonneg _ i) h0' hC.le
    (H b Δ gL gR φ gL' gR' φ' hb hΔ hgL hgR hgL' hgR' periodic periodic' L M e E e' E' he he').1 (Ring.mul_inverse_cancel _ hu)⟩

#print axioms sector_compare
#print axioms sector_mean
#print axioms sector_sqrt
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
