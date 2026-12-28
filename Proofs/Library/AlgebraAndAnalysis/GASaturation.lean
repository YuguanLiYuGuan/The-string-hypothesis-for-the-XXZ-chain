import XXZ.Paper93BGARegular
import XXZ.Paper93BGAPair
import XXZ.Paper93BGASpectral

/-! Equality of the homogeneous representation image with the entire
specialization of the saturated order. Surjectivity uses both the
inverse of the divided-difference matrix and the restricted expansion. -/
noncomputable section
open Polynomial Matrix Complex Finset
namespace XXZ.Paper93B.GA
open Step33 Step37 FcWronskian Step61.Site Step65.Det Bethe
variable {n : ℕ} {α : ℂ}

theorem image (h : Pivots n α) (p : Projection n) (M : FcMat n) :
    M ∈ h.representation.range ↔ p.InBasis α M := by
  constructor
  · rintro ⟨Q,rfl⟩
    exact (h.source_action Q).in_basis p
  intro hM
  obtain ⟨e,he⟩ := Restricted.expansion h
  have hu : (e.entries p α).det ≠ 0 := by
    apply (e.unit_iff p).mpr
    intro χ hχ hz
    apply nonzero_slice h e hχ
    rw [← e.image,hz,map_zero]
  have ht := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu))
  obtain ⟨χ,hχ⟩ := ht (p.coefficient α M)
  have hm : p.realize α (p.coefficient α M) = M := hM
  rw [←hm,←hχ,e.image]
  letI := e.finite
  exact h.representation.range.sum_mem fun i _ => h.representation.range.smul_mem (he i) _

theorem generators (h : Pivots n α) :
    Algebra.adjoin ℂ (Set.range (inhomogeneousSectorTransfer (2*n) n α 0)) =
      h.representation.range := by
  obtain ⟨P,hP,hE⟩ := regular_read n
  have he := hE α h.sinh_ne (pivot_all h) 0
  have hh (i : Index n) : recovered P (α,0) i = h.representation (MvPolynomial.X i) := by
    obtain ⟨M,hM,hx⟩ := h.input i
    exact ((hP.atCenter he i).eq hM).trans hx
  rw [generated hP he]
  refine le_antisymm (Algebra.adjoin_le ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,(hh i).symm⟩
  rintro _ ⟨Q,rfl⟩
  let S := Algebra.adjoin ℂ (Set.range (recovered P (α,0)))
  change h.representation Q ∈ S
  induction Q using MvPolynomial.induction_on with
  | C c => rw [h.scalar]; exact S.smul_mem S.one_mem _
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  | mul_X a i ha =>
    rw [map_mul,← hh]
    exact S.mul_mem ha (Algebra.subset_adjoin ⟨i,rfl⟩)

theorem cyclic (h : Pivots n α) :
    ∃ v : Word n → ℂ, ∀ w : Word n → ℂ, ∃! M : FcMat n,
      M ∈ h.representation.range ∧ M *ᵥ v = w := by
  let p := Projection.actual n
  obtain ⟨e⟩ := h.expansion
  obtain ⟨v,hv,_⟩ := regular h p e
  refine ⟨v,fun w => ?_⟩
  obtain ⟨x,hx⟩ := hv.2 w
  refine ⟨p.realize α x,⟨(image h p _).mpr (p.of_span α x rfl),hx⟩,?_⟩
  intro M hm
  have hh : p.realize α (p.coefficient α M) = M := (image h p M).mp hm.1
  have he : act p α v (p.coefficient α M) = w := by
    change p.realize α (p.coefficient α M) *ᵥ v = w
    rw [hh,hm.2]
  exact hh.symm.trans (congrArg (p.realize α) (hv.1 (he.trans hx.symm)))

theorem homogeneous (h : Flat.Regular n (2*cosh α)) :
    (∀ M : FcMat n, M ∈ (pivots h).representation.range ↔
      (Projection.actual n).InBasis α M) ∧
    (∃ v : Word n → ℂ, ∀ w : Word n → ℂ, ∃! M : FcMat n,
      M ∈ (pivots h).representation.range ∧ M *ᵥ v = w) ∧
    ∃ T : Matrix (Word n) (Word n) ℂ[X],
      (∀ i j, (T i j).natDegree ≤ 2*(2*n)) ∧
      (∀ u i j, (T i j).eval (exp (2*u)) =
        exp (2*u)^(2*n)*inhomogeneousSectorTransfer (2*n) n α 0 u i j) ∧
      Algebra.adjoin ℂ (Set.range (fun k : ℕ => T.map (fun P => P.coeff k))) =
        (pivots h).representation.range := by
  obtain ⟨T,hd,ht,he⟩ := spectral_coefficients α (0:FcSite n)
  exact ⟨image _ _,cyclic _,T,hd,ht,he.trans (generators _)⟩

end XXZ.Paper93B.GA

