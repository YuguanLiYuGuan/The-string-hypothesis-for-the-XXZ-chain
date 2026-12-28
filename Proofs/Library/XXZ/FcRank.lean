import XXZ.FcMain
import XXZ.Step37Commutant
import XXZ.Step37RealBasis

/-! Generic rank from one specialization with separated joint characters.
Finite-chain review §§2, 6.2. Evaluation is only applied to polynomial
matrices, without choosing values for rational functions with a pole. -/
noncomputable section
open Polynomial Matrix
namespace XXZ.Step37
open Step33

theorem joint_finrank_le (n : ℕ) :
    Module.finrank (RatFunc ℚ) (jointAlgebra n) ≤ (2*n).choose n := by
  rw [← sector_card]
  apply cmt_finrank_adjoin_le
  · rintro _ ⟨j,rfl⟩
    rw [← Matrix.transpose_map, grm_transferCoeff_transpose]
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [← Matrix.map_mul, ← Matrix.map_mul, (coeffCommute_all n i j).eq]

section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Joint interpolation within the generated algebra. The eigenvectors need
not have been proved linearly independent in advance. -/
theorem fc_interpolate (A : Subalgebra ℂ (Matrix ι ι ℂ))
    (B : κ → Matrix ι ι ℂ) (hB : ∀ j, B j ∈ A)
    (r : ι → ι → ℂ) (b : ι → κ → ℂ)
    (hb : Function.Injective b) (he : ∀ i j, (B j) *ᵥ r i = b i j • r i)
    (i : ι) : ∃ p : A, ∀ j : ι, (p.val *ᵥ r j) = if i = j then r j else 0 := by
  suffices h : ∀ S : Finset ι, i ∉ S → ∃ p : A, p.val *ᵥ r i = r i ∧
      ∀ j ∈ S, p.val *ᵥ r j = 0 by
    obtain ⟨p,hp,hz⟩ := h (Finset.univ.erase i) (by simp)
    refine ⟨p, fun j => ?_⟩
    by_cases hij : i = j
    · subst j; simpa using hp
    · simpa [hij] using hz j (by simp [Ne.symm hij])
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨1, by simp, by simp⟩
  | @insert j S _ ih =>
    intro hn
    obtain ⟨hij,hS⟩ := not_or.mp (by simpa only [Finset.mem_insert] using hn)
    obtain ⟨p,hp,hz⟩ := ih hS
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (mt (@hb i j) hij)
    let q := (b i k - b j k)⁻¹ • (B k - b j k • (1 : Matrix ι ι ℂ))
    have hq : q ∈ A := A.smul_mem (A.sub_mem (hB k) (A.smul_mem A.one_mem _)) _
    refine ⟨⟨p.val * q,A.mul_mem p.property hq⟩, ?_, ?_⟩
    · change (p.val * q) *ᵥ r i = _
      rw [← Matrix.mulVec_mulVec]
      unfold q
      rw [smul_mulVec, sub_mulVec, he, smul_mulVec, one_mulVec, ← sub_smul,
        inv_smul_smul₀ (sub_ne_zero.mpr hk), hp]
    · intro l hl
      change (p.val * q) *ᵥ r l = _
      rcases Finset.mem_insert.mp hl with rfl | h
      · unfold q
        rw [← Matrix.mulVec_mulVec]
        rw [smul_mulVec, sub_mulVec, he, smul_mulVec, one_mulVec, sub_self,
          smul_zero, mulVec_zero]
      · have hk := hz l h
        unfold q
        rw [← Matrix.mulVec_mulVec, smul_mulVec, sub_mulVec, he, smul_mulVec, one_mulVec,
          ← sub_smul, mulVec_smul, mulVec_smul, hk, smul_zero, smul_zero]

theorem fc_card_le (A : Subalgebra ℂ (Matrix ι ι ℂ))
    (B : κ → Matrix ι ι ℂ) (hB : ∀ j, B j ∈ A)
    (r : ι → ι → ℂ) (b : ι → κ → ℂ)
    (hr : ∀ i, r i ≠ 0) (hb : Function.Injective b)
    (he : ∀ i j, (B j) *ᵥ r i = b i j • r i) :
    Fintype.card ι ≤ Module.finrank ℂ A := by
  choose p hp using fc_interpolate A B hB r b hb he
  have hi : LinearIndependent ℂ p := by
    rw [Fintype.linearIndependent_iff]
    intro c h j
    have h' := congrArg (fun a : A => A.val.toLinearMap a *ᵥ r j) h
    simp only [map_sum, map_smul, map_zero, sum_mulVec, smul_mulVec, zero_mulVec] at h'
    change ∑ i, c i • ((p i).val *ᵥ r j) = 0 at h'
    simpa [hp, smul_ite, smul_eq_zero, hr j] using h'
  exact hi.fintype_card_le_finrank

end

/-- Complex algebra of the transfer coefficients at one finite parameter. -/
def fcAlgebra (n : ℕ) (x : ℂ) : Subalgebra ℂ (Matrix (Word n) (Word n) ℂ) :=
  Algebra.adjoin ℂ (Set.range fun j : ℕ =>
    (transferCoeff n j).map (eval₂RingHom (algebraMap ℚ ℂ) x))

theorem fc_specialization_le (n : ℕ) (x : ℂ) :
    Module.finrank ℂ (fcAlgebra n x) ≤ Module.finrank (RatFunc ℚ) (jointAlgebra n) := by
  let φ := eval₂RingHom (algebraMap ℚ ℂ) x
  let b := (orderBasis n).2
  let f := fun i => (b i).val.map φ
  let V := Submodule.span ℂ (Set.range f)
  have hall (a : order n) : a.val.map φ ∈ V := by
    have h : a.val.map φ = ∑ i, φ (b.repr a i) • f i := by
      have he := congrArg (order n).subtype (b.sum_repr a)
      rw [map_sum] at he
      ext i j
      have h := congrArg (fun m => φ (m i j)) he
      simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] at h
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, f]
      exact h.symm
    rw [h]
    exact Submodule.sum_mem _ (fun i _ => V.smul_mem _ (Submodule.subset_span (Set.mem_range_self i)))
  have hone : (1 : Matrix (Word n) (Word n) ℂ) ∈ V := by
    simpa using hall ⟨1,one_mem_orderOf (jointAlgebra n)⟩
  have hmul : ∀ {a b}, a ∈ V → b ∈ V → a*b ∈ V := by
    intro a b' ha hb
    refine Submodule.span_induction₂ (p := fun a b _ _ => a*b ∈ V) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      unfold f
      rw [← Matrix.map_mul]
      exact hall ⟨_,mul_mem_orderOf (jointAlgebra n) (b i).property (b j).property⟩
    · intros; simp
    · intros; simp
    · intro a b c _ _ _ h k; rw [add_mul]; exact V.add_mem h k
    · intro a b c _ _ _ h k; rw [mul_add]; exact V.add_mem h k
    · intro r a b _ _ h; rw [smul_mul_assoc]; exact V.smul_mem _ h
    · intro r a b _ _ h; rw [mul_smul_comm]; exact V.smul_mem _ h
  have hmem : (fcAlgebra n x).toSubmodule ≤ V := by
    intro a ha
    change a ∈ Algebra.adjoin ℂ _ at ha
    induction ha using Algebra.adjoin_induction with
    | mem a h =>
      obtain ⟨j,rfl⟩ := h
      exact hall ⟨_,transferCoeff_mem_order n j⟩
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact V.smul_mem r hone
    | add _ _ _ _ h k => exact V.add_mem h k
    | mul _ _ _ _ h k => exact hmul h k
  exact (Submodule.finrank_mono hmem).trans
    ((finrank_range_le_card f).trans_eq (card_basis_orderOf (jointAlgebra n) b))

theorem fullRank_of_joint_values {κ : Type*} (n : ℕ) (x : ℂ)
    (B : κ → Matrix (Word n) (Word n) ℂ) (hB : ∀ j, B j ∈ fcAlgebra n x)
    (r : Word n → Word n → ℂ) (b : Word n → κ → ℂ)
    (hr : ∀ i, r i ≠ 0) (hb : Function.Injective b)
    (he : ∀ i j, (B j) *ᵥ r i = b i j • r i) : FullRank n := by
  apply le_antisymm (joint_finrank_le n)
  rw [← sector_card]
  exact (fc_card_le _ B hB r b hr hb he).trans (fc_specialization_le n x)

end XXZ.Step37
