import XXZ.PhaseFourDetAdjoint

/-! The remaining perfectness test can be made one character at a
time. If the coefficient matrix of the divided-difference element
has a kernel, that kernel is invariant under all transposed
multiplication operators of the specialized saturated algebra. -/
noncomputable section
open Polynomial Matrix Complex Filter Finset
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step61.Site Arithmetic
variable {n : ℕ} {α : ℂ} {p : Projection n}

/-- Character in the specialized saturated basis. The second relation
says χ(Y_i Y_j) = χ(Y_i) χ(Y_j) for every pair of basis elements. -/
structure Character (p : Projection n) (α : ℂ) (χ : Word n → ℂ) : Prop where
  one : p.unit α ⬝ᵥ χ = 1
  products : ∀ i, (p.mult α i)ᵀ *ᵥ χ = χ i • χ

theorem Character.ne_zero {χ : Word n → ℂ} (h : Character p α χ) : χ ≠ 0 := by
  intro he
  have eq := h.one
  rw [he,dotProduct_zero] at eq
  exact zero_ne_one eq

theorem normalize {v f : Word n → ℂ} (hv : v ≠ 0)
    (h : ∀ i, (p.mult α i)ᵀ *ᵥ v = f i • v) :
    Character p α f ∧ ∃ t : ℂ, t ≠ 0 ∧ v = t • f := by
  let t := p.unit α ⬝ᵥ v
  have he : v = t • f := by
    funext i
    have h' := Matrix.dotProduct_transpose_mulVec (p.mult α i) (p.unit α) v
    rw [h,dotProduct_smul,p.mult_unit,dotProduct_single,mul_one] at h'
    exact h'.symm.trans (mul_comm _ _)
  have ht : t ≠ 0 := fun eq => hv (by rw [he,eq,zero_smul])
  refine ⟨⟨?_,?_⟩,t,ht,he⟩
  · have h1 : t = t * (p.unit α ⬝ᵥ f) :=
      (congrArg (fun w => p.unit α ⬝ᵥ w) he).trans (dotProduct_smul _ _ _)
    exact mul_left_cancel₀ ht (h1.symm.trans (mul_one _).symm)
  intro i
  have hh := h i
  rw [he,mulVec_smul,smul_comm (f i)] at hh
  exact smul_right_injective _ ht hh

theorem Expansion.singular (e : Expansion n α) (p : Projection n)
    (hs : (e.entries p α).det = 0) :
    ∃ χ, Character p α χ ∧ e.entries p α *ᵥ χ = 0 := by
  classical
  let C := e.entries p α
  let I := (Fintype.equivFin (Word n)).symm
  let T (i) := Matrix.toLin' ((p.mult α (I i))ᵀ)
  let V := LinearMap.ker C.toLin'
  have hv : V ≠ ⊥ := by
    obtain ⟨w,hw,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
    have hm : w ∈ V := LinearMap.mem_ker.mpr h0
    exact fun g => hw (by simpa [g] using hm)
  have hc (i j) : Commute (T i) (T j) := by
    apply LinearMap.ext
    intro w
    change (p.mult α (I i))ᵀ *ᵥ ((p.mult α (I j))ᵀ *ᵥ w) =
      (p.mult α (I j))ᵀ *ᵥ ((p.mult α (I i))ᵀ *ᵥ w)
    rw [mulVec_mulVec,mulVec_mulVec,←transpose_mul,←transpose_mul,(p.commute α _ _).eq]
  have hi (i) : Set.MapsTo (T i) V V := by
    intro w hw
    change e.entries p α *ᵥ w = 0 at hw
    change e.entries p α *ᵥ ((p.mult α (I i))ᵀ *ᵥ w) = 0
    rw [mulVec_mulVec,←e.balanced,←mulVec_mulVec,hw,mulVec_zero]
  obtain ⟨f,v,hv,h0,hf⟩ := Bethe.exists_joint_eigenvector_in _ T hc V hv hi
  let g := f ∘ I.symm
  have hg (i) : (p.mult α i)ᵀ *ᵥ v = g i • v := by
    have h : (p.mult α (I (I.symm i)))ᵀ *ᵥ v = f (I.symm i) • v := hf (I.symm i)
    simpa only [I.apply_symm_apply,g,Function.comp_apply] using h
  obtain ⟨hχ,t,ht,he⟩ := normalize h0 hg
  change e.entries p α *ᵥ v = 0 at hv
  rw [he,mulVec_smul] at hv
  exact ⟨g,hχ,(smul_eq_zero.mp hv).resolve_left ht⟩

theorem Expansion.unit_iff (e : Expansion n α) (p : Projection n) :
    (e.entries p α).det ≠ 0 ↔ ∀ χ, Character p α χ → e.entries p α *ᵥ χ ≠ 0 := by
  constructor
  · exact fun h χ hc h0 => h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨χ,hc.ne_zero,h0⟩)
  intro h he
  obtain ⟨χ,hχ,h0⟩ := e.singular p he
  exact h χ hχ h0

theorem Expansion.matches_of_characters (e : Expansion n α) (p : Projection n)
    (h : Pivots n α) (hu : ∀ χ, Character p α χ → e.entries p α *ᵥ χ ≠ 0) :
    (poly n).rootMultiplicity (2*cosh α) =
      (polyC (xxzPoly n)).rootMultiplicity (2*cosh α) :=
  e.matches p h ((e.unit_iff p).mpr hu)

end XXZ.Step65.Det
