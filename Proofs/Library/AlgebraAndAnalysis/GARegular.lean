import XXZ.Paper93BGARecovery
import Mathlib.Algebra.Module.Submodule.Union

/-! Theorem 2.4. No semisimplicity at complex specializations.
Apply the transposed multiplication matrices to the kernel of
evaluation on a vector. Adapt the joint-vector argument from
PhaseFourDetCharacter to that kernel. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
namespace XXZ.Paper93B.GA
open Step33 Step37 FcWronskian Step61.Site Step65.Det
variable {n : ℕ} {α : ℂ} {p : Projection n} {χ : Word n → ℂ}

theorem character_finite (p : Projection n) (α : ℂ) :
    {χ | Character p α χ}.Finite := by
  classical
  let S := fun i => (p.member α i).charpoly.roots.toFinset
  refine (Set.Finite.pi' (t:=fun i => (S i : Set ℂ)) (fun i => (S i).finite_toSet)).subset ?_
  intro χ h
  obtain ⟨v,hv,he⟩ := (show Character p α χ from h).physical
  exact fun i => Multiset.mem_toFinset.mpr ((Bethe.spectral_root_iff _ _).mpr
    ((WallExchange.spectrum_mulVec_iff _ _).mpr ⟨v,hv,he i⟩))

theorem nonzero_slice (h : Pivots n α) (e : Expansion n α)
    (hχ : Character p α χ) : e.slice p χ α ≠ 0 := by
  obtain ⟨v,w,hv,he,hw,hs⟩ := hχ.solution h
  obtain ⟨M,hM,hm⟩ := h.nonzero_of_jets h.site_jets v w hv hw hs
  rw [←hM.eq (e.action he hw hv)]
  exact hm

theorem separating_vector (h : Pivots n α) (e : Expansion n α) (p : Projection n) :
    ∃ v : Word n → ℂ, ∀ χ, Character p α χ → e.slice p χ α *ᵥ v ≠ 0 := by
  classical
  let I := {χ // Character p α χ}
  let _ : Fintype I := (character_finite p α).fintype
  let V := fun i : I => LinearMap.ker (e.slice p i.val α).toLin'
  have ht (i : I) : V i ≠ ⊤ := by
    intro he
    have hz : (e.slice p i.val α).toLin' = 0 := LinearMap.ker_eq_top.mp he
    exact nonzero_slice h e i.property (Matrix.toLin'.injective (hz.trans (map_zero _).symm))
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V ht
  exact ⟨v,fun χ hχ => hv ⟨χ,hχ⟩⟩

def act (p : Projection n) (α : ℂ) (v : Word n → ℂ) :
    (Word n → ℂ) →ₗ[ℂ] (Word n → ℂ) where
  toFun x := p.realize α x *ᵥ v
  map_add' a b := by rw [map_add,add_mulVec]
  map_smul' c a := by rw [map_smul,smul_mulVec]; rfl

theorem regular (h : Pivots n α) (p : Projection n) (e : Expansion n α) :
    ∃ v : Word n → ℂ, Function.Bijective (act p α v) ∧
      ∀ i x, act p α v (p.mult α i *ᵥ x) = p.member α i *ᵥ act p α v x := by
  classical
  obtain ⟨v,hv⟩ := separating_vector h e p
  let F := act p α v
  let E := e.entries p α
  have hm (i x) : F (p.mult α i *ᵥ x) = p.member α i *ᵥ F x := by
    change p.realize α (p.mult α i *ᵥ x) *ᵥ v =
      p.member α i *ᵥ (p.realize α x *ᵥ v)
    rw [Projection.realize_mult,mulVec_mulVec]
  let G := F.comp E.toLin'
  have hg : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hn
    let I := (Fintype.equivFin (Word n)).symm
    let T := fun i => Matrix.toLin' ((p.mult α (I i))ᵀ)
    have hc (i j) : Commute (T i) (T j) := by
      apply LinearMap.ext
      intro w
      change (p.mult α (I i))ᵀ *ᵥ ((p.mult α (I j))ᵀ *ᵥ w) =
        (p.mult α (I j))ᵀ *ᵥ ((p.mult α (I i))ᵀ *ᵥ w)
      rw [mulVec_mulVec,mulVec_mulVec,←transpose_mul,←transpose_mul,(p.commute α _ _).eq]
    have hi (i) : Set.MapsTo (T i) (LinearMap.ker G) (LinearMap.ker G) := by
      intro w hw
      change F (E *ᵥ w) = 0 at hw
      change F (E *ᵥ ((p.mult α (I i))ᵀ *ᵥ w)) = 0
      rw [mulVec_mulVec,show E * (p.mult α (I i))ᵀ = p.mult α (I i) * E from
        (e.balanced p (I i)).symm,←mulVec_mulVec,hm,hw,mulVec_zero]
    obtain ⟨f,w,hw,h0,hf⟩ := Bethe.exists_joint_eigenvector_in _ T hc _ hn hi
    let g := f ∘ I.symm
    have hh (i) : (p.mult α i)ᵀ *ᵥ w = g i • w := by
      have hx : (p.mult α (I (I.symm i)))ᵀ *ᵥ w = f (I.symm i) • w := hf (I.symm i)
      simpa only [I.apply_symm_apply,g,Function.comp_apply] using hx
    obtain ⟨hχ,t,ht,he⟩ := Step65.Det.normalize h0 hh
    change p.realize α (e.entries p α *ᵥ w) *ᵥ v = 0 at hw
    rw [he,mulVec_smul,map_smul,e.image,smul_mulVec] at hw
    exact hv g hχ ((smul_eq_zero.mp hw).resolve_left ht)
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hg y
    exact ⟨E *ᵥ x,hx⟩
  exact ⟨v,⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩,hm⟩

end XXZ.Paper93B.GA
