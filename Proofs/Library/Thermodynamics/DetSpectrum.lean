import XXZ.PhaseFourDetCharacter

/-! Every character of the specialized saturated order occurs on
the physical spin space. Use a separating linear combination from
BetheJointStability. No semisimplicity is used. -/
noncomputable section
open Polynomial Matrix Complex Filter Finset
namespace XXZ.Step65.Det
open Step33 Step37 Step61.Site
variable {n : ℕ} {α : ℂ} {p : Projection n} {χ : Word n → ℂ}

namespace Projection

def realize (p : Projection n) (z : ℂ) : (Word n → ℂ) →ₗ[ℂ] FcMat n where
  toFun v := ∑ j, v j • p.member z j
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sum,smul_smul]

theorem left_inverse (v : Word n → ℂ) : p.coefficient α (p.realize α v) = v := by
  funext i
  change p.coefficient α (∑ j, v j • p.member α j) i = v i
  rw [p.coefficient_sum]
  simp [p.coefficients,Pi.single_apply]

theorem realize_mult (i : Word n) (v : Word n → ℂ) :
    p.realize α (p.mult α i *ᵥ v) = p.member α i * p.realize α v := by
  have hm : p.InBasis α (p.realize α v) := p.of_span _ v rfl
  have he := p.multiply α i hm
  rw [left_inverse] at he
  rw [he]
  have e : p.member α i * p.realize α v =
      ∑ j, v j • (p.member α i * p.member α j) := by
    change p.member α i * (∑ j, v j • p.member α j) = _
    rw [Matrix.mul_sum]
    exact sum_congr rfl fun _ _ => Matrix.mul_smul ..
  rw [e]
  change (∑ k, p.coefficient α (∑ j, v j • (p.member α i * p.member α j)) k •
    p.member α k) = _
  simp_rw [p.coefficient_sum,sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have h : (∑ k, p.coefficient α (p.member α i * p.member α j) k • p.member α k) =
      p.member α i * p.member α j := p.mul_mem α i j
  conv_rhs => rhs;rw [←h]
  rw [smul_sum]
  exact sum_congr rfl fun _ _ => by rw [smul_smul,mul_comm]

end Projection

theorem Character.spectral (h : Character p α χ) {κ : Type} [Fintype κ]
    (I : κ → Word n) (c : κ → ℂ) :
    (∑ i, c i * χ (I i)) ∈ spectrum ℂ (∑ i, c i • p.member α (I i)) := by
  let M := ∑ i, c i • p.member α (I i)
  let L := ∑ i, c i • p.mult α (I i)
  let x := ∑ i, c i * χ (I i)
  have hs : x ∈ spectrum ℂ Lᵀ := by
    apply (WallExchange.spectrum_mulVec_iff _ _).mpr
    refine ⟨χ,h.ne_zero,?_⟩
    simp only [L,x,transpose_sum,transpose_smul,sum_mulVec,smul_mulVec,h.products,
      smul_smul,sum_smul]
  rw [←Bethe.spectral_root_iff,charpoly_transpose,Bethe.spectral_root_iff] at hs
  obtain ⟨v,hv,he⟩ := (WallExchange.spectrum_mulVec_iff _ _).mp hs
  let B := p.realize α v
  have hn : B ≠ 0 := by
    intro hb
    have hh : p.realize α v = p.realize α 0 := hb.trans (map_zero _).symm
    exact hv (by simpa only [Projection.left_inverse] using congrArg (p.coefficient α) hh)
  have hh : M * B = x • B := by
    have eh := congrArg (p.realize α) he
    simp only [L,sum_mulVec,smul_mulVec,map_sum,map_smul,Projection.realize_mult] at eh
    simpa only [M,B,Matrix.sum_mul,Matrix.smul_mul] using eh
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  apply (WallExchange.spectrum_mulVec_iff _ _).mpr
  exact ⟨fun k => B k j,fun hz => hj (congrFun hz i),
    funext fun k => congrArg (fun A : FcMat n => A k j) hh⟩

theorem Character.physical (h : Character p α χ) :
    ∃ v : Word n → ℂ, v ≠ 0 ∧ ∀ i, p.member α i *ᵥ v = χ i • v := by
  classical
  let I := (Fintype.equivFin (Word n)).symm
  let S := fun i => (p.member α (I i)).charpoly.roots.toFinset
  obtain ⟨t,ht⟩ := Bethe.exists_separating_linear_combination S (χ ∘ I)
  obtain ⟨f,v,hv,he,hf⟩ := Bethe.joint_for_combination (fun i => p.member α (I i))
    (fun i j => p.member_commute α _ _) t _ (h.spectral I (fun i => t^i.val))
  have eq : f = χ ∘ I := by
    apply ht _ _ hf
    intro i
    exact Multiset.mem_toFinset.mpr ((Bethe.spectral_root_iff _ _).mpr
      ((WallExchange.spectrum_mulVec_iff _ _).mpr ⟨v,hv,he i⟩))
  refine ⟨v,hv,fun i => ?_⟩
  simpa only [eq,Function.comp_apply,I.apply_symm_apply] using he (I.symm i)

end XXZ.Step65.Det
