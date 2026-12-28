import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite interpolation for a simultaneous diagonalization. The same
argument as FcRank.fc_interpolate works with repeated characters by
indexing the target values by the image rather than by the whole basis. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step60.Direct

variable {K G I J : Type} [Field K] [Fintype G] [DecidableEq G]
  [Fintype I] [DecidableEq I]

theorem diagonal_rank (U V : Matrix I I K) (hV : V * U = 1)
    (A : J → Matrix I I K) (d : I → G) (hd : Function.Surjective d)
    (f : J → G → K) (h : ∀ j, A j * U = U * diagonal (fun i => f j (d i)))
    (hs : ∀ a b, a ≠ b → ∃ j, f j a ≠ f j b) :
    Module.finrank K (Algebra.adjoin K (Set.range A)) = Fintype.card G := by
  let S := Algebra.adjoin K (Set.range A)
  have hU : U*V = 1 := mul_eq_one_comm.mp hV
  let F : (G → K) →ₗ[K] Matrix I I K :=
    { toFun := fun y => U * diagonal (fun i => y (d i)) * V
      map_add' := by
        intro y z
        simp only [Pi.add_apply]
        rw [show diagonal (fun i => y (d i) + z (d i)) =
          diagonal (fun i => y (d i)) + diagonal (fun i => z (d i)) from
          (diagonal_add _ _).symm,mul_add,add_mul]
      map_smul' := by
        intro c y
        simp only [Pi.smul_apply,RingHom.id_apply]
        rw [show diagonal (fun i => c • y (d i)) = c • diagonal (fun i => y (d i)) from
          diagonal_smul c _,Matrix.mul_smul,Matrix.smul_mul] }
  have hF (y : G → K) : F y = U * diagonal (fun i => y (d i)) * V := rfl
  have hone : F 1 = 1 := by simp only [hF,Pi.one_apply,diagonal_one,mul_one,hU]
  have hm (y z : G → K) : F (y*z) = F y * F z := by
    simp only [hF,Pi.mul_apply]
    rw [←mul_assoc _ (U*_ ),←mul_assoc _ U, mul_assoc _ V, hV,mul_one,
      mul_assoc U (diagonal (fun i => y (d i))) (diagonal (fun i => z (d i))),diagonal_mul_diagonal]
  have hg (j : J) : F (f j) = A j := by rw [hF,← h,mul_assoc,hU,mul_one]
  have hu : S.toSubmodule ≤ LinearMap.range F := by
    intro B hB
    change B ∈ Algebra.adjoin K (Set.range A) at hB
    induction hB using Algebra.adjoin_induction with
    | mem M hM =>
      obtain ⟨j,rfl⟩ := hM
      exact ⟨_,hg j⟩
    | algebraMap c =>
      exact ⟨c • 1,by rw [map_smul,hone,Algebra.algebraMap_eq_smul_one]⟩
    | add M N _ _ hM hN => exact add_mem hM hN
    | mul M N _ _ hM hN =>
      obtain ⟨y,rfl⟩ := hM
      obtain ⟨z,rfl⟩ := hN
      exact ⟨_,hm y z⟩
  have hlin : Function.Injective F := by
    intro y z he
    have eq := congrArg (fun P : Matrix I I K => V * P * U) he
    simp only [hF,←mul_assoc,hV,one_mul] at eq
    rw [mul_assoc,hV,mul_one,mul_assoc,hV,mul_one] at eq
    funext g
    obtain ⟨i,rfl⟩ := hd g
    exact congrFun (diagonal_injective eq) i
  have hdelta (a : G) : F (Pi.single a 1) ∈ S := by
    have gen (s : Finset G) (ha : a ∉ s) :
        ∃ y, F y ∈ S ∧ y a = 1 ∧ ∀ j ∈ s, y j = 0 := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1,by rw [hone];exact S.one_mem,rfl,by simp⟩
      | @insert b s _ ih =>
        obtain ⟨hab,ha'⟩ := not_or.mp (by simpa only [mem_insert] using ha)
        obtain ⟨y,hy,hu,hz⟩ := ih ha'
        obtain ⟨j,hj⟩ := hs _ _ hab
        refine ⟨y * ((f j a - f j b)⁻¹ • (f j - f j b • 1)), ?_,?_,?_⟩
        · rw [hm,map_smul,map_sub,map_smul,hg,hone]
          exact S.mul_mem hy (S.smul_mem (S.sub_mem
            (Algebra.subset_adjoin (Set.mem_range_self _)) (S.smul_mem S.one_mem _)) _)
        · simp [hu,inv_mul_cancel₀ (sub_ne_zero.mpr hj)]
        · intro l hl
          rcases mem_insert.mp hl with rfl|hl
          · simp
          · simp [hz _ hl]
    obtain ⟨y,hy,h₁,h₀⟩ := gen (univ.erase a) (by simp)
    have he : Pi.single a (1:K) = y := by
      ext b
      by_cases hb : b = a
      · subst b; simp [h₁]
      · simp [hb,h₀ b (by simp [hb])]
    rwa [he]
  have hf : LinearMap.range F ≤ S.toSubmodule := by
    rintro _ ⟨y,rfl⟩
    have he : y = ∑ a, y a • Pi.single a (1:K) := by
      ext b
      simp [Finset.sum_apply,Pi.single_apply]
    rw [he,map_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact S.smul_mem (hdelta _) _
  change Module.finrank K S.toSubmodule = _
  rw [le_antisymm hu hf,LinearMap.finrank_range_of_inj hlin,Module.finrank_pi]

end XXZ.Step60.Direct

