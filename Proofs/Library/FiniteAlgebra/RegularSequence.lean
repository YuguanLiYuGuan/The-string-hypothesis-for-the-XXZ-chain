import XXZ.PhaseThreeGlobalFree
import Mathlib.RingTheory.Regular.RegularSequence

/-! Regularity of the coordinates, in any order without repetition. -/
noncomputable section
open MvPolynomial RingTheory.Sequence
namespace XXZ.Step37.WeightedMap
variable {σ : Type}
local notation "A" => MvPolynomial σ ℂ

theorem variable_regular [Fintype σ] (l : List σ) (hl : l.Nodup) :
    IsWeaklyRegular (A) (l.map (X (R := ℂ))) := by
  classical
  rw [isWeaklyRegular_iff]
  intro i hi
  simp only [List.length_map] at hi
  rw [← List.map_take,List.getElem_map]
  let s := (l.take i).toFinset
  have hi' : l[i] ∉ s := by
    intro hm
    obtain ⟨j,hj,hj'⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
    rw [List.getElem_take] at hj'
    have := hl.getElem_inj_iff.mp hj'
    rw [List.length_take] at hj
    omega
  have he : (Ideal.ofList ((l.take i).map (X (R := ℂ))) • (⊤ : Submodule (A) (A))) =
      Koszul.powerIdeal (fun _ => 1) s := by
    rw [show ∀ I : Ideal (A), I • (⊤ : Submodule (A) (A)) = I from
      fun I => Ideal.mul_top I]
    unfold Koszul.powerIdeal Ideal.ofList
    congr 1
    ext
    simp only [List.mem_map,Set.mem_setOf_eq,Set.mem_image,s,List.mem_toFinset,Finset.mem_coe,pow_one]
  rw [he]
  refine IsSMulRegular.of_right_eq_zero_of_smul ?_
  intro y hy
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (Koszul.powerIdeal (fun _ => 1) s) y
  rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hy
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Koszul.power_regular hi' x (by simpa using hy)

variable [Fintype σ]
theorem regular_coordinates (f : σ → A) [Module.Finite (ring f) (A)]
    [Module.Free (ring f) (A)] (l : List σ) (hl : l.Nodup) :
    RingTheory.Sequence.IsRegular (A) (l.map f) := by
  have hi := independent f
  let g : σ → ring f := fun j => hi.aevalEquiv (X j)
  have he (j : σ) : algebraMap (ring f) (A) (g j) = f j :=
    (hi.algebraMap_aevalEquiv _).trans (aeval_X _ _)
  have h : IsWeaklyRegular (ring f) (l.map g) :=
    (AddEquiv.isWeaklyRegular_congr (e := hi.aevalEquiv.toRingEquiv.toAddEquiv)
      (as := l.map (X (R := ℂ))) (bs := l.map g) (by
        rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr (fun j _ a => map_mul hi.aevalEquiv _ a))).mp
          (variable_regular l hl)
  have hw : IsWeaklyRegular (A) (l.map g) := by
    have h' := h.isWeaklyRegular_rTensor (M₂ := A)
    exact (AddEquiv.isWeaklyRegular_congr
      (e := (TensorProduct.lid (ring f) (A)).toAddEquiv)
      (as := l.map g) (bs := l.map g) (List.forall₂_same.mpr
        (fun r _ x => (TensorProduct.lid (ring f) (A)).map_smul r x))).mp h'
  have hf := (isWeaklyRegular_map_algebraMap_iff (A) (A) (l.map g)).mpr hw
  rw [List.map_map,show algebraMap (ring f) (A) ∘ g = f from funext he] at hf
  refine ⟨hf,fun ht => ?_⟩
  rw [show ∀ I : Ideal (A), I • (⊤ : Submodule (A) (A)) = I from
    fun I => Ideal.mul_top I] at ht
  obtain ⟨a,ha⟩ := surjective f 0
  have hm : Ideal.ofList (l.map f) ≤ RingHom.ker (eval a) := by
    refine Ideal.span_le.mpr ?_
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact RingHom.mem_ker.mpr (ha j)
  have h1 := hm (show (1 : A) ∈ Ideal.ofList (l.map f) by rw [← ht];trivial)
  simpa using h1

end XXZ.Step37.WeightedMap

namespace XXZ.Step37.FcWronskian
theorem wronskian_regular (n : ℕ) {η : ℝ} (hη : 0 < η) (l : List (Index n)) (hl : l.Nodup) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Index n) ℂ) (l.map (coordinate (n := n) (Complex.cosh η))) := by
  have := finite_coordinate_ring n hη
  have := free_coordinate_ring n hη
  exact WeightedMap.regular_coordinates _ _ hl

end XXZ.Step37.FcWronskian
