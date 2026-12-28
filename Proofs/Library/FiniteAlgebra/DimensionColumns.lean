import XXZ.PhaseThreeDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A rank estimate for a family of simultaneous linear tests over a
field of algebraic elements. Project the coefficient vector onto the field
rather than selecting a nonsingular minor of the evaluation matrix. -/
noncomputable section
open Set Module
namespace XXZ.Step61.Dimension

variable {ι J γ : Type} [Fintype ι] [Fintype J] {K : Subfield ℂ}

theorem projection (K : Subfield ℂ) :
    ∃ p : ℂ →ₗ[K] K, ∀ z : ℂ, z ∈ K → (p z : ℂ) = z := by
  let f := Algebra.linearMap K ℂ
  have hf : Function.Injective f := fun _ _ h => Subtype.ext h
  obtain ⟨p,hp⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨p,fun z hz => ?_⟩
  have he := LinearMap.congr_fun hp (⟨z,hz⟩ : K)
  exact congrArg (fun x : K => (x : ℂ)) he

theorem recover {κ : Type} [Fintype κ] {a : κ → ι} (ha : Function.Injective a)
    {w : ι → γ → ℂ} (hi : LinearIndependent ℂ (w ∘ a))
    (hw : ∀ i t, w i t ∈ K) {y : ι → ℂ}
    (hy : ∀ i, i ∉ range a → y i ∈ K)
    (hs : ∀ t, ∑ i, y i * w i t ∈ K) : ∀ i, y i ∈ K := by
  classical
  obtain ⟨p,hp⟩ := projection K
  let z (i : ι) : ℂ := y i - p (y i)
  have hz (i) (h : i ∉ range a) : z i = 0 := sub_eq_zero.mpr (hp _ (hy _ h)).symm
  have hm (i : ι) (t : γ) : (p (y i*w i t) : ℂ) = (p (y i) : ℂ) * w i t := by
    have he := map_smul p (⟨w i t,hw i t⟩ : K) (y i)
    rw [mul_comm,mul_comm (p (y i) : ℂ)]
    exact congrArg (fun x : K => (x:ℂ)) he
  have he : ∑ i, z i • w i = 0 := by
    funext t
    have ht := hp _ (hs t)
    change K.subtype (p (∑ i, y i * w i t)) = _ at ht
    rw [map_sum,map_sum] at ht
    change (∑ i, (p (y i*w i t):ℂ)) = _ at ht
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,z,
      sub_mul,Finset.sum_sub_distrib,←hm,ht,sub_self]
  have hv : ∑ k, z (a k) • (w ∘ a) k = 0 := by
    have h' : ∑ i ∈ Finset.univ.image a, z i • w i = ∑ i, z i • w i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ h
      rw [hz i (by simpa using h),zero_smul]
    rw [Finset.sum_image ha.injOn,he] at h'
    exact h'
  have hh := Fintype.linearIndependent_iff.mp hi _ hv
  intro i
  by_cases h : i ∈ range a
  · obtain ⟨k,rfl⟩ := h
    exact (sub_eq_zero.mp (hh k)).symm ▸ (p (y (a k))).property
  exact hy i h

theorem independent_of_tests (K : Subfield ℂ) (U : Set ℂ) (hu : U.Finite)
    (w : ι → γ → ℂ) (hw : ∀ i t, w i t ∈ hull K U)
    (hr : U.ncard + Fintype.card J ≤ finrank ℂ (Submodule.span ℂ (range w)))
    (y : ι → ℂ) (hy : AlgebraicIndependent K y)
    (f : J → ℂ) (hs : ∀ t, ∑ i, y i * w i t ∈ hull K (U ∪ range f)) :
    AlgebraicIndependent K f := by
  classical
  obtain ⟨κ,a,ha,hspan,hi⟩ := exists_linearIndependent' ℂ w
  let _ := Finite.of_injective a ha
  let _ := Fintype.ofFinite κ
  rw [←hspan,finrank_span_eq_card hi] at hr
  let E := (range a)ᶜ
  have he : E.ncard + Fintype.card κ = Fintype.card ι := by
    have h := Set.ncard_add_ncard_compl (range a)
    rw [Set.ncard_range_of_injective ha,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
    exact (add_comm _ _).trans h
  let S := U ∪ y '' E
  have hu' : U ⊆ S := subset_union_left
  refine independent hy f (S := S) (hu.union ((Set.toFinite E).image y)) ?_ ?_
  · have h := Set.ncard_union_le U (y '' E)
    have h' : (y '' E).ncard ≤ E.ncard := Set.ncard_image_le
    unfold S;omega
  have hku : hull K U ≤ hull K (S ∪ range f) :=
    hull_mono (hu'.trans subset_union_left)
  have hks : hull K (U ∪ range f) ≤ hull K (S ∪ range f) :=
    hull_mono (union_subset_union_left _ hu')
  have h0 (i : ι) (h : i ∉ range a) : y i ∈ hull K (S ∪ range f) :=
    subset_hull _ _ (Or.inl (Or.inr (mem_image_of_mem _ h)))
  rintro _ ⟨i,rfl⟩
  exact recover ha hi (fun j t => hku (hw j t)) h0 (fun t => hks (hs t)) i

end XXZ.Step61.Dimension

