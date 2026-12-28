import Mathlib
import XXZ.Distribution

namespace XXZ

/-- The sign obtained by applying σᶻ on alternating sites. -/
def staggeredSign {L M : ℕ} (s : Sector L M) : ℂ :=
  ∏ i ∈ s.val, (-1 : ℂ) ^ i.val

private theorem sign_ne_zero {L M : ℕ} (s : Sector L M) : staggeredSign s ≠ 0 := by
  simp [staggeredSign, Finset.prod_ne_zero_iff]

private theorem sign_of_hop {L M : ℕ} (s t : Sector L M) (j : Fin (L-1))
    (h : hop s j = some t) : staggeredSign t = -staggeredSign s := by
  classical
  let a : Fin L := ⟨j.val,by have := j.isLt; omega⟩
  let b : Fin L := ⟨j.val+1,by have := j.isLt; omega⟩
  let σ := Equiv.swap a b
  have hab : a ≠ b := by intro he; have e := congrArg Fin.val he; dsimp [a,b] at e; omega
  let t' : Sector L M := ⟨s.val.map σ.toEmbedding,by simp [s.property]⟩
  change (if t' = s then none else some t') = some t at h
  split at h
  · contradiction
  rename_i hn
  have htt : t = t' := (Option.some.inj h).symm
  rw [htt]
  have hmix : ¬ (a ∈ s.val ↔ b ∈ s.val) := by
    intro he
    apply hn
    apply Subtype.ext
    ext x
    change x ∈ s.val.map σ.toEmbedding ↔ x ∈ s.val
    rw [Finset.mem_map_equiv]
    by_cases ha : x = a
    · simpa [σ,ha] using he.symm
    by_cases hb : x = b
    · simpa [σ,hb] using he
    simp [σ,Equiv.swap_apply_of_ne_of_ne ha hb]
  let sign : Fin L → ℂ := fun i => (-1 : ℂ)^i.val
  have hstep : sign b = -sign a := by simp [sign,a,b,pow_succ]
  have hlocal (i : Fin L) : sign (σ i) =
      sign i * ((if i = a then (-1:ℂ) else 1) * (if i = b then (-1:ℂ) else 1)) := by
    by_cases ha : i = a
    · subst i; simp [σ,hab,hstep]
    by_cases hb : i = b
    · subst i; simp [σ,hab.symm,hstep]
    simp [σ,Equiv.swap_apply_of_ne_of_ne ha hb,ha,hb]
  change (∏ i ∈ s.val.map σ.toEmbedding, sign i) = -(∏ i ∈ s.val, sign i)
  simp only [Finset.prod_map,Equiv.coe_toEmbedding,Function.comp_apply,hlocal,
    Finset.prod_mul_distrib,Finset.prod_ite_eq']
  by_cases ha : a ∈ s.val <;> by_cases hb : b ∈ s.val <;> simp_all

theorem openXXZ_staggered {L M : ℕ} (d : ℂ) (v : Sector L M → ℂ) (s : Sector L M) :
    openXXZ (-d) (fun t => staggeredSign t * v t) s = -staggeredSign s * openXXZ d v s := by
  classical
  unfold openXXZ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases h : hop s j with
  | none => simp [bondContribution]; ring
  | some t => simp [bondContribution,sign_of_hop s t j h]; ring

theorem isPhysicalEP_neg_iff (L M : ℕ) (d : ℂ) :
    IsPhysicalEP L M (-d) ↔ IsPhysicalEP L M d := by
  have dir (a : ℂ) : IsPhysicalEP L M a → IsPhysicalEP L M (-a) := by
    rintro ⟨e,v,w,hv,he,hw⟩
    refine ⟨-e,(fun s => -(staggeredSign s * v s)), (fun s => staggeredSign s * w s),?_,?_,?_⟩
    · intro h; apply hv; funext s
      have h' := congrFun h s
      simpa [(sign_ne_zero s)] using h'
    · funext s
      have h := openXXZ_staggered a (fun t => -(v t)) s
      have he' : openXXZ a (fun t => -(v t)) s = -(openXXZ a v s) := by
        unfold openXXZ
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        cases hop s j <;> simp [bondContribution]
        ring
      rw [he',he] at h
      simpa [Pi.smul_apply, mul_comm, mul_left_comm, mul_assoc] using h
    · funext s
      rw [openXXZ_staggered,hw]
      simp [Pi.smul_apply]
      ring
  exact ⟨fun h => by simpa using dir (-d) h,dir d⟩

end XXZ
