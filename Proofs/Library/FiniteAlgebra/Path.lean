import XXZ.PhaseThreeBond

/-! Fixed angle §3, equation (5) in step61_fixed.md.  If each bond of the
open chain occurs at most once, a product contributing to the trace cannot
exchange unlike spins.  Across any cut only its own bond can change the
particle count on the left. -/

noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36 Step37
variable {n : ℕ}

theorem fo_flip_eq_self_iff (s : Word n) (j : Fin (2*n-1)) :
    fo_flip s j = s ↔ (left j ∈ s.val ↔ right j ∈ s.val) :=
  swap_word_eq_iff s (left j) (right j)

theorem mem_fo_flip (s : Word n) (j : Fin (2*n-1)) (i : Fin (2*n)) :
    i ∈ (fo_flip s j).val ↔ Equiv.swap (left j) (right j) i ∈ s.val := by
  change i ∈ s.val.map (Equiv.swap (left j) (right j)).toEmbedding ↔ _
  rw [Finset.mem_map_equiv, Equiv.symm_swap]

theorem fo_flip_twice (s : Word n) (j : Fin (2*n-1)) : fo_flip (fo_flip s j) j = s := by
  apply Subtype.ext
  ext i
  rw [mem_fo_flip, mem_fo_flip, Equiv.swap_apply_self]

theorem fo_flip_eq_iff (s t : Word n) (j : Fin (2*n-1)) :
    fo_flip s j = t ↔ fo_flip t j = s := by
  constructor <;> intro he <;> rw [← he, fo_flip_twice]

private def beforeCut (j : Fin (2*n-1)) (i : Fin (2*n)) : ℕ :=
  if i.val ≤ j.val then 1 else 0

private def particles (j : Fin (2*n-1)) (s : Word n) : ℕ :=
  ∑ i ∈ s.val, beforeCut j i

private theorem particles_other {j k : Fin (2*n-1)} (h : j ≠ k) (s : Word n) :
    particles j (fo_flip s k) = particles j s := by
  have he : beforeCut j (left k) = beforeCut j (right k) := by
    have hn : j.val ≠ k.val := fun e => h (Fin.ext e)
    simp only [beforeCut, left, right]
    by_cases hl : k.val ≤ j.val
    · simp [hl, show k.val+1 ≤ j.val by omega]
    · simp [hl, show ¬ k.val+1 ≤ j.val by omega]
  change (∑ i ∈ s.val.map (Equiv.swap (left k) (right k)).toEmbedding, beforeCut j i) =
    ∑ i ∈ s.val, beforeCut j i
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => Equiv.apply_swap_eq_self he i

private theorem fixed_of_particles (j : Fin (2*n-1)) (s : Word n)
    (he : particles j (fo_flip s j) = particles j s) : fo_flip s j = s := by
  apply (fo_flip_eq_self_iff s j).mpr
  change (∑ i ∈ s.val.map (Equiv.swap (left j) (right j)).toEmbedding, beforeCut j i) =
    ∑ i ∈ s.val, beforeCut j i at he
  have hl : beforeCut j (left j) = 1 := by simp [beforeCut, left]
  have hr : beforeCut j (right j) = 0 := by simp [beforeCut, right]
  constructor
  · intro ha
    by_contra hb
    rw [map_swap_eq_insert s.val ha hb, sum_insert (fun h => hb (mem_of_mem_erase h)),
      ← add_sum_erase s.val (beforeCut j) ha, hl, hr] at he
    omega
  · intro hb
    by_contra ha
    rw [Equiv.swap_comm, map_swap_eq_insert s.val hb ha,
      sum_insert (fun h => ha (mem_of_mem_erase h)),
      ← add_sum_erase s.val (beforeCut j) hb, hl, hr] at he
    omega

private theorem particles_product (P : Fin (2*n-1) → Mat n)
    (h : ∀ j s t, P j s t ≠ 0 → s = t ∨ fo_flip s j = t)
    (j : Fin (2*n-1)) (l : List (Fin (2*n-1))) (hj : j ∉ l)
    (s t : Word n) (hP : (l.map P).prod s t ≠ 0) : particles j s = particles j t := by
  induction l generalizing s with
  | nil =>
    by_cases he : s = t
    · rw [he]
    · simp [he] at hP
  | cons k l ih =>
    simp only [List.mem_cons, not_or] at hj
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply] at hP
    obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    have ht := ih hj.2 r (right_ne_zero_of_mul hr)
    rcases h k s r (left_ne_zero_of_mul hr) with he | he
    · exact he.symm ▸ ht
    · rwa [← he, particles_other hj.1] at ht

/-- Only the product of diagonal entries contributes to a diagonal entry
of this product, regardless of the order in which distinct bonds occur. -/
theorem no_exchange_product (P : Fin (2*n-1) → Mat n)
    (h : ∀ j s t, P j s t ≠ 0 → s = t ∨ fo_flip s j = t)
    (l : List (Fin (2*n-1))) (hl : l.Nodup) (s : Word n) :
    (l.map P).prod s s = (l.map fun j => P j s s).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Matrix.mul_apply,
      Finset.sum_eq_single_of_mem s (mem_univ _), ih ht]
    intro t _ hts
    by_contra hn
    have he := particles_product P h j l hj t s (right_ne_zero_of_mul hn)
    have hf := (h j s t (left_ne_zero_of_mul hn)).resolve_left (Ne.symm hts)
    rw [← hf] at he
    exact hts (hf.symm.trans (fixed_of_particles j s he))

theorem bondMat_symm (j : Fin (2*n-1)) (a b : ℝ) : (bondMat j a b).IsSymm := by
  apply Matrix.IsSymm.ext
  intro s t
  by_cases he : s = t
  · rw [he]
  by_cases hf : fo_flip s j = t
  · have hg := (fo_flip_eq_iff s t j).mp hf
    simp [bondMat, he, Ne.symm he, hf, hg]
  · have hg := mt (fo_flip_eq_iff s t j).mpr hf
    simp [bondMat, he, Ne.symm he, hf, hg]

theorem bondMat_mul (j : Fin (2*n-1)) (a b : ℝ) (M : Mat n) (s t : Word n) :
    (bondMat j a b * M) s t =
      if fo_flip s j = s then 0 else a * M s t + b * M (fo_flip s j) t := by
  by_cases he : fo_flip s j = s
  · simp [Matrix.mul_apply, bondMat, he]
  have ha (r : Word n) : bondMat j a b s r =
      (if s = r then a else 0) + (if fo_flip s j = r then b else 0) := by
    by_cases hr : s = r
    · subst r; simp [bondMat, he]
    · simp [bondMat, he, hr]
  simp [Matrix.mul_apply, ha, add_mul, Finset.sum_add_distrib, ite_mul, he]

theorem fo_flip_comm (s : Word n) (j k : Fin (2*n-1))
    (h : j.val + 1 < k.val ∨ k.val + 1 < j.val) :
    fo_flip (fo_flip s j) k = fo_flip (fo_flip s k) j := by
  let e := Equiv.swap (left j) (right j)
  have h₁ : e (left k) = left k := by
    apply Equiv.swap_apply_of_ne_of_ne <;> simp only [left, right, ne_eq, Fin.mk.injEq] <;> omega
  have h₂ : e (right k) = right k := by
    apply Equiv.swap_apply_of_ne_of_ne <;> simp only [left, right, ne_eq, Fin.mk.injEq] <;> omega
  apply Subtype.ext
  ext i
  have hs := Equiv.symm_trans_swap_trans (left k) (right k) e
  rw [h₁,h₂] at hs
  have hx := congrArg (fun p : Equiv.Perm (Fin (2*n)) => p (e i)) hs
  simp only [e, Equiv.trans_apply, Equiv.symm_swap, Equiv.swap_apply_self] at hx
  rw [mem_fo_flip, mem_fo_flip, mem_fo_flip, mem_fo_flip, hx]

theorem bondMat_commute (j k : Fin (2*n-1)) (a b c d : ℝ)
    (h : j.val + 1 < k.val ∨ k.val + 1 < j.val) :
    Commute (bondMat j a b) (bondMat k c d) := by
  have inj (j : Fin (2*n-1)) : Function.Injective (fun s : Word n => fo_flip s j) :=
    Function.Involutive.injective (fun s => fo_flip_twice s j)
  change bondMat j a b * bondMat k c d = bondMat k c d * bondMat j a b
  rw [← mul_one (bondMat j a b * bondMat k c d),
      ← mul_one (bondMat k c d * bondMat j a b), mul_assoc, mul_assoc]
  ext s t
  have h₁ : fo_flip (fo_flip s j) k = fo_flip s j ↔ fo_flip s k = s := by
    rw [fo_flip_comm s j k h]
    exact (inj j).eq_iff
  have h₂ : fo_flip (fo_flip s k) j = fo_flip s k ↔ fo_flip s j = s := by
    rw [← fo_flip_comm s j k h]
    exact (inj k).eq_iff
  simp only [bondMat_mul]
  simp only [h₁, h₂]
  rw [fo_flip_comm s j k h]
  split_ifs <;> ring

end XXZ.Step61.Fixed
