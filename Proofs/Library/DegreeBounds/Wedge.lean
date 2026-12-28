import Mathlib
import XXZ.Step37Defs

/-! Step 37. The gates act on exterior products as exterior powers.

When `c * c - b * b = 1`, the gate with weights `(1, b, c)` on the bond `(j, j+1)` maps the
exterior product of the columns of `Ξ` to the exterior product of the columns of `C1 b c j * Ξ`
(`gate_mulVec_wedge`). The same holds for the row, its transpose and the double row, with the
one-particle matrices `G1`, `G1ᵀ` and `V1`.

At a configuration `S` the gate sees `S` and `bondFlip j S` only (`wdg_gate_mulVec`). The minor
of `C1 b c j * Ξ` on the rows of `S` is computed in three cases: no site of the bond is in `S`
(`wdg_det_none`), one site (`wdg_det_one`; the increasing enumeration of `bondFlip j S` is the
enumeration of `S` followed by the exchange of the two sites, `wdg_orderEmb_bondFlip`), both
sites (`wdg_det_two`, the only place where `c * c - b * b = 1` is used). -/
noncomputable section
open Finset
namespace XXZ.Step37

variable {R : Type*} [CommRing R] {L m : ℕ}

/-! ### The bond flip -/

lemma wdg_castSucc_ne_succ (j : Fin L) : j.castSucc ≠ j.succ := by
  intro h
  have := congrArg Fin.val h
  simp at this

lemma wdg_mem_bondFlip (j : Fin L) (S : Conf L) (r : Fin (L+1)) :
    r ∈ bondFlip j S ↔ Equiv.swap j.castSucc j.succ r ∈ S := by
  unfold bondFlip
  rw [Finset.mem_map_equiv, Equiv.symm_swap]

lemma wdg_bondFlip_bondFlip (j : Fin L) (S : Conf L) : bondFlip j (bondFlip j S) = S := by
  ext r
  rw [wdg_mem_bondFlip, wdg_mem_bondFlip, Equiv.swap_apply_self]

lemma wdg_bondFlip_eq_self_iff (j : Fin L) (S : Conf L) :
    bondFlip j S = S ↔ (j.castSucc ∈ S ↔ j.succ ∈ S) := by
  constructor
  · intro e
    have he : j.castSucc ∈ bondFlip j S ↔ j.castSucc ∈ S := by rw [e]
    rw [wdg_mem_bondFlip, Equiv.swap_apply_left] at he
    exact he.symm
  · intro h
    ext r
    rw [wdg_mem_bondFlip]
    by_cases h1 : r = j.castSucc
    · subst h1
      rw [Equiv.swap_apply_left]
      exact h.symm
    by_cases h2 : r = j.succ
    · subst h2
      rw [Equiv.swap_apply_right]
      exact h
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma wdg_card_bondFlip (j : Fin L) (S : Conf L) : (bondFlip j S).card = S.card := by
  unfold bondFlip
  exact Finset.card_map _

/-! ### The gate at one configuration -/

/-- The gate sees the configuration and its flip only. -/
lemma wdg_gate_mulVec (a b c : R) (j : Fin L) (v : Conf L → R) (S' : Conf L) :
    (gate a b c j).mulVec v S' =
      if (j.castSucc ∈ S' ↔ j.succ ∈ S') then a * v S'
      else c * v S' + b * v (bondFlip j S') := by
  have hsum : (gate a b c j).mulVec v S' = ∑ S : Conf L, gate a b c j S' S * v S := rfl
  have hentry : ∀ S : Conf L, gate a b c j S' S =
      if S' = S then (if (j.castSucc ∈ S ↔ j.succ ∈ S) then a else c)
      else if S' = bondFlip j S then b else 0 := fun S => rfl
  rw [hsum]
  by_cases h : (j.castSucc ∈ S' ↔ j.succ ∈ S')
  · rw [ite_eq_left h, Finset.sum_eq_single S']
    · rw [hentry, ite_eq_left rfl, ite_eq_left h]
    · intro S _ hS
      have h1 : S' ≠ S := fun e => hS e.symm
      have h2 : S' ≠ bondFlip j S := by
        intro e
        apply hS
        have e' := congrArg (bondFlip j) e
        rw [wdg_bondFlip_bondFlip, (wdg_bondFlip_eq_self_iff j S').mpr h] at e'
        exact e'.symm
      rw [hentry, ite_eq_right h1, ite_eq_right h2, zero_mul]
    · intro hmem
      exact absurd (mem_univ _) hmem
  · rw [ite_eq_right h]
    have hne : S' ≠ bondFlip j S' := fun e => h ((wdg_bondFlip_eq_self_iff j S').mp e.symm)
    rw [Finset.sum_eq_add S' (bondFlip j S') hne]
    · rw [hentry, ite_eq_left rfl, ite_eq_right h, hentry, ite_eq_right hne,
        wdg_bondFlip_bondFlip, ite_eq_left rfl]
    · rintro S - ⟨hS1, hS2⟩
      have h1 : S' ≠ S := fun e => hS1 e.symm
      have h2 : S' ≠ bondFlip j S := by
        intro e
        apply hS2
        have e' := congrArg (bondFlip j) e
        rw [wdg_bondFlip_bondFlip] at e'
        exact e'.symm
      rw [hentry, ite_eq_right h1, ite_eq_right h2, zero_mul]
    · intro hmem
      exact absurd (mem_univ _) hmem
    · intro hmem
      exact absurd (mem_univ _) hmem

/-! ### The rows of `C1 * Ξ` -/

lemma wdg_C1_mul_apply (b c : R) (j : Fin L) (Ξ : Matrix (Fin (L+1)) (Fin m) R)
    (r : Fin (L+1)) :
    (C1 b c j * Ξ) r =
      if r = j.castSucc ∨ r = j.succ then
        c • Ξ r + b • Ξ (Equiv.swap j.castSucc j.succ r)
      else Ξ r := by
  funext k
  have hsum : (C1 b c j * Ξ) r k = ∑ r' : Fin (L+1), C1 b c j r r' * Ξ r' k := rfl
  have hentry : ∀ r' : Fin (L+1), C1 b c j r r' =
      if r = r' then (if r = j.castSucc ∨ r = j.succ then c else 1)
      else if (r = j.castSucc ∧ r' = j.succ) ∨ (r = j.succ ∧ r' = j.castSucc) then b
      else 0 := fun r' => rfl
  have hxy := wdg_castSucc_ne_succ j
  rw [hsum]
  by_cases hr : r = j.castSucc ∨ r = j.succ
  · rw [ite_eq_left hr]
    have hne : r ≠ Equiv.swap j.castSucc j.succ r := by
      rcases hr with rfl | rfl
      · rw [Equiv.swap_apply_left]
        exact hxy
      · rw [Equiv.swap_apply_right]
        exact hxy.symm
    have hb : (r = j.castSucc ∧ Equiv.swap j.castSucc j.succ r = j.succ) ∨
        (r = j.succ ∧ Equiv.swap j.castSucc j.succ r = j.castSucc) := by
      rcases hr with rfl | rfl
      · exact Or.inl ⟨rfl, Equiv.swap_apply_left _ _⟩
      · exact Or.inr ⟨rfl, Equiv.swap_apply_right _ _⟩
    rw [Finset.sum_eq_add r (Equiv.swap j.castSucc j.succ r) hne]
    · rw [hentry, ite_eq_left rfl, ite_eq_left hr, hentry, ite_eq_right hne, ite_eq_left hb]
      rfl
    · rintro r' - ⟨h1, h2⟩
      have h1' : r ≠ r' := fun e => h1 e.symm
      have h3 : ¬((r = j.castSucc ∧ r' = j.succ) ∨ (r = j.succ ∧ r' = j.castSucc)) := by
        rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
        · apply h2
          rw [e1, e2, Equiv.swap_apply_left]
        · apply h2
          rw [e1, e2, Equiv.swap_apply_right]
      rw [hentry, ite_eq_right h1', ite_eq_right h3, zero_mul]
    · intro hmem
      exact absurd (mem_univ _) hmem
    · intro hmem
      exact absurd (mem_univ _) hmem
  · rw [ite_eq_right hr, Finset.sum_eq_single r]
    · rw [hentry, ite_eq_left rfl, ite_eq_right hr, one_mul]
    · intro r' _ h1
      have h1' : r ≠ r' := fun e => h1 e.symm
      have h3 : ¬((r = j.castSucc ∧ r' = j.succ) ∨ (r = j.succ ∧ r' = j.castSucc)) := by
        rintro (⟨e1, -⟩ | ⟨e1, -⟩)
        · exact hr (Or.inl e1)
        · exact hr (Or.inr e1)
      rw [hentry, ite_eq_right h1', ite_eq_right h3, zero_mul]
    · intro hmem
      exact absurd (mem_univ _) hmem

/-! ### The minors of `C1 * Ξ` -/

/-- No row of the bond: the minor does not change. -/
lemma wdg_det_none (b c : R) (j : Fin L) (Ξ : Matrix (Fin (L+1)) (Fin m) R)
    (f : Fin m → Fin (L+1)) (hf : ∀ i, f i ≠ j.castSucc ∧ f i ≠ j.succ) :
    ((C1 b c j * Ξ).submatrix f id).det = (Ξ.submatrix f id).det := by
  have e : (C1 b c j * Ξ).submatrix f id = Ξ.submatrix f id := by
    ext i k
    have hi : ¬(f i = j.castSucc ∨ f i = j.succ) := by
      rintro (h | h)
      · exact (hf i).1 h
      · exact (hf i).2 h
    change (C1 b c j * Ξ) (f i) k = Ξ (f i) k
    rw [wdg_C1_mul_apply, ite_eq_right hi]
  rw [e]

/-- One row of the bond: the minor is `c` times the minor of `Ξ` plus `b` times the minor
with the row moved to the other site of the bond. -/
lemma wdg_det_one (b c : R) (j : Fin L) (Ξ : Matrix (Fin (L+1)) (Fin m) R)
    (f : Fin m → Fin (L+1)) (p : Fin m) (hp : f p = j.castSucc ∨ f p = j.succ)
    (hf : ∀ i, i ≠ p → f i ≠ j.castSucc ∧ f i ≠ j.succ) :
    ((C1 b c j * Ξ).submatrix f id).det =
      c * (Ξ.submatrix f id).det
        + b * (Ξ.submatrix (fun i => Equiv.swap j.castSucc j.succ (f i)) id).det := by
  have e1 : (C1 b c j * Ξ).submatrix f id =
      (Ξ.submatrix f id).updateRow p
        (c • Ξ (f p) + b • Ξ (Equiv.swap j.castSucc j.succ (f p))) := by
    ext i k
    rw [Matrix.updateRow_apply]
    change (C1 b c j * Ξ) (f i) k = _
    by_cases hi : i = p
    · subst hi
      rw [ite_eq_left rfl, wdg_C1_mul_apply, ite_eq_left hp]
    · have hi' : ¬(f i = j.castSucc ∨ f i = j.succ) := by
        rintro (h | h)
        · exact (hf i hi).1 h
        · exact (hf i hi).2 h
      rw [ite_eq_right hi, wdg_C1_mul_apply, ite_eq_right hi']
      rfl
  have e2 : (Ξ.submatrix f id).updateRow p (Ξ (f p)) = Ξ.submatrix f id := by
    ext i k
    rw [Matrix.updateRow_apply]
    by_cases hi : i = p
    · subst hi
      rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right hi]
  have e3 : (Ξ.submatrix f id).updateRow p (Ξ (Equiv.swap j.castSucc j.succ (f p))) =
      Ξ.submatrix (fun i => Equiv.swap j.castSucc j.succ (f i)) id := by
    ext i k
    rw [Matrix.updateRow_apply]
    by_cases hi : i = p
    · subst hi
      rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right hi]
      change Ξ (f i) k = Ξ (Equiv.swap j.castSucc j.succ (f i)) k
      rw [Equiv.swap_apply_of_ne_of_ne (hf i hi).1 (hf i hi).2]
  rw [e1, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul, e2, e3]

/-- Two rows are replaced by `c u + b v` and `c v + b u`: the determinant is multiplied by
`c * c - b * b`. -/
lemma wdg_det_updateRow_pair {ι : Type*} [DecidableEq ι] [Fintype ι] (A : Matrix ι ι R)
    (p q : ι) (hpq : p ≠ q) (b c : R) :
    ((A.updateRow p (c • A p + b • A q)).updateRow q (c • A q + b • A p)).det =
      (c * c - b * b) * A.det := by
  have d1 : ((A.updateRow q (A q)).updateRow p (A p)).det = A.det := by
    rw [Matrix.updateRow_eq_self, Matrix.updateRow_eq_self]
  have d2 : ((A.updateRow q (A q)).updateRow p (A q)).det = 0 := by
    rw [Matrix.updateRow_eq_self]
    apply Matrix.det_zero_of_row_eq hpq
    rw [Matrix.updateRow_self, Matrix.updateRow_ne hpq.symm]
  have d3 : ((A.updateRow q (A p)).updateRow p (A p)).det = 0 := by
    apply Matrix.det_zero_of_row_eq hpq
    rw [Matrix.updateRow_self, Matrix.updateRow_ne hpq.symm, Matrix.updateRow_self]
  have d4 : ((A.updateRow q (A p)).updateRow p (A q)).det = -A.det := by
    have e : (A.updateRow q (A p)).updateRow p (A q) = A.submatrix (Equiv.swap p q) id := by
      ext i k
      rw [Matrix.updateRow_apply, Matrix.updateRow_apply]
      change _ = A (Equiv.swap p q i) k
      by_cases hip : i = p
      · subst hip
        rw [ite_eq_left rfl, Equiv.swap_apply_left]
      · rw [ite_eq_right hip]
        by_cases hiq : i = q
        · subst hiq
          rw [ite_eq_left rfl, Equiv.swap_apply_right]
        · rw [ite_eq_right hiq, Equiv.swap_apply_of_ne_of_ne hip hiq]
    rw [e, Matrix.det_permute, Equiv.Perm.sign_swap hpq]
    simp
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    Matrix.updateRow_comm A hpq, Matrix.updateRow_comm A hpq,
    Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    d1, d2, d3, d4]
  ring

/-- Both rows of the bond: the minor is multiplied by `c * c - b * b`. -/
lemma wdg_det_two (b c : R) (j : Fin L) (Ξ : Matrix (Fin (L+1)) (Fin m) R)
    (f : Fin m → Fin (L+1)) (p q : Fin m) (hp : f p = j.castSucc) (hq : f q = j.succ)
    (hf : ∀ i, i ≠ p → i ≠ q → f i ≠ j.castSucc ∧ f i ≠ j.succ) :
    ((C1 b c j * Ξ).submatrix f id).det = (c * c - b * b) * (Ξ.submatrix f id).det := by
  have hpq : p ≠ q := by
    rintro rfl
    exact wdg_castSucc_ne_succ j (hp.symm.trans hq)
  have e1 : (C1 b c j * Ξ).submatrix f id =
      ((Ξ.submatrix f id).updateRow p
          (c • (Ξ.submatrix f id) p + b • (Ξ.submatrix f id) q)).updateRow q
        (c • (Ξ.submatrix f id) q + b • (Ξ.submatrix f id) p) := by
    ext i k
    rw [Matrix.updateRow_apply]
    change (C1 b c j * Ξ) (f i) k = _
    by_cases hiq : i = q
    · subst hiq
      rw [ite_eq_left rfl, wdg_C1_mul_apply, ite_eq_left (Or.inr hq)]
      have e : Equiv.swap j.castSucc j.succ (f i) = f p := by
        rw [hq, hp, Equiv.swap_apply_right]
      rw [e]
      rfl
    · rw [ite_eq_right hiq, Matrix.updateRow_apply]
      by_cases hip : i = p
      · subst hip
        rw [ite_eq_left rfl, wdg_C1_mul_apply, ite_eq_left (Or.inl hp)]
        have e : Equiv.swap j.castSucc j.succ (f i) = f q := by
          rw [hp, hq, Equiv.swap_apply_left]
        rw [e]
        rfl
      · have hi' : ¬(f i = j.castSucc ∨ f i = j.succ) := by
          rintro (h | h)
          · exact (hf i hip hiq).1 h
          · exact (hf i hip hiq).2 h
        rw [ite_eq_right hip, wdg_C1_mul_apply, ite_eq_right hi']
        rfl
  rw [e1, wdg_det_updateRow_pair _ p q hpq]

/-! ### The increasing enumeration of the flipped configuration -/

lemma wdg_swap_val (j : Fin L) (w : Fin (L+1)) :
    (Equiv.swap j.castSucc j.succ w).val =
      if w.val = j.val then j.val + 1 else if w.val = j.val + 1 then j.val else w.val := by
  by_cases h1 : w = j.castSucc
  · subst h1
    rw [Equiv.swap_apply_left]
    simp
  · by_cases h2 : w = j.succ
    · subst h2
      rw [Equiv.swap_apply_right]
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have h1' : w.val ≠ j.val := fun e => h1 (Fin.ext (by simpa using e))
      have h2' : w.val ≠ j.val + 1 := fun e => h2 (Fin.ext (by simpa using e))
      rw [ite_eq_right h1', ite_eq_right h2']

/-- The exchange of two neighbouring sites keeps the order of every pair of sites except the
pair itself. -/
lemma wdg_swap_lt (j : Fin L) (u v : Fin (L+1)) (huv : u < v)
    (h : ¬(u = j.castSucc ∧ v = j.succ)) :
    Equiv.swap j.castSucc j.succ u < Equiv.swap j.castSucc j.succ v := by
  rw [Fin.lt_def] at huv ⊢
  rw [wdg_swap_val, wdg_swap_val]
  have h' : ¬(u.val = j.val ∧ v.val = j.val + 1) := fun ⟨e1, e2⟩ =>
    h ⟨Fin.ext (by simpa using e1), Fin.ext (by simpa using e2)⟩
  split_ifs <;> omega

/-- If exactly one site of the bond is occupied, the increasing enumeration of the flipped
configuration is the enumeration of the configuration followed by the exchange. -/
lemma wdg_orderEmb_bondFlip (j : Fin L) (S : Conf L) (hS : S.card = m)
    (hS' : (bondFlip j S).card = m) (hne : ¬(j.castSucc ∈ S ↔ j.succ ∈ S)) :
    (⇑((bondFlip j S).orderEmbOfFin hS') : Fin m → Fin (L+1)) =
      fun i => Equiv.swap j.castSucc j.succ (S.orderEmbOfFin hS i) := by
  symm
  apply Finset.orderEmbOfFin_unique hS'
  · intro i
    rw [wdg_mem_bondFlip, Equiv.swap_apply_self]
    exact Finset.orderEmbOfFin_mem S hS i
  · intro i i' hii'
    apply wdg_swap_lt j _ _ ((S.orderEmbOfFin hS).strictMono hii')
    rintro ⟨h1, h2⟩
    apply hne
    have hx : j.castSucc ∈ S := h1 ▸ Finset.orderEmbOfFin_mem S hS i
    have hy : j.succ ∈ S := h2 ▸ Finset.orderEmbOfFin_mem S hS i'
    exact iff_of_true hx hy

lemma wdg_exists_index (S : Conf L) (hS : S.card = m) {r : Fin (L+1)} (hr : r ∈ S) :
    ∃ p : Fin m, S.orderEmbOfFin hS p = r := by
  have h : r ∈ Set.range (S.orderEmbOfFin hS) := by
    rw [Finset.range_orderEmbOfFin]
    exact hr
  exact h

/-! ### Wedges -/

lemma wdg_wedge_of_card (Ξ : Matrix (Fin (L+1)) (Fin m) R) (S : Conf L) (hS : S.card = m) :
    wedge Ξ S = (Ξ.submatrix (S.orderEmbOfFin hS) id).det := dite_eq_left hS

lemma wdg_wedge_of_card_ne (Ξ : Matrix (Fin (L+1)) (Fin m) R) (S : Conf L) (hS : S.card ≠ m) :
    wedge Ξ S = 0 := dite_eq_right hS

/-- The gate with weights `1, b, c`, `c² - b² = 1`, acts on exterior products as the exterior
power of the one-particle matrix `C1 b c j`. -/
theorem gate_mulVec_wedge (b c : R) (h : c * c - b * b = 1) (j : Fin L)
    (Ξ : Matrix (Fin (L+1)) (Fin m) R) :
    (gate 1 b c j).mulVec (wedge Ξ) = wedge (C1 b c j * Ξ) := by
  funext S
  rw [wdg_gate_mulVec]
  by_cases hS : S.card = m
  · have hS' : (bondFlip j S).card = m := (wdg_card_bondFlip j S).trans hS
    have hmem : ∀ i, S.orderEmbOfFin hS i ∈ S := Finset.orderEmbOfFin_mem S hS
    have hinj : Function.Injective (S.orderEmbOfFin hS) := (S.orderEmbOfFin hS).injective
    rw [wdg_wedge_of_card Ξ S hS, wdg_wedge_of_card (C1 b c j * Ξ) S hS]
    by_cases hx : j.castSucc ∈ S
    · obtain ⟨p, hp⟩ := wdg_exists_index S hS hx
      by_cases hy : j.succ ∈ S
      · obtain ⟨q, hq⟩ := wdg_exists_index S hS hy
        rw [ite_eq_left (iff_of_true hx hy), one_mul,
          wdg_det_two b c j Ξ _ p q hp hq, h, one_mul]
        intro i hip hiq
        exact ⟨fun e => hip (hinj (e.trans hp.symm)), fun e => hiq (hinj (e.trans hq.symm))⟩
      · have hne : ¬(j.castSucc ∈ S ↔ j.succ ∈ S) := fun e => hy (e.mp hx)
        rw [ite_eq_right hne, wdg_wedge_of_card Ξ _ hS', wdg_orderEmb_bondFlip j S hS hS' hne,
          wdg_det_one b c j Ξ _ p (Or.inl hp)]
        intro i hip
        exact ⟨fun e => hip (hinj (e.trans hp.symm)), fun e => hy (e ▸ hmem i)⟩
    · by_cases hy : j.succ ∈ S
      · obtain ⟨q, hq⟩ := wdg_exists_index S hS hy
        have hne : ¬(j.castSucc ∈ S ↔ j.succ ∈ S) := fun e => hx (e.mpr hy)
        rw [ite_eq_right hne, wdg_wedge_of_card Ξ _ hS', wdg_orderEmb_bondFlip j S hS hS' hne,
          wdg_det_one b c j Ξ _ q (Or.inr hq)]
        intro i hiq
        exact ⟨fun e => hx (e ▸ hmem i), fun e => hiq (hinj (e.trans hq.symm))⟩
      · rw [ite_eq_left (iff_of_false hx hy), one_mul, wdg_det_none b c j Ξ]
        intro i
        exact ⟨fun e => hx (e ▸ hmem i), fun e => hy (e ▸ hmem i)⟩
  · have hS' : (bondFlip j S).card ≠ m := fun e => hS ((wdg_card_bondFlip j S).symm.trans e)
    rw [wdg_wedge_of_card_ne Ξ S hS, wdg_wedge_of_card_ne Ξ _ hS',
      wdg_wedge_of_card_ne (C1 b c j * Ξ) S hS]
    split_ifs <;> simp

/-! ### Products of gates -/

/-- A product of gates acts as the exterior power of the product of the one-particle
matrices. -/
lemma wdg_list_mulVec_wedge (b c : R) (h : c * c - b * b = 1) (l : List (Fin L))
    (Ξ : Matrix (Fin (L+1)) (Fin m) R) :
    ((l.map fun j => gate 1 b c j).prod).mulVec (wedge Ξ) =
      wedge ((l.map fun j => C1 b c j).prod * Ξ) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, Matrix.one_mulVec,
      Matrix.one_mul]
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
      ih, gate_mulVec_wedge b c h, Matrix.mul_assoc]

lemma wdg_gate_transpose (a b c : R) (j : Fin L) : (gate a b c j).transpose = gate a b c j := by
  ext S' S
  change gate a b c j S S' = gate a b c j S' S
  change (if S = S' then (if (j.castSucc ∈ S' ↔ j.succ ∈ S') then a else c)
      else if S = bondFlip j S' then b else 0) =
    (if S' = S then (if (j.castSucc ∈ S ↔ j.succ ∈ S) then a else c)
      else if S' = bondFlip j S then b else 0)
  by_cases h : S = S'
  · subst h
    rfl
  · have h' : ¬ S' = S := fun e => h e.symm
    rw [ite_eq_right h, ite_eq_right h']
    by_cases h2 : S = bondFlip j S'
    · have h2' : S' = bondFlip j S := by rw [h2, wdg_bondFlip_bondFlip]
      rw [ite_eq_left h2, ite_eq_left h2']
    · have h2' : ¬ S' = bondFlip j S := by
        intro e
        apply h2
        rw [e, wdg_bondFlip_bondFlip]
      rw [ite_eq_right h2, ite_eq_right h2']

lemma wdg_C1_transpose (b c : R) (j : Fin L) : (C1 b c j).transpose = C1 b c j := by
  ext r r'
  change C1 b c j r' r = C1 b c j r r'
  change (if r' = r then (if r' = j.castSucc ∨ r' = j.succ then c else 1)
      else if (r' = j.castSucc ∧ r = j.succ) ∨ (r' = j.succ ∧ r = j.castSucc) then b else 0) =
    (if r = r' then (if r = j.castSucc ∨ r = j.succ then c else 1)
      else if (r = j.castSucc ∧ r' = j.succ) ∨ (r = j.succ ∧ r' = j.castSucc) then b else 0)
  by_cases h : r' = r
  · subst h
    rfl
  · have h' : ¬ r = r' := fun e => h e.symm
    rw [ite_eq_right h, ite_eq_right h']
    have e : ((r' = j.castSucc ∧ r = j.succ) ∨ (r' = j.succ ∧ r = j.castSucc)) ↔
        ((r = j.castSucc ∧ r' = j.succ) ∨ (r = j.succ ∧ r' = j.castSucc)) := by
      constructor
      · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
        · exact Or.inr ⟨e2, e1⟩
        · exact Or.inl ⟨e2, e1⟩
      · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
        · exact Or.inr ⟨e2, e1⟩
        · exact Or.inl ⟨e2, e1⟩
    rw [if_congr e rfl rfl]

lemma wdg_row_eq (a b c : R) :
    (row a b c : Matrix (Conf L) (Conf L) R) =
      ((List.finRange L).map fun j => gate a b c j).prod := by
  unfold row
  rw [List.ofFn_eq_map]

lemma wdg_G1_eq (b c : R) :
    (G1 b c : Matrix (Fin (L+1)) (Fin (L+1)) R) =
      ((List.finRange L).map fun j => C1 b c j).prod := by
  unfold G1
  rw [List.ofFn_eq_map]

lemma wdg_row_transpose (a b c : R) :
    (row a b c : Matrix (Conf L) (Conf L) R).transpose =
      ((List.finRange L).reverse.map fun j => gate a b c j).prod := by
  have e : (Matrix.transpose ∘ fun j : Fin L => gate a b c j) = fun j => gate a b c j :=
    funext fun j => wdg_gate_transpose a b c j
  rw [wdg_row_eq, Matrix.transpose_list_prod, List.map_map, e, List.map_reverse]

lemma wdg_G1_transpose (b c : R) :
    (G1 b c : Matrix (Fin (L+1)) (Fin (L+1)) R).transpose =
      ((List.finRange L).reverse.map fun j => C1 b c j).prod := by
  have e : (Matrix.transpose ∘ fun j : Fin L => C1 b c j) = fun j => C1 b c j :=
    funext fun j => wdg_C1_transpose b c j
  rw [wdg_G1_eq, Matrix.transpose_list_prod, List.map_map, e, List.map_reverse]

/-! ### The row, its transpose and the double row

In the three statements below the size `L` of the one-particle matrix is given explicitly,
`G1 (L := L) b c * Ξ`. Without it Lean cannot find `L` before it chooses the instance of the
product and falls back on a default instance; in Mathlib v4.36 this is the product of
`CStarMatrix` (a copy of `Matrix`), definitionally the same matrix but a different term, on
which the lemmas about products of matrices do not rewrite. -/

/-- The row acts on exterior products as the exterior power of `G1`. -/
theorem row_mulVec_wedge (b c : R) (h : c * c - b * b = 1) (Ξ : Matrix (Fin (L+1)) (Fin m) R) :
    (row 1 b c).mulVec (wedge Ξ) = wedge (G1 (L := L) b c * Ξ) := by
  rw [wdg_row_eq, wdg_G1_eq]
  exact wdg_list_mulVec_wedge b c h _ Ξ

/-- The transposed row acts on exterior products as the exterior power of `G1ᵀ`. -/
theorem row_transpose_mulVec_wedge (b c : R) (h : c * c - b * b = 1)
    (Ξ : Matrix (Fin (L+1)) (Fin m) R) :
    (row 1 b c).transpose.mulVec (wedge Ξ) = wedge ((G1 (L := L) b c).transpose * Ξ) := by
  rw [wdg_row_transpose, wdg_G1_transpose]
  exact wdg_list_mulVec_wedge b c h _ Ξ

/-- The double row acts on exterior products as the exterior power of `V1`. -/
theorem doubleRow_mulVec_wedge (b c : R) (h : c * c - b * b = 1)
    (Ξ : Matrix (Fin (L+1)) (Fin m) R) :
    (doubleRow 1 b c).mulVec (wedge Ξ) = wedge (V1 (L := L) b c * Ξ) := by
  unfold doubleRow V1
  rw [← Matrix.mulVec_mulVec, row_transpose_mulVec_wedge b c h, row_mulVec_wedge b c h,
    Matrix.mul_assoc]

/-- A change of basis of the columns multiplies the exterior product by its determinant. -/
theorem wedge_mul (Ξ : Matrix (Fin (L+1)) (Fin m) R) (U : Matrix (Fin m) (Fin m) R)
    (S : Conf L) :
    wedge (Ξ * U) S = wedge Ξ S * U.det := by
  by_cases hS : S.card = m
  · rw [wdg_wedge_of_card _ S hS, wdg_wedge_of_card _ S hS, ← Matrix.det_mul]
    refine congrArg Matrix.det ?_
    ext i k
    rfl
  · rw [wdg_wedge_of_card_ne _ S hS, wdg_wedge_of_card_ne _ S hS, zero_mul]

/-- If the columns of `Ξ` span a subspace invariant under `V1`, with matrix `U`, their exterior
product is an eigenvector of the double row, with eigenvalue `det U`. -/
theorem wdg_doubleRow_mulVec_wedge_of_mul_eq (b c : R) (h : c * c - b * b = 1)
    (Ξ : Matrix (Fin (L+1)) (Fin m) R) (U : Matrix (Fin m) (Fin m) R)
    (hV : V1 (L := L) b c * Ξ = Ξ * U) :
    (doubleRow 1 b c).mulVec (wedge Ξ) = U.det • wedge Ξ := by
  funext S
  rw [doubleRow_mulVec_wedge b c h, hV, wedge_mul, Pi.smul_apply, smul_eq_mul, mul_comm]

end XXZ.Step37
