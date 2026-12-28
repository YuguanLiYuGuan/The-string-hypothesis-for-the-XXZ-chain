import Mathlib
import XXZ.Step36Slater
import XXZ.Step34Physical

/-! Step 36, item 4c. The Slater determinants are eigenvectors of the hopping matrix.

At `Δ = 0` the Hamiltonian exchanges unlike neighbours (`hopping_mulVec`). On a determinant of
sine modes a hop replaces one column, by the value of the modes at a neighbouring site. A hop
onto an occupied site gives two equal columns, a hop off the chain gives a zero column, and
every other hop gives the determinant of the new word, already in increasing order
(`ord_move`). Summing all replacements of one column by its two neighbours and using the
three-term recurrence of the sine modes gives the trace of the one-particle energies
(`sum_det_updateCol_mul`).

`slater_eigen` holds for every pairing. -/
noncomputable section
open Finset Real
namespace XXZ.Step36
open Step33 Step34 Step34.Modes

variable {n : ℕ}

/-! ### The hopping matrix in the spin basis -/

/-- The left and right sites of a bond. -/
def left (j : Fin (2*n-1)) : Fin (2*n) := ⟨j.val, by have := j.isLt; omega⟩
def right (j : Fin (2*n-1)) : Fin (2*n) := ⟨j.val+1, by have := j.isLt; omega⟩

lemma left_ne_right (j : Fin (2*n-1)) : left j ≠ right j := by
  intro h
  have := congrArg Fin.val h
  simp [left, right] at this

/-- At `Δ = 0` the Hamiltonian exchanges unlike neighbours, with coefficient `-1`. -/
theorem hopping_mulVec (u : Word n → ℝ) (s : Word n) :
    (hopping n).mulVec u s = -∑ j : Fin (2*n-1), (hop s j).elim 0 u := by
  apply Complex.ofReal_injective
  have h := congrFun (Step22.H_apply n 0 (fun t => (u t : ℂ))) s
  have e : (((hopping n).mulVec u s : ℝ) : ℂ) =
      (Step22.H n 0).mulVec (fun t => (u t : ℂ)) s := by
    simp only [Matrix.mulVec, dotProduct]
    push_cast
    exact sum_congr rfl fun t _ => by rw [hopping_entry]
  rw [e, h, openXXZ]
  push_cast
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  cases hop s j <;> simp [bondContribution]

lemma swap_word_eq_iff (s : Word n) (a b : Fin (2*n)) :
    (⟨s.val.map (Equiv.swap a b).toEmbedding, by simp [s.property]⟩ : Word n) = s ↔
      (a ∈ s.val ↔ b ∈ s.val) := by
  constructor
  · intro e
    have hval : s.val.map (Equiv.swap a b).toEmbedding = s.val := congrArg Subtype.val e
    have he : a ∈ s.val.map (Equiv.swap a b).toEmbedding ↔ a ∈ s.val := by rw [hval]
    simpa [Finset.mem_map_equiv] using he.symm
  · intro h
    apply Subtype.ext
    ext x
    change x ∈ s.val.map (Equiv.swap a b).toEmbedding ↔ x ∈ s.val
    rw [Finset.mem_map_equiv]
    by_cases ha : x = a
    · simpa [ha] using h.symm
    by_cases hb : x = b
    · simpa [hb] using h
    simp [Equiv.swap_apply_of_ne_of_ne ha hb]

lemma hop_none {s : Word n} {j : Fin (2*n-1)} (h : left j ∈ s.val ↔ right j ∈ s.val) :
    hop s j = none := by
  have e : hop s j = if (⟨s.val.map (Equiv.swap (left j) (right j)).toEmbedding,
      by simp [s.property]⟩ : Word n) = s then none
      else some ⟨s.val.map (Equiv.swap (left j) (right j)).toEmbedding,
        by simp [s.property]⟩ := rfl
  rw [e, ite_eq_left ((swap_word_eq_iff s _ _).mpr h)]

lemma hop_some {s : Word n} {j : Fin (2*n-1)} (h : ¬(left j ∈ s.val ↔ right j ∈ s.val)) :
    ∃ t : Word n, hop s j = some t ∧
      t.val = s.val.map (Equiv.swap (left j) (right j)).toEmbedding := by
  refine ⟨⟨s.val.map (Equiv.swap (left j) (right j)).toEmbedding, by simp [s.property]⟩,
    ?_, rfl⟩
  have e : hop s j = if (⟨s.val.map (Equiv.swap (left j) (right j)).toEmbedding,
      by simp [s.property]⟩ : Word n) = s then none
      else some ⟨s.val.map (Equiv.swap (left j) (right j)).toEmbedding,
        by simp [s.property]⟩ := rfl
  rw [e, ite_eq_right ((swap_word_eq_iff s _ _).not.mpr h)]

lemma map_swap_eq_insert (s : Finset (Fin (2*n))) {a b : Fin (2*n)} (ha : a ∈ s) (hb : b ∉ s) :
    s.map (Equiv.swap a b).toEmbedding = insert b (s.erase a) := by
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  ext x
  rw [Finset.mem_map_equiv, Equiv.symm_swap]
  by_cases hxa : x = a
  · subst hxa
    simp [hab, hb]
  by_cases hxb : x = b
  · subst hxb
    simp [ha]
  simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, hxa, hxb]

/-! ### Moving one particle keeps the increasing order -/

/-- Replace the `l`-th site of a word by a free site which no other occupied site separates
from it. The increasing enumeration changes in the `l`-th place only. -/
theorem ord_move (s t : Word n) (l : Fin n) (x' : Fin (2*n)) (hx' : x' ∉ s.val)
    (ht : t.val = insert x' (s.val.erase (ord s l)))
    (hbetween : ∀ l', l' ≠ l → (ord s l' < ord s l ↔ ord s l' < x')) :
    (ord t : Fin n → Fin (2*n)) = Function.update (ord s) l x' := by
  symm
  change Function.update (ord s) l x' = (t.val.orderEmbOfFin t.property : Fin n → Fin (2*n))
  apply Finset.orderEmbOfFin_unique t.property
  · intro l'
    rw [ht]
    by_cases h : l' = l
    · subst h
      simp
    · rw [Function.update_of_ne h]
      exact mem_insert_of_mem
        (mem_erase.mpr ⟨fun e => h ((ord s).injective e), ord_mem s l'⟩)
  · intro l₁ l₂ h12
    by_cases h1 : l₁ = l
    · subst h1
      have h2 : l₂ ≠ l₁ := h12.ne'
      rw [Function.update_self, Function.update_of_ne h2]
      have hlt : ord s l₁ < ord s l₂ := (ord s).strictMono h12
      have hne : x' ≠ ord s l₂ := fun e => hx' (e ▸ ord_mem s l₂)
      have hnot : ¬ ord s l₂ < x' := fun hc => (lt_asymm hlt) ((hbetween l₂ h2).mpr hc)
      exact lt_of_le_of_ne (not_lt.mp hnot) hne
    · by_cases h2 : l₂ = l
      · subst h2
        rw [Function.update_self, Function.update_of_ne h1]
        exact (hbetween l₁ h1).mp ((ord s).strictMono h12)
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact (ord s).strictMono h12

lemma site_move (s t : Word n) (l : Fin n) (x' : Fin (2*n))
    (h : (ord t : Fin n → Fin (2*n)) = Function.update (ord s) l x') :
    (fun l' => (ord t l').val + 1) =
      Function.update (fun l' => (ord s l').val + 1) l (x'.val + 1) := by
  funext l'
  have h' := congrFun h l'
  simp only [Function.update_apply] at h' ⊢
  rw [h']
  split_ifs <;> rfl

/-! ### Determinants on arbitrary tuples of sites -/

/-- The determinant of the modes of `w` on a tuple of site numbers, not necessarily increasing
and not necessarily inside the chain. -/
def siteDet (p : Pairing n) (w : Word n) (y : Fin n → ℕ) : ℝ :=
  (Matrix.of fun k l => wave (2*n+1) (number p (ord w k)) (y l)).det

lemma slaterMatrix_eq (p : Pairing n) (s w : Word n) :
    slaterMatrix p s w = siteDet p w (fun l => (ord s l).val + 1) := rfl

lemma siteDet_update (p : Pairing n) (w : Word n) (y : Fin n → ℕ) (l : Fin n) (r : ℕ) :
    siteDet p w (Function.update y l r) =
      ((Matrix.of fun k l' => wave (2*n+1) (number p (ord w k)) (y l')).updateCol l
        (fun k => wave (2*n+1) (number p (ord w k)) r)).det := by
  unfold siteDet
  refine congrArg Matrix.det ?_
  ext k l'
  by_cases h : l' = l
  · subst h
    simp
  · simp [h]

lemma siteDet_eq_zero_of_eq (p : Pairing n) (w : Word n) (y : Fin n → ℕ) {l l' : Fin n}
    (hne : l ≠ l') (h : y l = y l') : siteDet p w y = 0 := by
  apply Matrix.det_zero_of_column_eq hne
  intro k
  simp [h]

lemma siteDet_eq_zero_of_end (p : Pairing n) (w : Word n) (y : Fin n → ℕ) (l : Fin n)
    (h : y l = 0 ∨ y l = 2*n+1) : siteDet p w y = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero l
  intro k
  rcases h with h | h
  · simp [h, wave]
  · rw [Matrix.of_apply, h, wave, phase_sin _ _ (by omega), mul_zero]

lemma wave_recurrence (h i r : ℕ) :
    wave h i r + wave h i (r+2) = 2 * cos (phase h i) * wave h i (r+1) := by
  unfold wave
  push_cast
  rw [show ((r:ℝ)+2) * phase h i = ((r:ℝ)+1)*phase h i + phase h i by ring,
    show (r:ℝ) * phase h i = ((r:ℝ)+1)*phase h i - phase h i by ring, sin_add, sin_sub]
  ring

/-- Replacing each column in turn by a row-wise multiple of itself and adding up multiplies
the determinant by the sum of the multipliers. -/
lemma sum_det_updateCol_mul (M : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    ∑ l, (M.updateCol l fun k => c k * M k l).det = (∑ k, c k) * M.det := by
  have h (l : Fin n) : (M.updateCol l fun k => c k * M k l).det =
      ∑ k, M.adjugate l k * (c k * M k l) := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
  simp_rw [h]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have hk := congrFun (congrFun (Matrix.mul_adjugate M) k) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hk
  rw [← hk, mul_sum]
  exact sum_congr rfl fun l _ => by ring

/-- All single moves of one site to a neighbouring site number. -/
theorem siteDet_hops (p : Pairing n) (w : Word n) (y : Fin n → ℕ) (hy : ∀ l, 1 ≤ y l) :
    ∑ l, (siteDet p w (Function.update y l (y l + 1)) +
        siteDet p w (Function.update y l (y l - 1))) =
      (∑ k, 2 * cos (phase (2*n+1) (number p (ord w k)))) * siteDet p w y := by
  unfold siteDet
  rw [← sum_det_updateCol_mul]
  refine sum_congr rfl fun l _ => ?_
  have e1 := siteDet_update p w y l (y l + 1)
  have e2 := siteDet_update p w y l (y l - 1)
  unfold siteDet at e1 e2
  rw [e1, e2, ← Matrix.det_updateCol_add]
  refine congrArg Matrix.det (congrArg _ (funext fun k => ?_))
  obtain ⟨r, hr⟩ : ∃ r, y l = r + 1 := ⟨y l - 1, by have := hy l; omega⟩
  simp only [Pi.add_apply, Matrix.of_apply, hr, Nat.add_sub_cancel]
  rw [add_comm]
  exact wave_recurrence _ _ r

/-! ### The sum over bonds -/

lemma sum_ite_ord_of_notMem (s : Word n) {x : Fin (2*n)} (hx : x ∉ s.val) (f : Fin n → ℝ) :
    (∑ l, if ord s l = x then f l else 0) = 0 :=
  sum_eq_zero fun l _ => ite_eq_right fun h : ord s l = x => hx (h ▸ ord_mem s l)

lemma sum_ite_ord (s : Word n) {x : Fin (2*n)} {l₀ : Fin n} (h : ord s l₀ = x)
    (f : Fin n → ℝ) : (∑ l, if ord s l = x then f l else 0) = f l₀ := by
  subst h
  rw [sum_eq_single l₀]
  · rw [ite_eq_left rfl]
  · intro l _ hl
    exact ite_eq_right fun h : ord s l = ord s l₀ => hl ((ord s).injective h)
  · intro h
    exact absurd (mem_univ _) h

lemma sum_bond_left (x : Fin (2*n)) (T : ℝ) (hT : x.val + 1 = 2*n → T = 0) :
    (∑ j : Fin (2*n-1), if x = left j then T else 0) = T := by
  by_cases hlt : x.val + 1 < 2*n
  · have e : x = left (⟨x.val, by omega⟩ : Fin (2*n-1)) := Fin.ext rfl
    rw [sum_eq_single (⟨x.val, by omega⟩ : Fin (2*n-1))]
    · rw [ite_eq_left e]
    · intro j _ hj
      refine ite_eq_right fun h : x = left j => hj ?_
      apply Fin.ext
      have := congrArg Fin.val h
      simp only [left] at this
      exact this.symm
    · intro h
      exact absurd (mem_univ _) h
  · have h0 : T = 0 := hT (by have := x.isLt; omega)
    rw [h0]
    simp

lemma sum_bond_right (x : Fin (2*n)) (T : ℝ) (hT : x.val = 0 → T = 0) :
    (∑ j : Fin (2*n-1), if x = right j then T else 0) = T := by
  by_cases h0 : x.val = 0
  · rw [hT h0]
    simp
  · have e : x = right (⟨x.val - 1, by have := x.isLt; omega⟩ : Fin (2*n-1)) := by
      apply Fin.ext
      simp only [right]
      omega
    rw [sum_eq_single (⟨x.val - 1, by have := x.isLt; omega⟩ : Fin (2*n-1))]
    · rw [ite_eq_left e]
    · intro j _ hj
      refine ite_eq_right fun h : x = right j => hj ?_
      apply Fin.ext
      have := congrArg Fin.val h
      simp only [right] at this
      simp only
      omega
    · intro h
      exact absurd (mem_univ _) h

/-- One bond of the hopping matrix, in terms of column replacements. -/
private lemma hop_term (p : Pairing n) (s w : Word n) (j : Fin (2*n-1)) :
    (hop s j).elim 0 (fun t => slaterMatrix p t w) =
      (∑ l, if ord s l = left j then
        siteDet p w (Function.update (fun l' => (ord s l').val + 1) l ((ord s l).val + 1 + 1))
        else 0) +
      (∑ l, if ord s l = right j then
        siteDet p w (Function.update (fun l' => (ord s l').val + 1) l ((ord s l).val + 1 - 1))
        else 0) := by
  have hlr : (left j).val = j.val := rfl
  have hrr : (right j).val = j.val + 1 := rfl
  by_cases ha : left j ∈ s.val <;> by_cases hb : right j ∈ s.val
  · -- both sites occupied: each replacement repeats a column
    obtain ⟨la, hla⟩ := exists_ord ha
    obtain ⟨lb, hlb⟩ := exists_ord hb
    have hva : (ord s la).val = j.val := by rw [hla, hlr]
    have hvb : (ord s lb).val = j.val + 1 := by rw [hlb, hrr]
    have hne : la ≠ lb := by
      rintro rfl
      omega
    rw [hop_none (iff_of_true ha hb), Option.elim_none, sum_ite_ord s hla, sum_ite_ord s hlb,
      siteDet_eq_zero_of_eq p w _ hne (by
        rw [Function.update_self, Function.update_of_ne hne.symm]
        omega),
      siteDet_eq_zero_of_eq p w _ hne.symm (by
        rw [Function.update_self, Function.update_of_ne hne]
        omega), add_zero]
  · -- the particle at the left site moves to the right
    obtain ⟨la, hla⟩ := exists_ord ha
    have hva : (ord s la).val = j.val := by rw [hla, hlr]
    obtain ⟨t, ht, htval⟩ := hop_some (s := s) (j := j) (by simp [ha, hb])
    rw [map_swap_eq_insert s.val ha hb] at htval
    have hord := ord_move s t la (right j) hb (by rw [htval, hla]) (by
      intro l' hl'
      have h1 : ord s l' ≠ left j := fun e => hl' ((ord s).injective (e.trans hla.symm))
      have h2 : ord s l' ≠ right j := fun e => hb (e ▸ ord_mem s l')
      have h1' : (ord s l').val ≠ j.val := fun e => h1 (Fin.ext e)
      have h2' : (ord s l').val ≠ j.val + 1 := fun e => h2 (Fin.ext e)
      rw [hla, Fin.lt_def, Fin.lt_def, hlr, hrr]
      omega)
    rw [ht, Option.elim_some, sum_ite_ord s hla, sum_ite_ord_of_notMem s hb, add_zero,
      slaterMatrix_eq, site_move s t la (right j) hord, hrr, hva]
  · -- the particle at the right site moves to the left
    obtain ⟨lb, hlb⟩ := exists_ord hb
    have hvb : (ord s lb).val = j.val + 1 := by rw [hlb, hrr]
    obtain ⟨t, ht, htval⟩ := hop_some (s := s) (j := j) (by simp [ha, hb])
    rw [Equiv.swap_comm, map_swap_eq_insert s.val hb ha] at htval
    have hord := ord_move s t lb (left j) ha (by rw [htval, hlb]) (by
      intro l' hl'
      have h1 : ord s l' ≠ right j := fun e => hl' ((ord s).injective (e.trans hlb.symm))
      have h2 : ord s l' ≠ left j := fun e => ha (e ▸ ord_mem s l')
      have h1' : (ord s l').val ≠ j.val + 1 := fun e => h1 (Fin.ext e)
      have h2' : (ord s l').val ≠ j.val := fun e => h2 (Fin.ext e)
      rw [hlb, Fin.lt_def, Fin.lt_def, hlr, hrr]
      omega)
    rw [ht, Option.elim_some, sum_ite_ord_of_notMem s ha, sum_ite_ord s hlb, zero_add,
      slaterMatrix_eq, site_move s t lb (left j) hord, hlr, hvb]
    rfl
  · rw [hop_none (iff_of_false ha hb), Option.elim_none, sum_ite_ord_of_notMem s ha,
      sum_ite_ord_of_notMem s hb, add_zero]

/-- The sum over bonds of the hopping terms of a Slater determinant. -/
theorem hop_sum (p : Pairing n) (s w : Word n) :
    ∑ j : Fin (2*n-1), (hop s j).elim 0 (fun t => slaterMatrix p t w) =
      (2 * ∑ a ∈ w.val, value p a) * slaterMatrix p s w := by
  simp_rw [hop_term]
  rw [sum_add_distrib, sum_comm, sum_comm (γ := Fin (2*n-1)), ← sum_add_distrib]
  have hT (l : Fin n) :
      (∑ j : Fin (2*n-1), if ord s l = left j then
          siteDet p w (Function.update (fun l' => (ord s l').val + 1) l ((ord s l).val + 1 + 1))
          else 0) +
      (∑ j : Fin (2*n-1), if ord s l = right j then
          siteDet p w (Function.update (fun l' => (ord s l').val + 1) l ((ord s l).val + 1 - 1))
          else 0) =
      siteDet p w (Function.update (fun l' => (ord s l').val + 1) l ((ord s l).val + 1 + 1)) +
      siteDet p w (Function.update (fun l' => (ord s l').val + 1) l ((ord s l).val + 1 - 1)) := by
    rw [sum_bond_left _ _ (fun h => siteDet_eq_zero_of_end p w _ l (Or.inr (by
        rw [Function.update_self]
        omega))),
      sum_bond_right _ _ (fun h => siteDet_eq_zero_of_end p w _ l (Or.inl (by
        rw [Function.update_self]
        omega)))]
  rw [sum_congr rfl fun l _ => hT l,
    siteDet_hops p w (fun l' => (ord s l').val + 1) (fun l => by omega), slaterMatrix_eq,
    ← mul_sum, sum_ord w (fun a => cos (phase (2*n+1) (number p a)))]
  rfl

/-- **The Slater determinants are eigenvectors of the hopping matrix**, with the mode
energies of the pairing as eigenvalues. -/
theorem slater_eigen (p : Pairing n) :
    hopping n * slaterMatrix p = slaterMatrix p * Matrix.diagonal (modeEnergy p) := by
  ext s w
  rw [Matrix.mul_diagonal]
  have hmv : (hopping n * slaterMatrix p) s w =
      (hopping n).mulVec (fun t => slaterMatrix p t w) s := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmv, hopping_mulVec, hop_sum, energy_sum]
  ring

end XXZ.Step36
