import Mathlib
import XXZ.Step36SlaterEigen
import XXZ.Step36SlaterRank

/-! Step 36, item 4c. Matrix elements of the wall count between Slater determinants.

A bond is a wall exactly when one of its two sites is empty and the other is not. In terms of
the indicators `e` of empty sites this is `e + e' - 2 e e'`, and both `e` and `e e'` are
products over the occupied sites. The weighted Cauchy–Binet formula therefore turns every
matrix element into a sum over bonds of three determinants of size `n` (`wall_gram`):
the matrix `(δ_{α k, β l})` minus a matrix of rank one or two.

* `slater_diagonal`: the diagonal elements are `diagonalExpectation`.
* `wall_zero_of_card`: the element vanishes when more than two modes differ.
* `wall_replaceTwo`: if `β` is the increasing enumeration of `w` with two entries replaced
  in place, the element is `-2 * element` with no sign.
* `wall_perm`: an injective enumeration of the modes of `v` differs from the increasing one
  by a permutation, whose sign multiplies the element. -/
noncomputable section
open Finset Real
namespace XXZ.Step36
open Step33 Step34 Step34.Modes

variable {n : ℕ}

/-! ### The wall count as a combination of product weights -/

/-- Indicator of an empty site. -/
def emptyAt (s : Word n) (x : Fin (2*n)) : ℝ := if x ∈ s.val then 0 else 1

lemma prod_empty_one (s : Word n) (x : Fin (2*n)) :
    ∏ z ∈ s.val, (1 - if z = x then (1:ℝ) else 0) = emptyAt s x := by
  unfold emptyAt
  split_ifs with hx
  · exact prod_eq_zero hx (by simp)
  · refine prod_eq_one fun z hz => ?_
    have hzx : z ≠ x := fun e => hx (e ▸ hz)
    simp [hzx]

lemma prod_empty_two (s : Word n) {x x' : Fin (2*n)} (hne : x ≠ x') :
    ∏ z ∈ s.val, (1 - (if z = x then (1:ℝ) else 0) - if z = x' then 1 else 0) =
      emptyAt s x * emptyAt s x' := by
  unfold emptyAt
  by_cases hx : x ∈ s.val
  · rw [ite_eq_left hx, zero_mul]
    exact prod_eq_zero hx (by simp [hne])
  by_cases hx' : x' ∈ s.val
  · rw [ite_eq_left hx', mul_zero]
    exact prod_eq_zero hx' (by simp [hne.symm])
  · rw [ite_eq_right hx, ite_eq_right hx', mul_one]
    refine prod_eq_one fun z hz => ?_
    have hzx : z ≠ x := fun e => hx (e ▸ hz)
    have hzx' : z ≠ x' := fun e => hx' (e ▸ hz)
    simp [hzx, hzx']

lemma domainWallCount_eq (s : Word n) :
    (domainWallCount s : ℝ) = ∑ j : Fin (2*n-1),
      (emptyAt s (left j) + emptyAt s (right j) -
        2 * (emptyAt s (left j) * emptyAt s (right j))) := by
  have h : domainWallCount s =
      ∑ j : Fin (2*n-1), if (left j ∈ s.val ↔ right j ∈ s.val) then 0 else 1 := rfl
  rw [h]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  unfold emptyAt
  by_cases ha : left j ∈ s.val <;> by_cases hb : right j ∈ s.val <;> simp [ha, hb] <;> norm_num

/-! ### Three determinants for each bond -/

/-- Overlap of two tuples of modes with one site removed. -/
def bondOne (p : Pairing n) (α β : Fin n → Fin (2*n)) (x : Fin (2*n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l => (if α k = β l then (1:ℝ) else 0) - orbital p (α k) x * orbital p (β l) x

/-- Overlap of two tuples of modes with two sites removed. -/
def bondTwo (p : Pairing n) (α β : Fin n → Fin (2*n)) (x x' : Fin (2*n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l => (if α k = β l then (1:ℝ) else 0) - orbital p (α k) x * orbital p (β l) x
    - orbital p (α k) x' * orbital p (β l) x'

lemma sum_orbital_ite (p : Pairing n) (a b x : Fin (2*n)) :
    ∑ z, orbital p a z * (if z = x then (1:ℝ) else 0) * orbital p b z =
      orbital p a x * orbital p b x := by
  rw [sum_eq_single x]
  · simp
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (mem_univ _) h

theorem gram_empty_one (p : Pairing n) (α β : Fin n → Fin (2*n)) (x : Fin (2*n)) :
    ∑ s : Word n, emptyAt s x * (tupleDet p α s * tupleDet p β s) = (bondOne p α β x).det := by
  simp_rw [← prod_empty_one]
  rw [gram_weighted]
  refine congrArg Matrix.det ?_
  ext k l
  simp only [bondOne, Matrix.of_apply, mul_sub, sub_mul, mul_one]
  rw [sum_sub_distrib, orbital_orthogonal, sum_orbital_ite]

theorem gram_empty_two (p : Pairing n) (α β : Fin n → Fin (2*n)) {x x' : Fin (2*n)}
    (hne : x ≠ x') :
    ∑ s : Word n, emptyAt s x * emptyAt s x' * (tupleDet p α s * tupleDet p β s) =
      (bondTwo p α β x x').det := by
  simp_rw [← prod_empty_two _ hne]
  rw [gram_weighted]
  refine congrArg Matrix.det ?_
  ext k l
  simp only [bondTwo, Matrix.of_apply, mul_sub, sub_mul, mul_one]
  rw [sum_sub_distrib, sum_sub_distrib, orbital_orthogonal, sum_orbital_ite, sum_orbital_ite]

/-- **The wall count between two tuples of modes**, as a sum over bonds of determinants of
size `n`. -/
theorem wall_gram (p : Pairing n) (α β : Fin n → Fin (2*n)) :
    ∑ s : Word n, tupleDet p α s * (domainWallCount s : ℝ) * tupleDet p β s =
      ∑ j : Fin (2*n-1), ((bondOne p α β (left j)).det + (bondOne p α β (right j)).det
        - 2 * (bondTwo p α β (left j) (right j)).det) := by
  have h (j : Fin (2*n-1)) : (bondOne p α β (left j)).det + (bondOne p α β (right j)).det
        - 2 * (bondTwo p α β (left j) (right j)).det =
      ∑ s : Word n, tupleDet p α s * (emptyAt s (left j) + emptyAt s (right j)
        - 2 * (emptyAt s (left j) * emptyAt s (right j))) * tupleDet p β s := by
    rw [← gram_empty_one, ← gram_empty_one, ← gram_empty_two p α β (left_ne_right j), mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  simp_rw [h, domainWallCount_eq, mul_sum, sum_mul]
  rw [sum_comm]

/-- The wall matrix in the Slater basis. -/
lemma wall_element (p : Pairing n) (w v : Word n) :
    ((slaterMatrix p).transpose * Matrix.diagonal (fun s : Word n => (domainWallCount s : ℝ)) *
      slaterMatrix p) w v =
      ∑ s : Word n, tupleDet p (ord w) s * (domainWallCount s : ℝ) * tupleDet p (ord v) s := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_diagonal]
  rfl

/-! ### Diagonal elements -/

lemma occupied_eq (p : Pairing n) (w : Word n) (r s : ℕ) :
    occupied p w r s = ∑ k, wave (2*n+1) (number p (ord w k)) r *
      wave (2*n+1) (number p (ord w k)) s := by
  rw [sum_ord w (fun a => wave (2*n+1) (number p a) r * wave (2*n+1) (number p a) s),
    ← Fintype.sum_ite_mem w.val, ← Equiv.sum_comp p, Fintype.sum_prod_type]
  unfold occupied bit
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  rw [show number p (p (i, b)) = index n i b by simp [number]]
  split_ifs <;> simp

theorem slater_diagonal (hn : 1 ≤ n) (p : Pairing n) (w : Word n) :
    ((slaterMatrix p).transpose * Matrix.diagonal (fun s : Word n => (domainWallCount s : ℝ)) *
      slaterMatrix p) w w = diagonalExpectation p w := by
  rw [wall_element, wall_gram]
  have h1 (x : Fin (2*n)) : (bondOne p (ord w) (ord w) x).det =
      1 - ∑ k, orbital p (ord w k) x * orbital p (ord w k) x := by
    rw [← det_one_sub_rank_one (fun k => orbital p (ord w k) x)
      (fun k => orbital p (ord w k) x)]
    refine congrArg Matrix.det ?_
    ext k l
    simp only [bondOne, Matrix.of_apply, EmbeddingLike.apply_eq_iff_eq]
  have h2 (x x' : Fin (2*n)) : (bondTwo p (ord w) (ord w) x x').det =
      (1 - ∑ k, orbital p (ord w k) x * orbital p (ord w k) x) *
        (1 - ∑ k, orbital p (ord w k) x' * orbital p (ord w k) x') -
      (∑ k, orbital p (ord w k) x * orbital p (ord w k) x') *
        (∑ k, orbital p (ord w k) x' * orbital p (ord w k) x) := by
    rw [← det_one_sub_rank_two (fun k => orbital p (ord w k) x)
      (fun k => orbital p (ord w k) x) (fun k => orbital p (ord w k) x')
      (fun k => orbital p (ord w k) x')]
    refine congrArg Matrix.det ?_
    ext k l
    simp only [bondTwo, Matrix.of_apply, EmbeddingLike.apply_eq_iff_eq]
  have hcard : ((2*n-1 : ℕ) : ℝ) = 2*(n:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hhalf : (2*(n:ℝ) - 1)/2 = ∑ _j : Fin (2*n-1), (1/2 : ℝ) := by
    rw [← hcard]
    simp
    ring
  unfold diagonalExpectation
  rw [Finset.sum_range, Finset.sum_range, hhalf, sum_div, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have e1 : ∑ k, orbital p (ord w k) (left j) * orbital p (ord w k) (left j) =
      occupied p w (j.val+1) (j.val+1) := (occupied_eq p w _ _).symm
  have e2 : ∑ k, orbital p (ord w k) (right j) * orbital p (ord w k) (right j) =
      occupied p w (j.val+2) (j.val+2) := (occupied_eq p w _ _).symm
  have e3 : ∑ k, orbital p (ord w k) (left j) * orbital p (ord w k) (right j) =
      occupied p w (j.val+1) (j.val+2) := (occupied_eq p w _ _).symm
  have e4 : ∑ k, orbital p (ord w k) (right j) * orbital p (ord w k) (left j) =
      occupied p w (j.val+1) (j.val+2) := by
    rw [← e3]
    exact sum_congr rfl fun k _ => mul_comm _ _
  rw [h1, h1, h2, e1, e2, e3, e4]
  ring

/-! ### More than two modes differ -/

lemma bondOne_det_zero (p : Pairing n) (α β : Fin n → Fin (2*n)) (x : Fin (2*n))
    (Z : Finset (Fin n)) (hZ : 1 < Z.card) (hM : ∀ k ∈ Z, ∀ l, α k ≠ β l) :
    (bondOne p α β x).det = 0 := by
  have h := det_eq_zero_of_zero_rows (q := 1)
    (Matrix.of fun k l => if α k = β l then (1:ℝ) else 0)
    (Matrix.of fun k _ => orbital p (α k) x) (Matrix.of fun l _ => orbital p (β l) x) Z hZ
    (fun k hk l => by rw [Matrix.of_apply, ite_eq_right (hM k hk l)])
  rw [← h]
  refine congrArg Matrix.det ?_
  ext k l
  simp [bondOne, Matrix.mul_apply]

lemma bondTwo_det_zero (p : Pairing n) (α β : Fin n → Fin (2*n)) (x x' : Fin (2*n))
    (Z : Finset (Fin n)) (hZ : 2 < Z.card) (hM : ∀ k ∈ Z, ∀ l, α k ≠ β l) :
    (bondTwo p α β x x').det = 0 := by
  have h := det_eq_zero_of_zero_rows (q := 2)
    (Matrix.of fun k l => if α k = β l then (1:ℝ) else 0)
    (Matrix.of fun k i => ![orbital p (α k) x, orbital p (α k) x'] i)
    (Matrix.of fun l i => ![orbital p (β l) x, orbital p (β l) x'] i) Z hZ
    (fun k hk l => by rw [Matrix.of_apply, ite_eq_right (hM k hk l)])
  rw [← h]
  refine congrArg Matrix.det ?_
  ext k l
  simp only [bondTwo, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem wall_zero_of_card (p : Pairing n) (w v : Word n) (h : 2 < (w.val \ v.val).card) :
    ∑ s : Word n, tupleDet p (ord w) s * (domainWallCount s : ℝ) * tupleDet p (ord v) s = 0 := by
  rw [wall_gram]
  have hcard : (univ.filter fun k => ord w k ∉ v.val).card = (w.val \ v.val).card := by
    apply card_bij (fun k _ => ord w k)
    · intro k hk
      exact mem_sdiff.mpr ⟨ord_mem w k, (mem_filter.mp hk).2⟩
    · intro k _ k' _ e
      exact (ord w).injective e
    · intro a ha
      obtain ⟨k, rfl⟩ := exists_ord (mem_sdiff.mp ha).1
      exact ⟨k, mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp ha).2⟩, rfl⟩
  have hM : ∀ k ∈ univ.filter (fun k => ord w k ∉ v.val), ∀ l, ord w k ≠ ord v l := by
    intro k hk l e
    exact (mem_filter.mp hk).2 (e ▸ ord_mem v l)
  refine sum_eq_zero fun j _ => ?_
  rw [bondOne_det_zero p _ _ _ _ (by omega) hM, bondOne_det_zero p _ _ _ _ (by omega) hM,
    bondTwo_det_zero p _ _ _ _ _ (by omega) hM]
  ring

/-! ### Exactly two modes replaced in place -/

/-- The increasing enumeration of `w` with the entries at `k₁` and `k₂` replaced. -/
def replaceTwo (w : Word n) (k₁ k₂ : Fin n) (c d : Fin (2*n)) : Fin n → Fin (2*n) :=
  fun k => if k = k₁ then c else if k = k₂ then d else ord w k

lemma replaceTwo_first (w : Word n) (k₁ k₂ : Fin n) (c d : Fin (2*n)) :
    replaceTwo w k₁ k₂ c d k₁ = c := by simp [replaceTwo]

lemma replaceTwo_second (w : Word n) {k₁ k₂ : Fin n} (hk : k₁ ≠ k₂) (c d : Fin (2*n)) :
    replaceTwo w k₁ k₂ c d k₂ = d := by simp [replaceTwo, hk.symm]

lemma replaceTwo_other (w : Word n) {k₁ k₂ k : Fin n} (h1 : k ≠ k₁) (h2 : k ≠ k₂)
    (c d : Fin (2*n)) : replaceTwo w k₁ k₂ c d k = ord w k := by simp [replaceTwo, h1, h2]

lemma replaceTwo_injective (w : Word n) {k₁ k₂ : Fin n} (hk : k₁ ≠ k₂) {c d : Fin (2*n)}
    (hc : c ∉ w.val) (hd : d ∉ w.val) (hcd : c ≠ d) :
    Function.Injective (replaceTwo w k₁ k₂ c d) := by
  have hc' (k : Fin n) : ord w k ≠ c := fun e => hc (e ▸ ord_mem w k)
  have hd' (k : Fin n) : ord w k ≠ d := fun e => hd (e ▸ ord_mem w k)
  intro k k' e
  by_cases h1 : k = k₁
  · subst h1
    rw [replaceTwo_first] at e
    by_cases h1' : k' = k
    · exact h1'.symm
    · by_cases h2' : k' = k₂
      · subst h2'
        rw [replaceTwo_second w hk] at e
        exact absurd e hcd
      · rw [replaceTwo_other w h1' h2'] at e
        exact absurd e.symm (hc' k')
  · by_cases h2 : k = k₂
    · subst h2
      rw [replaceTwo_second w hk] at e
      by_cases h1' : k' = k₁
      · subst h1'
        rw [replaceTwo_first] at e
        exact absurd e.symm hcd
      · by_cases h2' : k' = k
        · exact h2'.symm
        · rw [replaceTwo_other w h1' h2'] at e
          exact absurd e.symm (hd' k')
    · rw [replaceTwo_other w h1 h2] at e
      by_cases h1' : k' = k₁
      · subst h1'
        rw [replaceTwo_first] at e
        exact absurd e (hc' k)
      · by_cases h2' : k' = k₂
        · subst h2'
          rw [replaceTwo_second w hk] at e
          exact absurd e (hd' k)
        · rw [replaceTwo_other w h1' h2'] at e
          exact (ord w).injective e

lemma element_fin (p : Pairing n) (a b c d : Fin (2*n)) :
    element p a b c d = ∑ j : Fin (2*n-1), minor (2*n+1) (number p a) (number p b) (j.val+1) *
      minor (2*n+1) (number p c) (number p d) (j.val+1) := by
  unfold element
  rw [sum_Ico_eq_sum_range, Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [add_comm 1 j.val]

lemma minor_orbital (p : Pairing n) (a b : Fin (2*n)) (j : Fin (2*n-1)) :
    orbital p a (left j) * orbital p b (right j) - orbital p a (right j) * orbital p b (left j) =
      minor (2*n+1) (number p a) (number p b) (j.val+1) := rfl

/-- **Two modes replaced in place.** No sign appears. -/
theorem wall_replaceTwo (p : Pairing n) (w : Word n) {k₁ k₂ : Fin n} (hk : k₁ ≠ k₂)
    {c d : Fin (2*n)} (hc : c ∉ w.val) (hd : d ∉ w.val) :
    ∑ s : Word n, tupleDet p (ord w) s * (domainWallCount s : ℝ) *
        tupleDet p (replaceTwo w k₁ k₂ c d) s =
      -2 * element p (ord w k₁) (ord w k₂) c d := by
  rw [wall_gram]
  have hind (k l : Fin n) :
      (ord w k = replaceTwo w k₁ k₂ c d l) ↔ (k = l ∧ k ≠ k₁ ∧ k ≠ k₂) := by
    constructor
    · intro e
      by_cases h1 : l = k₁
      · subst h1
        rw [replaceTwo_first] at e
        exact absurd (e ▸ ord_mem w k) hc
      · by_cases h2 : l = k₂
        · subst h2
          rw [replaceTwo_second w hk] at e
          exact absurd (e ▸ ord_mem w k) hd
        · rw [replaceTwo_other w h1 h2] at e
          have hkl := (ord w).injective e
          exact ⟨hkl, hkl ▸ h1, hkl ▸ h2⟩
    · rintro ⟨rfl, h1, h2⟩
      rw [replaceTwo_other w h1 h2]
  have h1 (x : Fin (2*n)) : (bondOne p (ord w) (replaceTwo w k₁ k₂ c d) x).det = 0 :=
    bondOne_det_zero p _ _ x {k₁, k₂} (by rw [card_pair hk]; norm_num) (by
      intro k hk' l e
      have h := (hind k l).mp e
      rcases mem_insert.mp hk' with h' | h'
      · exact h.2.1 h'
      · exact h.2.2 (mem_singleton.mp h'))
  have h2 (x x' : Fin (2*n)) : (bondTwo p (ord w) (replaceTwo w k₁ k₂ c d) x x').det =
      (orbital p (ord w k₁) x * orbital p (ord w k₂) x' -
        orbital p (ord w k₁) x' * orbital p (ord w k₂) x) *
      (orbital p c x * orbital p d x' - orbital p c x' * orbital p d x) := by
    have h := det_two_zero hk (fun k => orbital p (ord w k) x)
      (fun l => orbital p (replaceTwo w k₁ k₂ c d l) x)
      (fun k => orbital p (ord w k) x')
      (fun l => orbital p (replaceTwo w k₁ k₂ c d l) x')
    simp only [replaceTwo_first, replaceTwo_second w hk] at h
    rw [← h]
    refine congrArg Matrix.det ?_
    ext k l
    simp only [bondTwo, Matrix.of_apply, hind]
  simp_rw [h1, h2, minor_orbital]
  rw [element_fin, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-! ### Rearrangements -/

/-- An injective enumeration of the modes of `v` is the increasing one up to a permutation. -/
lemma exists_perm_ord (v : Word n) (β : Fin n → Fin (2*n)) (hβ : Function.Injective β)
    (hmem : ∀ k, β k ∈ v.val) : ∃ σ : Equiv.Perm (Fin n), ∀ k, ord v (σ k) = β k := by
  choose f hf using fun k => exists_ord (hmem k)
  have hinj : Function.Injective f := fun k k' e => hβ (by rw [← hf k, ← hf k', e])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

lemma tupleDet_perm (p : Pairing n) (v : Word n) (β : Fin n → Fin (2*n))
    (σ : Equiv.Perm (Fin n)) (h : ∀ k, ord v (σ k) = β k) (s : Word n) :
    tupleDet p β s = ((Equiv.Perm.sign σ : ℤ) : ℝ) * tupleDet p (ord v) s := by
  unfold tupleDet
  have e : (orbital p).submatrix β (ord s) =
      ((orbital p).submatrix (ord v) (ord s)).submatrix σ id := by
    ext k l
    simp [h]
  rw [e, Matrix.det_permute]

/-- The wall element against the increasing enumeration of `v`, from any other enumeration. -/
lemma wall_perm (p : Pairing n) (w v : Word n) (β : Fin n → Fin (2*n))
    (σ : Equiv.Perm (Fin n)) (h : ∀ k, ord v (σ k) = β k) :
    ∑ s : Word n, tupleDet p (ord w) s * (domainWallCount s : ℝ) * tupleDet p (ord v) s =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ s : Word n, tupleDet p (ord w) s * (domainWallCount s : ℝ) * tupleDet p β s := by
  have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [tupleDet_perm p v β σ h s]
  linear_combination
    (-(tupleDet p (ord w) s * (domainWallCount s : ℝ) * tupleDet p (ord v) s)) * hsq

end XXZ.Step36
