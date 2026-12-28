import Pressure
import AnnalsGibbs.CovNumber

/-! The spin-basis matrix of the free-end exponent. Columns denote initial
configurations and rows final configurations. An occupied site is `true`.
The field is centred by L / 2, as in Gibbs.Bond.freeExponent. -/
noncomputable section
open Matrix Finset
open scoped Classical

namespace XXZ.AnnalsGibbs.Original
open XXZ.AnnalsGibbs.Gibbs.Bond XXZ.AnnalsGibbs.Product Step61.Site.Fusion.Spin.Pass

variable {L : ℕ}

def occupation (x : Bits L) (i : Fin L) : ℝ := if x i then 1 else 0

def adjacentDiffSq (x : Bits L) (i : Fin L) : ℝ :=
  if h : i.val + 1 < L then (occupation x i - occupation x ⟨i.val + 1,h⟩) ^ 2 else 0

def diagonalEnergy (b z Δ : ℝ) (x : Bits L) : ℝ :=
  z * ((∑ i, occupation x i) - (L : ℝ) / 2) - b * Δ * ∑ i, adjacentDiffSq x i

/-- In the hop from i to j the input y has a particle at i and a vacancy
at j. The output x has the two occupations interchanged. -/
def Moves (i j : Fin L) (x y : Bits L) : Prop :=
  (x i = false ∧ y i = true) ∧ (x j = true ∧ y j = false) ∧
    ∀ k, k ≠ i → k ≠ j → x k = y k

def directedHop (b : ℝ) (i j : Fin L) : Physical L :=
  b • (E L i.val false true * E L j.val true false)

def bondHopping (b : ℝ) (i : Fin L) : Physical L :=
  if h : i.val + 1 < L then
    directedHop b i ⟨i.val + 1,h⟩ + directedHop b ⟨i.val + 1,h⟩ i
  else 0

def hopping (b : ℝ) (L : ℕ) : Physical L := ∑ i : Fin L, bondHopping b i

theorem occupation_Sz (i : Fin L) :
    Sz L i.val = Matrix.diagonal fun x => (((1 / 2 : ℝ) - occupation x i : ℝ) : ℂ) := by
  ext x y
  rw [Sz, Matrix.smul_apply, Matrix.sub_apply, E_diagonal, E_diagonal, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    cases hx : x i <;> norm_num [occupation, hx, Complex.real_smul]
  · simp [h]

theorem field_entry (z : ℝ) (i : Fin L) (x y : Bits L) :
    field z L i.val x y = if x = y then ((z * (occupation x i - 1/2) : ℝ) : ℂ) else 0 := by
  rw [field, occupation_Sz, Matrix.smul_apply, Matrix.diagonal_apply, Complex.real_smul]
  split <;> push_cast <;> ring

theorem pair_entry (b Δ : ℝ) (i j : Fin L) (hij : i ≠ j) (x y : Bits L) :
    pair b Δ 0 L i.val j.val x y =
      (if x = y then ((-b * Δ * (occupation x i - occupation x j) ^ 2 : ℝ) : ℂ) else 0) +
      (directedHop b i j + directedHop b j i) x y := by
  have hji : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
  rw [Gibbs.Bond.pair, phase, Complex.ofReal_zero, zero_mul, Complex.exp_zero, star_one,
    one_smul, one_smul, occupation_Sz, occupation_Sz, Matrix.diagonal_mul_diagonal,
    ← (E_commute hji false true true false).eq]
  simp only [directedHop, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Complex.real_smul]
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    cases hi : x i <;> cases hj : x j <;>
      norm_num [occupation, hi, hj] <;> ring
  · simp only [ite_eq_right h]
    ring

theorem masked_entry (b z Δ : ℝ) (i : Fin L) (x y : Bits L) :
    masked b z Δ L 0 i.val x y =
      (if x = y then ((z * (occupation x i - 1/2) - b * Δ * adjacentDiffSq x i : ℝ) : ℂ)
       else 0) + bondHopping b i x y := by
  rw [masked, Matrix.add_apply, field_entry]
  by_cases h : i.val + 1 < L
  · let j : Fin L := ⟨i.val + 1, h⟩
    have hij : i ≠ j := fun e => by
      have : i.val = i.val + 1 := congrArg Fin.val e
      omega
    rw [ite_eq_left (show i.val + 1 < L ∧ i.val + 1 ≠ 0 from ⟨h,Nat.succ_ne_zero _⟩)]
    change _ + pair b Δ 0 L i.val j.val x y = _
    rw [pair_entry b Δ i j hij, adjacentDiffSq, bondHopping, dite_eq_left h, dite_eq_left h]
    change _ = (if x = y then ((z * (occupation x i - 1/2) -
      b * Δ * (occupation x i - occupation x j) ^ 2 : ℝ) : ℂ) else 0) +
      (directedHop b i j + directedHop b j i) x y
    split <;> push_cast <;> ring
  · simp [h, adjacentDiffSq, bondHopping]

theorem diagonalEnergy_sum (b z Δ : ℝ) (x : Bits L) :
    diagonalEnergy b z Δ x =
      ∑ i, (z * (occupation x i - 1/2) - b * Δ * adjacentDiffSq x i) := by
  rw [diagonalEnergy, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem freeExponent_decomposition (b z Δ : ℝ) (L : ℕ) :
    freeExponent b z Δ L =
      Matrix.diagonal (fun x => (diagonalEnergy b z Δ x : ℂ)) + hopping b L := by
  ext x y
  unfold freeExponent cutExponent hopping
  rw [← Fin.sum_univ_eq_sum_range (masked b z Δ L 0), Matrix.sum_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.sum_apply]
  simp_rw [masked_entry]
  rw [Finset.sum_add_distrib]
  by_cases h : x = y
  · simp only [ite_eq_left h, diagonalEnergy_sum, Complex.ofReal_sum]
  · simp [h]

/-- A directed matrix element is b for a particle moving to a vacancy,
and vanishes for all other pairs of configurations. -/
theorem directedHop_entry (b : ℝ) {i j : Fin L} (hij : i ≠ j) (x y : Bits L) :
    directedHop b i j x y = if Moves i j x y then (b : ℂ) else 0 := by
  let A (k : Fin L) : Two :=
    if k.val = i.val then Matrix.single false true 1 else 1
  let B (k : Fin L) : Two :=
    if k.val = j.val then Matrix.single true false 1 else 1
  let f (k : Fin L) := (A k * B k) (x k) (y k)
  have hi : f i = if x i = false ∧ y i = true then 1 else 0 := by
    have hn : i.val ≠ j.val := fun e => hij (Fin.ext e)
    simp only [f, A, B, ite_eq_right hn, mul_one]
    cases x i <;> cases y i <;> simp
  have hj : f j = if x j = true ∧ y j = false then 1 else 0 := by
    have hn : j.val ≠ i.val := fun e => hij (Fin.ext e.symm)
    simp only [f, A, B, ite_eq_right hn, one_mul]
    cases x j <;> cases y j <;> simp
  have hk (k : Fin L) (hki : k ≠ i) (hkj : k ≠ j) :
      f k = if x k = y k then 1 else 0 := by
    simp only [f, A, B, ite_eq_right (show k.val ≠ i.val from fun e => hki (Fin.ext e)),
      ite_eq_right (show k.val ≠ j.val from fun e => hkj (Fin.ext e)), one_mul, Matrix.one_apply]
  rw [directedHop, Matrix.smul_apply, E, E, tensor_mul, tensor, Matrix.of_apply]
  change b • (∏ k, f k) = _
  split
  next h =>
    have hone : ∏ k, f k = 1 := by
      apply prod_eq_one
      intro k _
      by_cases e : k = i
      · subst k
        exact hi.trans (ite_eq_left h.1)
      by_cases e' : k = j
      · subst k
        exact hj.trans (ite_eq_left h.2.1)
      exact (hk k e e').trans (ite_eq_left (h.2.2 k e e'))
    rw [hone, Complex.real_smul, mul_one]
  next h =>
    suffices hz : ∏ k, f k = 0 by rw [hz, smul_zero]
    by_contra hn
    have hne (k : Fin L) : f k ≠ 0 := fun e => hn (prod_eq_zero (mem_univ k) e)
    apply h
    refine ⟨Classical.byContradiction fun hh => hne i (hi.trans (ite_eq_right hh)),
      Classical.byContradiction fun hh => hne j (hj.trans (ite_eq_right hh)), ?_⟩
    exact fun k e e' => Classical.byContradiction fun hh => hne k ((hk k e e').trans (ite_eq_right hh))

/-- The site index is the left endpoint, independent of the direction. -/
def HopAt (i : Fin L) (x y : Bits L) : Prop :=
  ∃ j : Fin L, i.val + 1 = j.val ∧ (Moves i j x y ∨ Moves j i x y)

theorem bondHopping_entry (b : ℝ) (i : Fin L) (x y : Bits L) :
    bondHopping b i x y = if HopAt i x y then (b : ℂ) else 0 := by
  by_cases h : i.val + 1 < L
  · let j : Fin L := ⟨i.val + 1,h⟩
    have hij : i ≠ j := fun e => by
      have : i.val = i.val + 1 := congrArg Fin.val e
      omega
    have iff' : HopAt i x y ↔ Moves i j x y ∨ Moves j i x y := by
      constructor
      · rintro ⟨k, hk, hxy⟩
        rwa [show j = k from Fin.ext hk]
      · exact fun hxy => ⟨j,rfl,hxy⟩
    rw [bondHopping, dite_eq_left h, Matrix.add_apply]
    change directedHop b i j x y + directedHop b j i x y = _
    rw [directedHop_entry b hij, directedHop_entry b hij.symm]
    by_cases hp : Moves i j x y
    · have hn : ¬ Moves j i x y := fun r => Bool.false_ne_true (hp.1.1.symm.trans r.2.1.1)
      simp [iff',hp,hn]
    · simp [iff',hp]
  · have hn : ¬ HopAt i x y := by
      rintro ⟨j,hj,_⟩
      exact h (hj.symm ▸ j.isLt)
    simp [bondHopping,h,hn]

theorem HopAt.unique {i j : Fin L} {x y : Bits L}
    (hi : HopAt i x y) (hj : HopAt j x y) : i = j := by
  have first (k : Fin L) (hk : HopAt k x y) : x k ≠ y k ∧ ∀ t : Fin L,
      t.val < k.val → x t = y t := by
    obtain ⟨l,hl,hkl | hlk⟩ := hk
    · refine ⟨by simp [hkl.1.1,hkl.1.2], ?_⟩
      exact fun t ht => hkl.2.2 t (by omega) (by omega)
    · refine ⟨by simp [hlk.2.1.1,hlk.2.1.2], ?_⟩
      exact fun t ht => hlk.2.2 t (by omega) (by omega)
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact ((first i hi).1 ((first j hj).2 i h)).elim
  · exact Fin.ext h
  · exact ((first j hj).1 ((first i hi).2 j h)).elim

theorem hopping_entry (b : ℝ) (x y : Bits L) :
    hopping b L x y = if ∃ i, HopAt i x y then (b : ℂ) else 0 := by
  rw [hopping, Matrix.sum_apply]
  simp_rw [bondHopping_entry]
  split
  next h =>
    obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i, ite_eq_left hi]
    · exact fun j _ hji => ite_eq_right (fun hj => hji (HopAt.unique hj hi))
    · simp
  next h =>
    exact sum_eq_zero fun j _ => ite_eq_right (fun hj => h ⟨j,hj⟩)

theorem hopping_diag (b : ℝ) (x : Bits L) : hopping b L x x = 0 := by
  rw [hopping_entry]
  apply ite_eq_right
  rintro ⟨i,j,_,h | h⟩ <;> exact Bool.false_ne_true (h.1.1.symm.trans h.1.2)

theorem moves_iff_update {i j : Fin L} (hij : i ≠ j) (x y : Bits L) :
    Moves i j x y ↔ y i = true ∧ y j = false ∧
      x = Function.update (Function.update y i false) j true := by
  constructor
  · rintro ⟨⟨hxi,hyi⟩,⟨hxj,hyj⟩,h⟩
    refine ⟨hyi,hyj,?_⟩
    funext k
    by_cases hki : k = i
    · subst k
      simp [hij,hxi]
    by_cases hkj : k = j
    · subst k
      simp [hxj]
    simp [hki,hkj,h k hki hkj]
  · rintro ⟨hyi,hyj,rfl⟩
    refine ⟨⟨by simp [hij],hyi⟩,⟨by simp,hyj⟩,?_⟩
    intro k hki hkj
    simp [hki,hkj]

/-- Each directed event subtracts one particle at the departure site
and adds one at the arrival site. -/
theorem Moves.occupation_eq {i j : Fin L} {x y : Bits L} (h : Moves i j x y) (k : Fin L) :
    occupation x k = occupation y k + (if k = j then 1 else 0) -
      (if k = i then 1 else 0) := by
  have hij : i ≠ j := by
    rintro rfl
    exact Bool.false_ne_true (h.1.1.symm.trans h.2.1.1)
  by_cases hi : k = i
  · subst k
    simp [occupation,h.1.1,h.1.2,hij]
  by_cases hj : k = j
  · subst k
    simp [occupation,h.2.1.1,h.2.1.2,hij.symm]
  simp [occupation,hi,hj,h.2.2 k hi hj]

theorem Moves.total_occupation {i j : Fin L} {x y : Bits L} (h : Moves i j x y) :
    ∑ k, occupation x k = ∑ k, occupation y k := by
  simp_rw [h.occupation_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

theorem freeExponent_entry (b z Δ : ℝ) (x y : Bits L) :
    freeExponent b z Δ L x y =
      if x = y then (diagonalEnergy b z Δ x : ℂ)
      else if ∃ i, HopAt i x y then (b : ℂ) else 0 := by
  rw [freeExponent_decomposition, Matrix.add_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    simp [hopping_diag]
  · simp [h,hopping_entry]

end XXZ.AnnalsGibbs.Original
