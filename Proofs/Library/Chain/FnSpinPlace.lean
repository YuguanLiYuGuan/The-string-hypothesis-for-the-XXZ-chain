import InsPlaceState

/-! Zero-based placement, including a block beginning at the first site.
The entrywise formulas adapt InsPlacePair and InsPlaceState. -/
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass Gibbs Gibbs.Centered

variable {L d e p u t : ℕ}

def part (d : ℕ) {L : ℕ} (x : Bits L) (p : ℕ) : Bits d :=
  fun i => extend x (p+i.val)

def place (L p : ℕ) (X : Physical d) : Physical L :=
  Matrix.of fun y x =>
    if ∀ j : Fin L, j.val < p ∨ p+d ≤ j.val → x j = y j then
      X (part d y p) (part d x p) else 0

theorem place_mul (X : Physical d) (Y : Physical e) (hsep : p+d ≤ u)
    (hlen : u+e ≤ L) (y x : Bits L) :
    (place L p X * place L u Y) y x =
      if ∀ j : Fin L, (j.val < p ∨ p+d ≤ j.val) ∧ (j.val < u ∨ u+e ≤ j.val) → x j = y j
      then X (part d y p) (part d x p) * Y (part e y u) (part e x u)
      else 0 := by
  let P (j : Fin L) := j.val < p ∨ p+d ≤ j.val
  let Q (j : Fin L) := j.val < u ∨ u+e ≤ j.val
  let t : Bits L := fun j => if P j then y j else x j
  have ht (j : Fin L) (h : P j) : t j = y j := ite_eq_left h
  have he : (∀ j, Q j → x j = t j) ↔ ∀ j, P j ∧ Q j → x j = y j := by
    constructor
    · exact fun h j hj => (h j hj.2).trans (ht j hj.1)
    · intro h j hj
      by_cases hp : P j
      · exact (h j ⟨hp,hj⟩).trans (ht j hp).symm
      · exact (ite_eq_right hp).symm
  have hx : part d t p = part d x p := by
    funext j
    have hj : p+j.val < L := by omega
    simp only [part,extend,dite_eq_left hj]
    exact ite_eq_right (show ¬ P ⟨p+j.val,hj⟩ by unfold P; dsimp; omega)
  have hy : part e t u = part e y u := by
    funext j
    have hj : u+j.val < L := by omega
    simp only [part,extend,dite_eq_left hj]
    exact ht _ (Or.inr (by dsimp; omega))
  rw [Matrix.mul_apply,Finset.sum_eq_single t]
  · simp only [place,Matrix.of_apply]
    rw [ite_eq_left ht,hx,hy]
    by_cases hq : ∀ j, Q j → x j = t j
    · rw [ite_eq_left hq,ite_eq_left (he.mp hq)]
    · rw [ite_eq_right hq,ite_eq_right (mt he.mpr hq),mul_zero]
  · intro w _ hn
    simp only [place,Matrix.of_apply]
    by_cases hp : ∀ j, P j → w j = y j
    · by_cases hq : ∀ j, Q j → x j = w j
      · apply (hn _).elim
        funext j
        by_cases hj : P j
        · exact (hp j hj).trans (ht j hj).symm
        · have hj' : Q j := Or.inl (by unfold P at hj; omega)
          exact (hq j hj').symm.trans (ite_eq_right hj).symm
      · rw [ite_eq_right hq,mul_zero]
    · rw [ite_eq_right hp,zero_mul]
  · simp

private theorem part_eq_last_first (x : Bits (p+d+t)) :
    part d x p = last false p d (first false (p+d) t x) := by
  funext i
  rw [part, extend, dite_eq_left (show p+i.val < p+d+t by omega)]
  rfl

private theorem agreement_iff (x y : Bits (p+d+t)) :
    (∀ j : Fin (p+d+t), j.val < p ∨ p+d ≤ j.val → x j = y j) ↔
      first false p d (first false (p+d) t y) =
        first false p d (first false (p+d) t x) ∧
      last false (p+d) t y = last false (p+d) t x := by
  constructor
  · intro h
    constructor
    · funext i
      exact (h ((i.castAdd d).castAdd t) (Or.inl (show i.val < p by omega))).symm
    · funext i
      exact (h (i.natAdd (p+d)) (Or.inr (by simp only [Fin.val_natAdd]; omega))).symm
  · rintro ⟨hl, hr⟩ j
    induction j using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left k => exact fun _ => (congrFun hl k).symm
      | right k =>
        intro h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h
        omega
    | right i => exact fun _ => (congrFun hr i).symm

theorem place_insertAt (p t : ℕ) (X : Physical d) :
    place (p+d+t) p X = insertAt false p t X := by
  ext y x
  simp only [place, insertAt, Product.join, Matrix.of_apply, Matrix.one_apply,
    part_eq_last_first, agreement_iff]
  split_ifs <;> simp_all

theorem place_one (L p d : ℕ) (h : p+d ≤ L) : place L p (1 : Physical d) = 1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [place_insertAt, insertAt, join_one, join_one]

theorem place_cast {n : ℕ} (e : p+d+t = n) (X : Physical d) :
    place n p X = (e ▸ insertAt false p t X) := by
  subst n
  exact place_insertAt p t X

theorem place_translate (n k p : ℕ) (h : p+k < n) (X : (k : ℕ) → Physical (k+1)) :
    place n p (X k) = translates false X n k ⟨p, by omega⟩ := by
  let i : Fin (n-k) := ⟨p, by omega⟩
  exact place_cast (p := p) (t := n-(p+k+1)) (insert_length false i) (X k)

end XXZ.AnnalsGibbs.Original.Insertion.Ends
end
