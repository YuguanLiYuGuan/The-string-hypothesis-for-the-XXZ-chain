import InsPlace
import StringsIX.VarIXTranslate

/-! The order false keeps the original order of the sites. The first
site in the insertion has index p+1, and the next d spins form the
matrix indices. The two identity matrices enforce agreement on every
exterior site. -/
noncomputable section
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs Gibbs.Centered

variable {d p t : ℕ}

private theorem spins_eq_last_first (x : Bits (p+1+d+t)) :
    spins d x p = last false (p+1) d (first false (p+1+d) t x) := by
  funext i
  rw [spins, extend, dite_eq_left (show p+1+i.val < p+1+d+t by omega)]
  rfl

private theorem agreement_iff (x y : Bits (p+1+d+t)) :
    (∀ j : Fin (p+1+d+t), j.val ≤ p ∨ p+d < j.val → x j = y j) ↔
      first false (p+1) d (first false (p+1+d) t y) =
        first false (p+1) d (first false (p+1+d) t x) ∧
      last false (p+1+d) t y = last false (p+1+d) t x := by
  constructor
  · intro h
    constructor
    · funext i
      exact (h ((i.castAdd d).castAdd t) (Or.inl (show i.val ≤ p by omega))).symm
    · funext i
      exact (h (i.natAdd (p+1+d)) (Or.inr (by simp only [Fin.val_natAdd]; omega))).symm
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

theorem placed_insertAt (p t : ℕ) (X : Physical d) :
    placed (p+1+d+t) p X = insertAt false (p+1) t X := by
  ext y x
  simp only [placed, insertAt, Product.join, Matrix.of_apply, Matrix.one_apply,
    spins_eq_last_first, agreement_iff]
  split_ifs <;> simp_all

theorem conserving_iff (X : Physical d) :
    conserving X ↔ ∀ i j, X i j ≠ 0 → Bethe.numberDown i = Bethe.numberDown j := by
  have he (x : Bits d) :
      (∑ i, if x i then (1:ℤ) else 0) = (Bethe.numberDown x : ℤ) := by
    simp [Bethe.numberDown]
  simp only [conserving, he, Int.natCast_inj]
  exact ⟨fun h i j hij => (h i j hij).symm, fun h i j hij => (h i j hij).symm⟩

private theorem placed_cast {n : ℕ} (e : p+1+d+t = n) (X : Physical d) :
    placed n p X = (e ▸ insertAt false (p+1) t X) := by
  subst n
  exact placed_insertAt p t X

theorem placed_translate (n k p : ℕ) (h : p+1+k < n) (X : (k : ℕ) → Physical (k+1)) :
    placed n p (X k) = translates false X n k ⟨p+1, by omega⟩ := by
  let i : Fin (n-k) := ⟨p+1, by omega⟩
  exact placed_cast (p := p) (t := n-(p+1+k+1)) (insert_length false i) (X k)

#print axioms placed_insertAt
#print axioms conserving_iff
#print axioms placed_translate
end XXZ.AnnalsGibbs.Original.Insertion
end
