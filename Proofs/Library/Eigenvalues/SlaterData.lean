import Mathlib
import XXZ.Step36SlaterWalls
import XXZ.Step36Axis

/-! Step 36, item 4c. `SlaterData (hopping n)` for `1 ≤ n`, and the weighted rate with no
hypothesis left.

The pairing is `adjacentPairing n`: the pair `i` consists of the modes `2i` and `2i+1` of
`Fin (2n)`. The matrix is `slaterMatrix (adjacentPairing n)`.

* `wall_two`: two modes differ. The modes of `v` are those of `w` with two of them replaced, in
  some order; the order costs a sign, which the statement of `RawOff.two` absorbs.
* `wall_paired_core`: a pair is moved to another pair. Both pairs are adjacent in `Fin (2n)`, so
  the replacement in place has sign `+1` (`vandermonde_pos_of_pair`).
* `slaterData`: the assembly. For `n = 0` the statement is false: the diagonal element is `0`
  while `diagonalExpectation` is `-1/2`. -/
noncomputable section
open Finset Real Filter
namespace XXZ.Step36
open Step33 Step34 Step34.Modes Step22

variable {n : ℕ}

/-! ### Two modes differ -/

theorem wall_two (p : Pairing n) (w v : Word n) (a b c d : Fin (2*n)) (hab : a ≠ b)
    (hcd : c ≠ d) (hw : w.val \ v.val = {a, b}) (hv : v.val \ w.val = {c, d}) :
    ∃ t : ℝ, ∑ s : Word n, tupleDet p (ord w) s * (domainWallCount s : ℝ) *
        tupleDet p (ord v) s = t * element p a b c d := by
  have ha : a ∈ w.val \ v.val := by rw [hw]; exact mem_insert_self _ _
  have hb : b ∈ w.val \ v.val := by rw [hw]; exact mem_insert_of_mem (mem_singleton_self _)
  have hc : c ∈ v.val \ w.val := by rw [hv]; exact mem_insert_self _ _
  have hd : d ∈ v.val \ w.val := by rw [hv]; exact mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨k₁, hk₁⟩ := exists_ord (mem_sdiff.mp ha).1
  obtain ⟨k₂, hk₂⟩ := exists_ord (mem_sdiff.mp hb).1
  have hk : k₁ ≠ k₂ := by
    intro e
    apply hab
    rw [← hk₁, ← hk₂, e]
  have hcw := (mem_sdiff.mp hc).2
  have hdw := (mem_sdiff.mp hd).2
  have hmem : ∀ k, replaceTwo w k₁ k₂ c d k ∈ v.val := by
    intro k
    by_cases h1 : k = k₁
    · rw [h1, replaceTwo_first]
      exact (mem_sdiff.mp hc).1
    · by_cases h2 : k = k₂
      · rw [h2, replaceTwo_second w hk]
        exact (mem_sdiff.mp hd).1
      · rw [replaceTwo_other w h1 h2]
        by_contra hnot
        have hin : ord w k ∈ w.val \ v.val := mem_sdiff.mpr ⟨ord_mem w k, hnot⟩
        rw [hw] at hin
        rcases mem_insert.mp hin with e | e
        · exact h1 ((ord w).injective (e.trans hk₁.symm))
        · exact h2 ((ord w).injective ((mem_singleton.mp e).trans hk₂.symm))
  obtain ⟨σ, hσ⟩ := exists_perm_ord v _ (replaceTwo_injective w hk hcw hdw hcd) hmem
  refine ⟨((Equiv.Perm.sign σ : ℤ) : ℝ) * (-2), ?_⟩
  rw [wall_perm p w v _ σ hσ, wall_replaceTwo p w hk hcw hdw, hk₁, hk₂]
  ring

/-! ### A pair moved to a pair -/

/-- Two adjacent modes `a, a+1` of `w` replaced by two adjacent modes `c, c+1`. -/
theorem wall_paired_core (p : Pairing n) (w v : Word n) {a b c d : Fin (2*n)}
    (hab : b.val = a.val + 1) (hcd : d.val = c.val + 1)
    (haw : a ∈ w.val) (hbw : b ∈ w.val) (hcw : c ∉ w.val) (hdw : d ∉ w.val)
    (hv : v.val = insert d (insert c ((w.val.erase a).erase b))) :
    ∑ s : Word n, tupleDet p (ord w) s * (domainWallCount s : ℝ) * tupleDet p (ord v) s =
      -2 * element p a b c d := by
  obtain ⟨k₁, hk₁⟩ := exists_ord haw
  obtain ⟨k₂, hk₂⟩ := exists_ord hbw
  have hlt : k₁ < k₂ := by
    apply (ord w).lt_iff_lt.mp
    rw [hk₁, hk₂]
    exact Fin.lt_def.mpr (by omega)
  have hk : k₁ ≠ k₂ := ne_of_lt hlt
  have hadj : k₂.val = k₁.val + 1 := by
    by_contra hne
    have h1 : k₁.val < k₂.val := Fin.lt_def.mp hlt
    have h2 : k₁.val + 1 < n := by
      have := k₂.isLt
      omega
    have e1 : ord w k₁ < ord w ⟨k₁.val + 1, h2⟩ :=
      (ord w).lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self _))
    have e2 : ord w ⟨k₁.val + 1, h2⟩ < ord w k₂ :=
      (ord w).lt_iff_lt.mpr (Fin.lt_def.mpr (show k₁.val + 1 < k₂.val by omega))
    rw [hk₁] at e1
    rw [hk₂] at e2
    have e1' := Fin.lt_def.mp e1
    have e2' := Fin.lt_def.mp e2
    omega
  have hcd' : c ≠ d := by
    intro e
    rw [e] at hcd
    omega
  have hmem : ∀ k, replaceTwo w k₁ k₂ c d k ∈ v.val := by
    intro k
    rw [hv]
    by_cases h1 : k = k₁
    · rw [h1, replaceTwo_first]
      exact mem_insert_of_mem (mem_insert_self _ _)
    · by_cases h2 : k = k₂
      · rw [h2, replaceTwo_second w hk]
        exact mem_insert_self _ _
      · rw [replaceTwo_other w h1 h2]
        refine mem_insert_of_mem (mem_insert_of_mem
          (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, ord_mem w k⟩⟩))
        · intro e
          exact h2 ((ord w).injective (e.trans hk₂.symm))
        · intro e
          exact h1 ((ord w).injective (e.trans hk₁.symm))
  obtain ⟨σ, hσ⟩ := exists_perm_ord v _ (replaceTwo_injective w hk hcw hdw hcd') hmem
  have hpos : 0 < ∏ i, ∏ j ∈ Ioi i, (((replaceTwo w k₁ k₂ c d j).val : ℤ) -
      ((replaceTwo w k₁ k₂ c d i).val : ℤ)) := by
    refine vandermonde_pos_of_pair (fun k => ((replaceTwo w k₁ k₂ c d k).val : ℤ)) hadj ?_ ?_ ?_
    · show ((replaceTwo w k₁ k₂ c d k₂).val : ℤ) = ((replaceTwo w k₁ k₂ c d k₁).val : ℤ) + 1
      rw [replaceTwo_first, replaceTwo_second w hk]
      omega
    · intro i j hij hi1 hi2 hj1 hj2
      show ((replaceTwo w k₁ k₂ c d i).val : ℤ) < ((replaceTwo w k₁ k₂ c d j).val : ℤ)
      rw [replaceTwo_other w hi1 hi2, replaceTwo_other w hj1 hj2]
      have h := Fin.lt_def.mp ((ord w).lt_iff_lt.mpr hij)
      omega
    · intro i hi1 hi2
      show ((replaceTwo w k₁ k₂ c d i).val : ℤ) ≠ ((replaceTwo w k₁ k₂ c d k₁).val : ℤ) ∧
        ((replaceTwo w k₁ k₂ c d i).val : ℤ) ≠ ((replaceTwo w k₁ k₂ c d k₁).val : ℤ) + 1
      rw [replaceTwo_first, replaceTwo_other w hi1 hi2]
      have hc' : (ord w i).val ≠ c.val := fun e => hcw (Fin.ext e ▸ ord_mem w i)
      have hd' : (ord w i).val ≠ d.val := fun e => hdw (Fin.ext e ▸ ord_mem w i)
      constructor <;> omega
  have hsign : Equiv.Perm.sign σ = 1 := by
    refine sign_eq_one_of_vandermonde_pos σ (fun k => ((ord v k).val : ℤ)) ?_ ?_
    · intro k k' h
      have h' := Fin.lt_def.mp ((ord v).lt_iff_lt.mpr h)
      show ((ord v k).val : ℤ) < ((ord v k').val : ℤ)
      omega
    · have e : ∀ k, ((ord v (σ k)).val : ℤ) = ((replaceTwo w k₁ k₂ c d k).val : ℤ) :=
        fun k => by rw [hσ k]
      show 0 < ∏ i, ∏ j ∈ Ioi i, (((ord v (σ j)).val : ℤ) - ((ord v (σ i)).val : ℤ))
      simp_rw [e]
      exact hpos
  rw [wall_perm p w v _ σ hσ, wall_replaceTwo p w hk hcw hdw, hsign, hk₁, hk₂]
  simp

/-! ### The adjacent pairing -/

/-- The two modes of the pair `i`: `2i` and `2i+1`. -/
def adjacentSite (n : ℕ) (i : Fin n) : Bool → Fin (2*n)
  | true => ⟨2 * i.val, by have := i.isLt; omega⟩
  | false => ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- The pairing of the modes `2i` and `2i+1`. -/
def adjacentPairing (n : ℕ) : Pairing n where
  toFun x := adjacentSite n x.1 x.2
  invFun a := (⟨a.val / 2, by have := a.isLt; omega⟩, decide (a.val % 2 = 0))
  left_inv := by
    rintro ⟨i, b⟩
    cases b
    · refine Prod.ext (Fin.ext ?_) ?_
      · show (2 * i.val + 1) / 2 = i.val
        omega
      · show decide ((2 * i.val + 1) % 2 = 0) = false
        exact decide_eq_false (by omega)
    · refine Prod.ext (Fin.ext ?_) ?_
      · show (2 * i.val) / 2 = i.val
        omega
      · show decide ((2 * i.val) % 2 = 0) = true
        exact decide_eq_true (by omega)
  right_inv := by
    intro a
    by_cases h : a.val % 2 = 0
    · have hd : decide (a.val % 2 = 0) = true := decide_eq_true h
      apply Fin.ext
      show (adjacentSite n ⟨a.val / 2, _⟩ (decide (a.val % 2 = 0))).val = a.val
      rw [hd]
      show 2 * (a.val / 2) = a.val
      omega
    · have hd : decide (a.val % 2 = 0) = false := decide_eq_false h
      apply Fin.ext
      show (adjacentSite n ⟨a.val / 2, _⟩ (decide (a.val % 2 = 0))).val = a.val
      rw [hd]
      show 2 * (a.val / 2) + 1 = a.val
      omega

lemma adjacentPairing_true (i : Fin n) : (adjacentPairing n (i, true)).val = 2 * i.val := rfl

lemma adjacentPairing_false (i : Fin n) :
    (adjacentPairing n (i, false)).val = 2 * i.val + 1 := rfl

theorem wall_paired (w v : Word n) (i j : Fin n) (hm : Moves (adjacentPairing n) w v (i, j)) :
    ∑ s : Word n, tupleDet (adjacentPairing n) (ord w) s * (domainWallCount s : ℝ) *
        tupleDet (adjacentPairing n) (ord v) s =
      -2 * element (adjacentPairing n) (adjacentPairing n (i, true)) (adjacentPairing n (i, false))
        (adjacentPairing n (j, true)) (adjacentPairing n (j, false)) :=
  wall_paired_core (adjacentPairing n) w v
    (by rw [adjacentPairing_false, adjacentPairing_true])
    (by rw [adjacentPairing_false, adjacentPairing_true])
    (hm.1 true) (hm.1 false) (hm.2.1 true) (hm.2.1 false) hm.2.2

/-! ### Assembly -/

/-- **The Slater data of the hopping matrix.** -/
theorem slaterData (n : ℕ) (hn : 1 ≤ n) : SlaterData (hopping n) := by
  refine ⟨adjacentPairing n, slaterMatrix (adjacentPairing n), slater_orthogonal _,
    slater_eigen _, ?_⟩
  refine ⟨fun w => slater_diagonal hn _ w, fun w v _ _ => ?_⟩
  exact
    { large := fun h => by
        rw [wall_element]
        exact wall_zero_of_card _ w v h
      two := fun a b c d hab hcd hw hv => by
        rw [wall_element]
        exact wall_two _ w v a b c d hab hcd hw hv
      paired := fun i j hm => by
        rw [wall_element]
        exact wall_paired w v i j hm }

/-- **The weighted rate, with no hypothesis left.** The statement is the conclusion of
`Step34.weighted_rate`, word for word. -/
theorem weighted_rate_all (n : ℕ) (hn : 1 ≤ n) :
    dimR n * (1 - 144 / lengthR n ^ (1/3:ℝ)) ≤ weightedTotal n :=
  weighted_rate_of_slater n hn (slaterData n hn)

/-- The asymptotic form, with no hypothesis left. -/
theorem weighted_eventually_all {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, dimR n * (1-ε) ≤ weightedTotal n :=
  weighted_eventually_of_slater (eventually_atTop.mpr ⟨1, fun n hn => slaterData n hn⟩) he

end XXZ.Step36
