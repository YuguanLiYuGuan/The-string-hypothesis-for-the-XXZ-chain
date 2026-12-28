import XXZ.PhaseThreeLinkDegree

/-! Step 61 rank, §§2–4. If the complete coefficient matrix at distinct
nodes has nonzero determinant, lower-displacement terms can be changed
freely when total degrees agree. Only columns inside the window have to
be matched to the actual transfer operators at X = 1. -/

noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

/-- Equal total degrees force equality row by row in every contributing
permutation. This compares the determinants before and after changing
all entries strictly below the assigned degree of their column. -/
theorem det_equal_of_degrees {ι : Type} [Fintype ι] [DecidableEq ι]
    (r d : ι → ℕ) (h : ∑ i, d i = ∑ i, r i) (A B : Matrix ι ι ℝ)
    (hz : ∀ i j, d j < r i → A i j = 0)
    (he : ∀ i j, d j ≤ r i → B i j = A i j) : B.det = A.det := by
  rw [det_apply, det_apply]
  refine sum_congr rfl fun σ _ => ?_
  by_cases bad : ∃ i, d i < r (σ i)
  · obtain ⟨i, hi⟩ := bad
    have hA : ∏ j, A (σ j) j = 0 := prod_eq_zero (mem_univ i) (hz _ _ hi)
    have hB : ∏ j, B (σ j) j = 0 :=
      prod_eq_zero (mem_univ i) ((he _ _ hi.le).trans (hz _ _ hi))
    rw [hA, hB]
  · push Not at bad
    have hall (i : ι) : d i ≤ r (σ i) := by
      by_contra! hi
      have ht : ∑ j, r (σ j) < ∑ j, d j :=
        sum_lt_sum (fun j _ => bad j) ⟨i, mem_univ _, hi⟩
      rw [Equiv.sum_comp σ r, h] at ht
      exact lt_irrefl _ ht
    rw [prod_congr rfl (fun j _ => he _ _ (hall j))]

/-- The columns indexed by I may be changed independently. Keep all
other columns from the original square matrix to certify independence. -/
theorem independent_changed_columns {ι I : Type} [Fintype ι] [DecidableEq ι]
    (r d : ι → ℕ) (h : ∑ i, d i = ∑ i, r i)
    (A : Matrix ι ι ℝ) (ha : A.det ≠ 0) (hz : ∀ i j, d j < r i → A i j = 0)
    (u : I ↪ ι) (v : I → ι → ℝ)
    (he : ∀ i j, d (u j) ≤ r i → v j i = A i (u j)) :
    LinearIndependent ℝ v := by
  classical
  let B : Matrix ι ι ℝ := Matrix.of fun i j =>
    if hj : ∃ q, u q = j then v hj.choose i else A i j
  have hb (i j : ι) (hij : d j ≤ r i) : B i j = A i j := by
    change (if hj : ∃ q, u q = j then v hj.choose i else A i j) = _
    split
    · next hj =>
      have hu := hj.choose_spec
      exact (he i hj.choose (by rwa [hu])).trans (by rw [hu])
    · rfl
  have hm : B.col ∘ u = v := by
    funext j i
    change (if hj : ∃ q, u q = u j then v hj.choose i else A i (u j)) = _
    split
    · next hj => rw [u.injective hj.choose_spec]
    · next hj => exact (hj ⟨j, rfl⟩).elim
  have hne : B.det ≠ 0 := by rw [det_equal_of_degrees r d h A B hz hb]; exact ha
  rw [← hm]
  exact (linearIndependent_cols_of_det_ne_zero hne).comp u u.injective

variable {n : ℕ}

/-- Reduce the actual rank in (2) of step61_fixed.md to the square
distinct-node matrix of §3 of step61_rank.md and matching its highest
terms. The mean degrees are needed only within each group of fixed b. -/
theorem OriginalRank.of_degree (hn : 2 ≤ n) {p : Pairing n}
    {d : Word n → ℕ} (hd : GroupDegrees p d)
    (A : Mat n) (ha : A.det ≠ 0) (hz : ∀ i j, d j < posSum i → A i j = 0)
    (u : WindowColumn n Nat.centralBinom ↪ Word n)
    (w : WindowWords n) (T : WindowGroup n → Mat n)
    (he : ∀ s j, d (u j) ≤ posSum s → T j.1 s (w j.1.1 j.2) = A s (u j)) :
    OriginalRank w T := by
  refine independent_changed_columns posSum d (hd.total hn) A ha hz u
    (fun j => T j.1 *ᵥ Pi.single (w j.1.1 j.2) 1) ?_
  intro s j hj
  rw [mulVec_single_one]
  exact he s j hj

end XXZ.Step61.Fixed
