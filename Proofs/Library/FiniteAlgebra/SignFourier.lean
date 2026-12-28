import XXZ.PhaseThreeSignDefs

/-! Sign separation in step61_rank.md, §3. Multiplication by a product of
signs and summation over all choices projects each row onto its specified
parity. The projection is evaluated by multilinearity of the determinant. -/

noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed.Sign
open Step37
variable {n a : ℕ}

def bit (b : Bool) : ℝ := if b then 1 else -1

def factor (m b : Bool) : ℝ := if m then bit b else 1

def character (m σ : Fin a → Bool) : ℝ := ∏ i, factor (m i) (σ i)

theorem orthogonal (m r : Fin a → Bool) :
    ∑ σ, character m σ * character r σ = if m = r then (2:ℝ)^a else 0 := by
  classical
  have h := prod_univ_sum (fun _ : Fin a => (univ : Finset Bool))
    (fun i b => factor (m i) b * factor (r i) b)
  rw [Fintype.piFinset_univ] at h
  simp only [character, ← prod_mul_distrib]
  rw [← h]
  have hf (i : Fin a) : (∑ b, factor (m i) b * factor (r i) b) =
      if m i = r i then 2 else 0 := by
    cases m i <;> cases r i <;> norm_num [factor,bit]
  simp_rw [hf]
  by_cases he : m = r
  · simp [he]
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def signMatrix (a : ℕ) : Matrix (Fin a → Bool) (Fin a → Bool) ℝ := Matrix.of character

theorem inverse_signMatrix (a : ℕ) :
    ((2:ℝ)^a)⁻¹ • signMatrix a * (signMatrix a).transpose = 1 := by
  rw [Matrix.smul_mul]
  ext m r
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    signMatrix, Matrix.of_apply, orthogonal, Matrix.one_apply]
  split <;> simp

def mask (j : Fin (a+1)) (i : Fin a) : Bool :=
  Sum.elim (fun _ => true) (fun _ => false) ((slots j).symm i)

@[simp] theorem mask_odd (j : Fin (a+1)) (i : Fin j.val) :
    mask j (slots j (.inl i)) = true := by simp [mask]

@[simp] theorem mask_even (j : Fin (a+1)) (i : Fin (a-j.val)) :
    mask j (slots j (.inr i)) = false := by simp [mask]

theorem sum_mask (j : Fin (a+1)) : (∑ i, if mask j i then 1 else 0 : ℕ) = j.val := by
  rw [← Equiv.sum_comp (slots j), Fintype.sum_sum_type]
  simp

def block (x : Fin a → ℝ) (j : Fin (a+1)) (q : Index n a) : Matrix (Fin a) (Fin a) ℝ :=
  Matrix.of fun i k => if mask j i = mask q.1 k then x i ^ degree q k else 0

private theorem parity_sum (m : Bool) (u : ℝ) (q : Index n a) (k : Fin a) :
    (∑ b, (factor m b / 2) * (bit b * u) ^ degree q k) =
      if m = mask q.1 k then u ^ degree q k else 0 := by
  obtain ⟨i,rfl⟩ := (slots q.1).surjective k
  cases i with
  | inl i =>
    rw [degree_odd, mask_odd, Fintype.sum_bool]
    cases m <;> simp [factor,bit,pow_add,pow_mul]
    ring
  | inr i =>
    rw [degree_even, mask_even, Fintype.sum_bool]
    cases m <;> simp [factor,bit,pow_mul] <;> ring

theorem block_det (x : Fin a → ℝ) (j : Fin (a+1)) (q : Index n a) :
    (block x j q).det =
      ∑ σ : Fin a → Bool, (∏ i, factor (mask j i) (σ i) / 2) *
        (Matrix.of fun i k => (bit (σ i) * x i)^degree q k).det := by
  let g : Fin a → Bool → Fin a → ℝ := fun i b k =>
    (factor (mask j i) b / 2) * (bit b * x i)^degree q k
  have h : block x j q = Matrix.of fun i => ∑ b, g i b := by
    ext i k
    simp only [block, Matrix.of_apply, Finset.sum_apply, g, parity_sum]
  rw [h]
  have he := (Matrix.detRowAlternating (n := Fin a) (R := ℝ)).toMultilinearMap.map_sum
    (α := fun _ => Bool) g
  refine he.trans (sum_congr rfl fun σ _ => ?_)
  exact Matrix.det_mul_column (fun i => factor (mask j i) (σ i) / 2)
    (Matrix.of fun i k => (bit (σ i) * x i)^degree q k)

theorem block_det_zero (x : Fin a → ℝ) (j : Fin (a+1)) (q : Index n a) (hne : q.1 ≠ j) :
    (block x j q).det = 0 := by
  rw [Matrix.det_apply']
  apply sum_eq_zero
  intro σ _
  have he : ∃ i, mask j (σ i) ≠ mask q.1 i := by
    by_contra! h
    apply hne
    apply Fin.ext
    rw [← sum_mask, ← sum_mask j, ← Equiv.sum_comp σ (fun i => if mask j i then 1 else 0)]
    exact sum_congr rfl fun i _ => by rw [h]
  obtain ⟨i,hi⟩ := he
  rw [prod_eq_zero (mem_univ i) (by simp [block,hi]), mul_zero]

end XXZ.Step61.Fixed.Sign
