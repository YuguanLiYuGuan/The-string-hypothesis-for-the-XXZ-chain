import XXZ.PhaseThreeUniformNorm
import XXZ.PhaseThreeLocalChain

/-! Simultaneous selection at at most n²+1 sampling points. The factor
is already included in the loss proved in PhaseThreeIntegerLoss. -/

noncomputable section
open Matrix Finset Filter Real
namespace XXZ.Step61.Fixed.Uniform
open Step33 Step34 Step37

variable {n : ℕ}

abbrev Nodes (n : ℕ) := Fin (2*m n + 1)

abbrev Bad (n : ℕ) (t : ℝ) :=
  {j // 1 < |levels n (scale n*t) (1/(2*t)) j|}

abbrev Rows (n : ℕ) (y : Nodes n → ℝ) := Σ i, Bad n (y i)

theorem bad_card :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1 → t ≠ 0 →
      (Fintype.card (Bad n t) : ℝ) ≤ exp ((log 2 / 2 - 0.001) * n) := by
  filter_upwards [eventually_middle_weight,eventually_gt_atTop 0,eventually_rank_le]
    with n hd hn hrank
  intro t ht nz
  obtain ⟨τ,iτ,q,hτ,hq,hw⟩ := hd
  apply hrank _ (fun j => blockBound n (q j)) q hτ hq (fun _ => le_rfl)
  apply le_trans (count hn ht nz)
  apply le_trans (mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ 2 * Real.exp (-β * v n)))
  rw [Finset.mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => by unfold blockBound; ring)

theorem nodes_card (n : ℕ) : 2*(m n:ℝ) + 1 ≤ (n:ℝ)^2 + 1 := by
  have hm : (m n:ℝ) ≤ η^2 * (n:ℝ)^2 := Nat.floor_le (by positivity)
  unfold η at hm
  linarith [sq_nonneg (n:ℝ)]

theorem total_card :
    ∀ᶠ n : ℕ in atTop, ∀ y : Nodes n → ℝ, (∀ i, |y i| ≤ 1) → (∀ i, y i ≠ 0) →
      (Fintype.card (Rows n y) : ℝ) ≤ ((n:ℝ)^2 + 1) * exp ((log 2 / 2 - 0.001) * n) := by
  filter_upwards [bad_card] with n h
  intro y hy hn
  change (Fintype.card (Σ i, Bad n (y i)) : ℝ) ≤ _
  rw [Fintype.card_sigma,Nat.cast_sum]
  apply le_trans (sum_le_sum (s := univ) fun i _ => h (y i) (hy i) (hn i))
  rw [sum_const,card_univ,nsmul_eq_mul]
  change (Fintype.card (Fin (2*m n + 1)) : ℝ) * _ ≤ _
  rw [Fintype.card_fin]
  push_cast
  exact mul_le_mul_of_nonneg_right (nodes_card n) (exp_pos _).le

variable {ι : Type}

def atColumns (w : ι ↪ Word n) (hw : ∀ i, initial (w i)) (t : ℝ) : Matrix (Kept n) ι ℝ :=
  (transform n (scale n*t) (1/(2*t))).submatrix id (selected w hw)

theorem columns_orthogonal [DecidableEq ι] (w : ι ↪ Word n) (hw : ∀ i, initial (w i))
    (t : ℝ) : (atColumns w hw t)ᵀ * atColumns w hw t = 1 := by
  ext i j
  have h := congrArg (fun M : Matrix (Kept n) (Kept n) ℝ => M (selected w hw i) (selected w hw j))
    (transform_orthogonal n (scale n*t) (1/(2*t)))
  simpa [atColumns,Matrix.mul_apply,Matrix.one_apply] using h

def projections (w : ι ↪ Word n) (hw : ∀ i, initial (w i)) (y : Nodes n → ℝ) :
    Rows n y → ι → ℝ :=
  fun r => badRows (atColumns w hw (y r.1)) (levels n (scale n*y r.1) (1/(2*y r.1))) r.2

theorem projections_le (w : ι ↪ Word n) (hw : ∀ i, initial (w i)) (y : Nodes n → ℝ)
    (r : Rows n y) (i : ι) : |projections w hw y r i| ≤ 1 := by
  classical
  exact badRows_le _ (columns_orthogonal w hw (y r.1)) _ r.2 i

variable [Fintype ι]

theorem combination_coeff (w : ι ↪ Word n) (hw : ∀ i, initial (w i)) (z : ι → ℤ)
    (t : ℝ) (j : Kept n) :
    coefficient (transform n (scale n*t) (1/(2*t))) (restrictWord (combination w z)) j =
      coefficient (atColumns w hw t) (realVector z) j := by
  unfold coefficient restrictWord combination
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (selected w hw i)]
  · rw [ite_eq_left (show w i = (selected w hw i).val from rfl)]
    simp only [atColumns, Matrix.submatrix_apply, id_eq]
  · intro s _ hne
    have h : w i ≠ s.val := fun he => hne (Subtype.ext he.symm)
    simp [h]
  · simp

end XXZ.Step61.Fixed.Uniform
