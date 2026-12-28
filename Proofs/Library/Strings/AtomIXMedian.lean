import AnnalsGibbs.MedianBound

/-! The median mass from the second moment of two independent words.
Only the lower tail needs to be truncated. The comparison of each
remaining count with the median count is supplied separately. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Bethe Finset Product Step61.Site.Fusion.Spin.Pass
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n m : ℕ} {p : Bits n → ℝ} {C W : ℝ}

/-- The lower half of the distribution within L consecutive counts of m. -/
def medianWindow (p : Bits n → ℝ) (m L : ℕ) (x : Bits n) :=
  if numberDown x ≤ m ∧ m - numberDown x < L then p x else 0

theorem medianWindow_sum (p : Bits n → ℝ) (m L : ℕ) :
    (∑ x, medianWindow p m L x) =
      ∑ a ∈ Icc (m+1-L) m, ∑ x, atCount p a x := by
  rw [sum_comm (s:=Icc (m+1-L) m)]
  refine sum_congr rfl fun x _ => ?_
  have e : (numberDown x ≤ m ∧ m - numberDown x < L) ↔
      (m+1-L ≤ numberDown x ∧ numberDown x ≤ m) := by omega
  simp [medianWindow,atCount,e]

theorem medianWindow_upper (hp : ∀ x, 0 ≤ p x) (hc : 0 < C)
    (ha : ∀ a ≤ m, (∑ x, atCount p a x) * (∑ y, above p m y) ≤ C * ∑ x, atCount p m x)
    (L : ℕ) :
    (∑ x, medianWindow p m L x) * (∑ y, above p m y) ≤
      (L:ℝ) * (C * ∑ x, atCount p m x) := by
  have hn : 0 ≤ ∑ x, atCount p m x := by
    exact sum_nonneg fun x _ => by unfold atCount;split <;> simp [hp]
  rw [medianWindow_sum,sum_mul]
  refine (sum_le_sum (s:=Icc (m+1-L) m)
    (fun a h => ha a (mem_Icc.mp h).2)).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show m+1-(m+1-L) ≤ L by omega))
    (mul_nonneg hc.le hn)

theorem pair_charge (hp : ∀ x, 0 ≤ p x) (m L : ℕ) (x y : Bits n) :
    (L:ℝ)^2 * (below p m x * above p m y) ≤
      p x * p y * ((numberDown x:ℝ) - numberDown y)^2 +
      (L:ℝ)^2 * (medianWindow p m L x * above p m y) := by
  have hp' := mul_nonneg (hp x) (hp y)
  have he := mul_nonneg hp' (sq_nonneg ((numberDown x:ℝ) - numberDown y))
  by_cases hx : numberDown x ≤ m
  · by_cases hy : m ≤ numberDown y
    · by_cases h : m-numberDown x < L
      · simp only [medianWindow,below,above,hx,hy,h,and_self,ite_true]
        exact le_add_of_nonneg_left he
      have hd : (L:ℝ) ≤ numberDown y - (numberDown x:ℝ) := by
        rw [le_sub_iff_add_le]
        exact_mod_cast (show L + numberDown x ≤ numberDown y by omega)
      have hs := pow_le_pow_left₀ (Nat.cast_nonneg L) hd 2
      rw [←neg_sub ((numberDown x:ℝ)) (numberDown y:ℝ),neg_sq] at hs
      simp only [below,above,medianWindow,hx,hy,h,and_false,ite_false,ite_true,
        zero_mul,mul_zero,add_zero]
      rw [mul_comm ((L:ℝ)^2)]
      exact mul_le_mul_of_nonneg_left hs hp'
    simpa [below,above,hy] using he
  simpa [below,medianWindow,hx] using he

theorem pair_window (hp : ∀ x, 0 ≤ p x) (m L : ℕ) :
    (L:ℝ)^2 * ((∑ x, below p m x) * ∑ y, above p m y) ≤
      (∑ x, ∑ y, p x * p y * ((numberDown x : ℝ) - numberDown y)^2) +
      (L:ℝ)^2 * ((∑ x, medianWindow p m L x) * ∑ y, above p m y) := by
  have e := sum_le_sum (s:=univ) fun x _ =>
    sum_le_sum (s:=univ) fun y _ => pair_charge hp m L x y
  simp only [sum_add_distrib,←mul_sum,←sum_mul] at e
  exact e

theorem half_cross (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hm : (∑ x, below p m x) = ∑ x, above p m x) :
    1/4 ≤ (∑ x, below p m x) * (∑ y, above p m y) := by
  have h : 1 ≤ (∑ x, below p m x) + ∑ x, above p m x := by
    rw [←hs,←sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    unfold below above
    split_ifs <;> linarith [hp x]
  rw [hm] at h ⊢
  nlinarith only [h]

/-- The integer width L=⌊4W⌋+1 satisfies 4W<L even at W=0. -/
theorem window_lower (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hm : (∑ x, below p m x) = ∑ x, above p m x)
    (hw : 0 ≤ W)
    (hv : (∑ x, ∑ y, p x * p y * ((numberDown x : ℝ) - numberDown y)^2) ≤ W^2)
    {L : ℕ} (hl : 4*W < (L:ℝ)) :
    1/8 ≤ (∑ x, medianWindow p m L x) * ∑ y, above p m y := by
  have hL : 0 < (L:ℝ) := lt_of_le_of_lt (by positivity) hl
  have h₁ := mul_le_mul_of_nonneg_left (half_cross hp hs hm) (sq_nonneg (L:ℝ))
  have h₂ := pow_le_pow_left₀ (by positivity) hl.le 2
  apply le_of_mul_le_mul_left _ (pow_pos hL 2)
  linarith only [h₁,h₂,hv,pair_window hp m L,sq_nonneg (L:ℝ)]

theorem atom_pair_variance (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hc : 0 < C)
    (hm : (∑ x, below p m x) = ∑ x, above p m x)
    (ha : ∀ a ≤ m, (∑ x, atCount p a x) * (∑ y, above p m y) ≤ C * ∑ x, atCount p m x)
    (hw : 0 ≤ W)
    (hv : (∑ x, ∑ y, p x * p y * ((numberDown x : ℝ) - numberDown y)^2) ≤ W^2) :
    1 ≤ 100 * C * (1+W) * (∑ x, atCount p m x) := by
  let L := ⌊4*W⌋₊ + 1
  have hl : 4*W < (L:ℝ) := by simpa only [L,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (4*W)
  have hu : 8*(L:ℝ) ≤ 100*(1+W) := by
    simp only [L,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ 4*W by positivity),hw]
  have h := (window_lower hp hs hm hw hv hl).trans (medianWindow_upper hp hc ha L)
  have hn : 0 ≤ ∑ x, atCount p m x := by
    exact sum_nonneg fun x _ => by unfold atCount;split <;> simp [hp]
  have hi := mul_le_mul_of_nonneg_right hu (mul_nonneg hc.le hn)
  linarith only [h,hi]

#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.medianWindow_sum
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.medianWindow_upper
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.pair_charge
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.pair_window
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.half_cross
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.window_lower
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.atom_pair_variance
end XXZ.AnnalsGibbs.Gibbs.Bond
end
