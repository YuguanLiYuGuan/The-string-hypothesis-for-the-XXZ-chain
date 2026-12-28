import XXZ.PhaseFourGAngleGapTrace

/-! Step 70, step70_det.md §§5.1–5.2. Charge the omitted roots one
at a time after summing the gap equations. A single uniform bound
per omitted root controls all strings, without an extra factor of
the largest string length. -/
noncomputable section
open Real Set Filter
open scoped ComplexConjugate
namespace XXZ.Step70.Angles.Gaps

variable {ι κ : Type*} {I : Finset ι} {J : Finset κ} {n C K δ : ℝ}

theorem omittedCost_sum (f : κ → ℕ → ℝ) (u : ℕ) (J : Finset κ) (hn : 0 < n) :
    omittedCost u (fun k => (∑ j ∈ J, f j k)/n) ≤
      (∑ j ∈ J, omittedCost u (f j))/n := by
  have hb (k : ℕ) : |(∑ j ∈ J, f j k)/n| ≤ (∑ j ∈ J, |f j k|)/n := by
    rw [abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn.le
  unfold omittedCost
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s:=Finset.range u) (fun k _ => hb (k+1))) (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (add_le_add (hb 0) (hb 1)) (Nat.cast_nonneg u))).trans_eq ?_
  rw [← Finset.sum_div, Finset.sum_comm (s:=Finset.range u),
    Finset.sum_add_distrib (s:=J),← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib]
  ring

theorem omittedCost_budget (u : ι → ℕ) (f : κ → ι → ℕ → ℝ) (hn : 0 < n)
    (hb : ∀ j ∈ J, (∑ i ∈ I, omittedCost (u i) (f j i)) ≤ C*n) :
    (∑ i ∈ I, omittedCost (u i) (fun k => (∑ j ∈ J, f j i k)/n)) ≤ C*J.card := by
  refine (Finset.sum_le_sum fun i _ => omittedCost_sum (fun j => f j i) (u i) J hn).trans ?_
  rw [← Finset.sum_div,Finset.sum_comm,div_le_iff₀ hn]
  refine (Finset.sum_le_sum hb).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

def rowMain (r : DetRow) (α x : ℝ) (U : ℂ → ℝ) :=
  (∑ i ∈ Finset.range r.len, shifted U x (π*α) (r.member α i)) +
    r.len * Lambda U x (π*α) (r.endpoint α)

def rowObserved (r : DetRow) (α x : ℝ) (U : ℂ → ℝ) (g : ℕ → ℝ) :=
  ∑ i ∈ Finset.range r.len, (g i + original U x (π*α) (r.member α i))

theorem finite_window (R : ι → DetRow) (x : ι → ℝ) (α : ℝ) (U : ℂ → ℝ)
    (g : ι → ℕ → ℝ) (f : κ → ι → ℕ → ℝ)
    (hn : 0 < n) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hU : ∀ z, U (conj z) = U z)
    (hr : ∀ i ∈ I, ∃ m : ℤ, (R i).phase = π*m)
    (hx : ∀ i ∈ I, 0 < x i) (hsize : ∀ i ∈ I, ((R i).len:ℝ) ≤ K)
    (ht : (∑ i ∈ I, ((R i).len:ℝ)) ≤ n)
    (hb : ∀ j ∈ J, (∑ i ∈ I, omittedCost (R i).len (f j i)) ≤ C*n)
    (hg : ∀ i ∈ I, Balance (R i).len (g i) (nodeLog (R i) α (x i))
      (nodePotential U (R i) α (x i)) (fun k => (∑ j ∈ J, f j i k)/n) δ) :
    |(∑ i ∈ I, rowObserved (R i) α (x i) U (g i))/n -
      (∑ i ∈ I, rowMain (R i) α (x i) U)/n| ≤ C*(J.card/n) + K*δ := by
  let v i := rowObserved (R i) α (x i) U (g i) - rowMain (R i) α (x i) U
  let B i k := (∑ j ∈ J, f j i k)/n
  have h (i : ι) (hi : i ∈ I) :
      |v i| ≤ omittedCost (R i).len (B i) + K*δ*((R i).len:ℝ) := by
    obtain ⟨m,hm⟩ := hr i hi
    refine (string_comparison hm hU (hx i hi) hδ (hg i hi)).trans ?_
    have he := mul_le_mul_of_nonneg_right (hsize i hi)
      (show 0 ≤ δ*((R i).len:ℝ) by positivity)
    unfold B
    linarith
  have hu := (Finset.abs_sum_le_sum_abs v I).trans (Finset.sum_le_sum h)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hu
  have he : (∑ i ∈ I, omittedCost (R i).len (B i)) ≤ C*J.card :=
    omittedCost_budget (fun i => (R i).len) f hn hb
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  exact (hu.trans (add_le_add he (mul_le_mul_of_nonneg_left ht (mul_nonneg hK hδ)))).trans_eq
    (by field_simp)

end XXZ.Step70.Angles.Gaps

end
