import AnnalsGibbs.ClaudeTBAAsgK

/-! The multiplicative requests in 745498f1, thermal/13_matching.tex:116–131.
Each i is a retained (type, interval) cell. J i is its physical integral
including the factor two on the open-chain half. The u i are lengths, or
multiplicities at one height. Uses Nat.floor_le and Nat.lt_floor_add_one
from Mathlib/Algebra/Order/Floor/Semiring. -/
noncomputable section
namespace XXZ.Annals55.Assignment
open Filter
open scoped Topology
variable {ι : Type*}

def request (L : ℕ) (δ J : ℝ) : ℕ := ⌊(1-δ) * L * J⌋₊

theorem rounding (I : Finset ι) (J : ι → ℝ) (u : ι → ℕ) (L : ℕ)
    {δ : ℝ} (hd : δ < 1) (hJ : ∀ i ∈ I, 0 ≤ J i) :
    (1-δ) * L * (∑ i ∈ I, (u i : ℝ) * J i) -
        (∑ i ∈ I, (u i : ℝ) * request L δ (J i)) ∈ Set.Icc 0 (∑ i ∈ I, (u i : ℝ)) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have aux (i : ι) (hi : i ∈ I) :
      (1-δ) * L * (u i * J i) - u i * (request L δ (J i) : ℝ) ∈ Set.Icc (0 : ℝ) ↑(u i) := by
    let x : ℝ := (1-δ) * L * J i
    have hx : 0 ≤ x := mul_nonneg (mul_nonneg (sub_nonneg.mpr hd.le) (by positivity)) (hJ i hi)
    have he : (1-δ) * L * (u i * J i) - u i * (request L δ (J i) : ℝ) =
        (u i : ℝ) * (x - (⌊x⌋₊ : ℝ)) := by unfold request x; ring
    rw [he]
    exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.floor_le hx)),
      mul_le_of_le_one_right (by positivity) (by linarith [Nat.lt_floor_add_one x])⟩
  exact ⟨Finset.sum_nonneg (fun i h => (aux i h).1),
    Finset.sum_le_sum (fun i h => (aux i h).2)⟩

theorem strict_margin (I : Finset ι) (J : ι → ℝ) (u : ι → ℕ)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) (hJ : ∀ i ∈ I, 0 ≤ J i)
    (hpos : 0 < ∑ i ∈ I, (u i : ℝ) * J i) (L : ℕ) (hL : 0 < L) :
    (∑ i ∈ I, (u i : ℝ) * request L δ (J i)) / L ≤
      (1-δ) * (∑ i ∈ I, (u i : ℝ) * J i) ∧
    (1-δ) * (∑ i ∈ I, (u i : ℝ) * J i) < ∑ i ∈ I, (u i : ℝ) * J i := by
  constructor
  · rw [div_le_iff₀ (by positivity : 0 < (L : ℝ)), mul_right_comm]
    exact sub_nonneg.mp (rounding I J u L hd' hJ).1
  · exact mul_lt_of_lt_one_left hpos (by linarith)

theorem vanishing_loss (I : Finset ι) (J : ι → ℝ) (u : ι → ℕ)
    {δ : ℝ} (hd : δ < 1) (hJ : ∀ i ∈ I, 0 ≤ J i) :
    Tendsto (fun L : ℕ => ((1-δ) * L * (∑ i ∈ I, (u i : ℝ) * J i) -
      (∑ i ∈ I, (u i : ℝ) * request L δ (J i))) / L) atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℕ => (∑ i ∈ I, (u i : ℝ)) / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
  · exact fun L => div_nonneg (rounding I J u L hd hJ).1 (by positivity)
  · exact fun L => div_le_div_of_nonneg_right (rounding I J u L hd hJ).2 (by positivity)

#print axioms rounding
#print axioms strict_margin
#print axioms vanishing_loss
end XXZ.Annals55.Assignment
end
