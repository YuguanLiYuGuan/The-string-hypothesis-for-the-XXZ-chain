import XXZ.PhaseFourGAnglePotentialRows

/-! Step 68, step68_exact.md §3. In the full-axis formula the constant
terms cancel by the two masses 2−2/s and 2/s². -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

def axisDetIntegral (α : ℝ) (s : ℕ) :=
  (∑ j ∈ Finset.range (s+2), axisDetSingle α (rationalRow α s j)) +
  ∑ j ∈ Finset.range (s+2), ∑ k ∈ Finset.range (s+2),
    axisDetPair α (rationalRow α s j) (rationalRow α s k)

def rationalAxisValue (p s : ℕ) :=
  -2*cylinderLog 0 (2*(π*((p:ℝ)/s))) + axisDetIntegral ((p:ℝ)/s) s +
    (s:ℝ)/8 * axisPair (centerDensity s) (centerDensity s) s 0

variable {α : ℝ} {p s : ℕ}

theorem rationalRow_empty (α : ℝ) {n : ℕ} (hn : n ∉ Finset.range (s+2)) :
    rationalRow α s n = DetRow.empty := by
  rw [Finset.mem_range] at hn
  simp [rationalRow,show ¬ n < s by omega,show n ≠ s by omega,show n ≠ s+1 by omega]

theorem detIntegral_rational_finite (α : ℝ) (s : ℕ) :
    detIntegral α (rationalRow α s) =
      (∑ j ∈ Finset.range (s+2), detSingle α (rationalRow α s j)) +
      ∑ j ∈ Finset.range (s+2), ∑ k ∈ Finset.range (s+2),
        detPair α (rationalRow α s j) (rationalRow α s k) := by
  let J := Finset.range (s+2)
  have h1 (n : ℕ) (hn : n ∉ J) : detSingle α (rationalRow α s n) = 0 := by
    simp [rationalRow_empty α hn,detSingle,DetRow.empty]
  have h2 (z : ℕ × ℕ) (hz : z ∉ J ×ˢ J) :
      detPair α (rationalRow α s z.1) (rationalRow α s z.2) = 0 := by
    by_cases h : z.1 ∈ J
    · have hk : z.2 ∉ J := fun h' => hz (Finset.mem_product.mpr ⟨h,h'⟩)
      simp [rationalRow_empty α hk,detPair,DetRow.empty]
    · simp [rationalRow_empty α h,detPair,DetRow.empty]
  rw [detIntegral,tsum_eq_sum h1,tsum_eq_sum h2,Finset.sum_product]

theorem detIntegral_rational_axis (hα : α ∈ Ioo (0:ℝ) 1) (hs : 1 < s)
    (he : α*s = p) (hr : Nat.Coprime p s) :
    detIntegral α (rationalRow α s) = axisDetIntegral α s - (1-1/(s:ℝ)^2)*log 4 := by
  obtain ⟨R,hR,h1,h2⟩ := compact_interval hα
  have h0 : R ∈ Ico (0:ℝ) 1 := ⟨(hα.1.trans h2).le,hR⟩
  have h (n : ℕ) := rationalRow_symmetric (rationalRow_bounded hα h0 (by linarith) h2.le hs n)
  have hz (n : ℕ) (hn : n ∉ Finset.range (s+2)) : (rationalRow α s n).weight = 0 := by
    simp [rationalRow_empty α hn,DetRow.empty,DetRow.weight]
  have hm := (rationalRow_weight_sum hα (by omega) he hr).tsum_eq
  rw [tsum_eq_sum hz] at hm
  rw [detIntegral_rational_finite,axisDetIntegral]
  simp only [detSingle_axis (h _),detPair_axis (h _) (h _),Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_div,← Finset.mul_sum,hm]
  ring

theorem rationalDetValue_eq_axis (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) :
    rationalDetValue p s = rationalAxisValue p s := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (hp.trans hs)
  have hα : (p:ℝ)/s ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one hs').mpr (by exact_mod_cast hs)⟩
  have hθ := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hα.1) (mul_lt_of_lt_one_right pi_pos hα.2)
  rw [rationalDetValue,rationalAxisValue,cylinderLog_origin hθ,
    detIntegral_rational_axis hα (by omega) (div_mul_cancel₀ _ hs'.ne') hr,
    centerEnergy_axis p (by omega)]
  field_simp
  ring

theorem detIntegral_G_of_axis (hα : α ∈ Ioo (0:ℝ) (1/2)) (hi : Irrational α)
    (hI : ∀ p s : ℕ, 0 < p → 2*p < s → Nat.Coprime p s →
      scatteringIntegral p s = rationalAxisValue p s) :
    -2*log (sin (π*α)) + detIntegral α (ordinaryRow α) = G α := by
  refine detIntegral_G_of_scattering hα hi ?_
  intro p s hp hs hr
  exact (hI p s hp hs hr).trans (rationalDetValue_eq_axis hp (by omega) hr).symm

end XXZ.Step70.Angles
