import XXZ.PhaseThreeAtSignSecantDefs

/-! The endpoint TQ equation and its difference quotient, as in the
last section of BETTER_PROOFS. At height zero the two upper
difference quotients are used separately. -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused
open FusionPhysicalFrozenShift Endpoint

variable {n j : ℕ} {f : Fin (2*n) → ℤ} {p p' : ℕ → Line n} {δ : ℕ → ℂ}

namespace Endpoint

theorem cancel {a b : ℕ → ℂ} {u v : ℂ} (ha : Tendsto a atTop (𝓝 u)) (hu : u ≠ 0)
    (h : Tendsto (fun i => b i * a i) atTop (𝓝 v)) :
    Tendsto b atTop (𝓝 (v/u)) := by
  apply (h.div ha hu).congr'
  filter_upwards [ha.eventually_ne hu] with i hi
  exact mul_div_cancel_right₀ _ hi

theorem cancel_zero {a b : ℕ → ℂ} {u : ℂ} (ha : Tendsto a atTop (𝓝 u)) (hu : u ≠ 0)
    (h : Tendsto (fun i => b i * a i) atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 0) := by simpa using cancel ha hu h

end Endpoint

def tipDiff (f : Fin (2*n) → ℤ) (p p' : ℕ → Line n) (δ : ℕ → ℂ) (j i : ℕ) :=
  (tip f (p i) j - tip f (p' i) j)/δ i

theorem tip_to_transfer (f : Fin (2*n) → ℤ) (p p' : ℕ → Line n) (δ : ℕ → ℂ)
    (j : ℕ) (hj : 2 ≤ j)
    (same : ∀ i, (p i).q = (p' i).q)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : Tendsto (fun i => tip f (p i) j) atTop (𝓝 u))
    (hb : Tendsto (fun i => tip f (p' i) j) atTop (𝓝 v))
    (hl : ∃ a, Tendsto (fun i => tip f (p' i) (j-2)) atTop (𝓝 a))
    (hr : ∃ b, Tendsto (fun i => tip f (p' i) (j+2)) atTop (𝓝 b))
    (dl : ∃ a, Tendsto (tipDiff f p p' δ (j-2)) atTop (𝓝 a))
    (dc : ∃ a, Tendsto (tipDiff f p p' δ j) atTop (𝓝 a))
    (dr : ∃ a, Tendsto (tipDiff f p p' δ (j+2)) atTop (𝓝 a))
    (last : height f j = 0 → 2 ≤ height f (j-2) ∧
      Tendsto (tipDiff f p p' δ j) atTop (𝓝 0) ∧
      Tendsto (tipDiff f p p' δ (j+2)) atTop (𝓝 0)) :
    Tendsto (fun i => (scaledT f (p i) j - scaledT f (p' i) j) / δ i)
      atTop (𝓝 0) := by
  obtain ⟨a,la⟩ := hl
  obtain ⟨b,lb⟩ := hr
  obtain ⟨l,tl⟩ := dl
  obtain ⟨c,tc⟩ := dc
  obtain ⟨r,tr⟩ := dr
  have hL := ((continuous_left f j).tendsto 0).comp hq
  have hR := ((continuous_right f j).tendsto 0).comp hq
  have hz : left f j 0 = 0 :=
    left_zero (or_iff_not_imp_left.mpr fun h => (last (Nat.eq_zero_of_not_pos h)).1)
  have hT : Tendsto (fun i => scaledT f (p' i) j) atTop
      (𝓝 ((left f j 0*a + right f j 0*b)/v)) := by
    apply Endpoint.cancel hb hv
    apply ((hL.mul la).add (hR.mul lb)).congr'
    filter_upwards with i
    rw [Endpoint.scaled f _ hj]
    simp only [Function.comp_apply,same]
  apply Endpoint.cancel_zero ha hu
  have hd := ((hL.mul tl).add (hR.mul tr)).sub (hT.mul tc)
  have hzero : left f j 0*l + right f j 0*r -
      (left f j 0*a + right f j 0*b)/v * c = 0 := by
    by_cases he : height f j = 0
    · have ec := tendsto_nhds_unique tc (last he).2.1
      have er := tendsto_nhds_unique tr (last he).2.2
      simp [hz,ec,er]
    · simp [hz,right_zero (Nat.pos_of_ne_zero he)]
  rw [hzero] at hd
  apply hd.congr'
  filter_upwards with i
  exact (eq_sub_of_add_eq (Endpoint.difference f (p i) (p' i) hj (same i) (δ i))).symm

theorem transfer_to_tip (f : Fin (2*n) → ℤ) (p p' : ℕ → Line n) (δ : ℕ → ℂ)
    (j : ℕ) (hj : 2 ≤ j) (pos : 0 < height f j)
    (same : ∀ i, (p i).q = (p' i).q)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    {u : ℂ} (hu : u ≠ 0)
    (hT : Tendsto (fun i => scaledT f (p' i) j) atTop (𝓝 u))
    (ha : ∃ a, Tendsto (fun i => tip f (p i) j) atTop (𝓝 a))
    (dl : ∃ a, Tendsto (tipDiff f p p' δ (j-2)) atTop (𝓝 a))
    (dr : ∃ a, Tendsto (tipDiff f p p' δ (j+2)) atTop (𝓝 a))
    (hd : Tendsto (fun i => (scaledT f (p i) j - scaledT f (p' i) j) / δ i)
      atTop (𝓝 0)) :
    Tendsto (tipDiff f p p' δ j) atTop (𝓝 0) := by
  obtain ⟨a,la⟩ := ha
  obtain ⟨l,tl⟩ := dl
  obtain ⟨r,tr⟩ := dr
  have hL := ((continuous_left f j).tendsto 0).comp hq
  have hR := ((continuous_right f j).tendsto 0).comp hq
  have h := ((hL.mul tl).add (hR.mul tr)).sub (hd.mul la)
  rw [left_zero (Or.inl pos),right_zero pos,zero_mul,zero_mul,zero_mul,add_zero,sub_zero] at h
  apply Endpoint.cancel_zero hT hu
  apply h.congr'
  filter_upwards with i
  rw [mul_comm (tipDiff _ _ _ _ _ i)]
  exact (eq_sub_of_add_eq' (Endpoint.difference f (p i) (p' i) hj (same i) (δ i))).symm

end XXZ.Step61.Fixed.Comparison.Fused
