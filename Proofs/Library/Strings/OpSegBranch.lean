import StringsIX.OpSegControl

/-! On the small branch, a parent with |Z| ≥ 1/2 gives both estimates
on the left child. Exchange Z and W for the right child. Quantitative
bounds at a single split suffice for the whole finite subdivision. -/
noncomputable section
namespace XXZ.StringsIX.Segment
set_option maxHeartbeats 1000000
variable {q h : ℕ → ℂ} {i k j : ℕ} {δ : ℝ}

/-- Each inversion error is at most δ. A separate branch selection
is needed to get the small bound on ξ. -/
structure Split (q h : ℕ → ℂ) (δ : ℝ) (i k j : ℕ) : Prop where
  ik : i < k
  kj : k < j
  left : ‖p q h i k - 1‖ ≤ δ
  right : ‖p q h k j - 1‖ ≤ δ
  parent : ‖p q h i j - 1‖ ≤ δ
  small : ‖xi q h i k j‖ ≤ 8 * δ^2

def Near (q h : ℕ → ℂ) (δ : ℝ) (i j : ℕ) : Prop :=
  ‖Z q h i j - 1‖ + ‖W q h i j - 1‖ ≤ 28 * δ

theorem norm_pair {z w : ℂ} (hp : ‖z*w-1‖ ≤ δ) (hd : δ ≤ 1/64) :
    1/2 ≤ ‖z‖ ∨ 1/2 ≤ ‖w‖ := by
  by_contra! h
  have hb := (bounds hp (by linarith)).1
  rw [norm_mul] at hb
  linarith [mul_le_mul_of_nonneg_left h.2.le (norm_nonneg z),h.1]

theorem near_component {z w : ℂ} (hp : ‖z*w-1‖ ≤ δ) (hd : δ ≤ 1/64)
    (hz : ‖z-1‖ ≤ 8*δ) : ‖z-1‖ + ‖w-1‖ ≤ 28*δ := by
  have hs : 1/2 ≤ ‖z‖ := (bounds hz (by linarith)).1
  have he : ‖z‖ * ‖w-1‖ ≤ 9*δ := by
    rw [← norm_mul,show z*(w-1) = (z*w-1)-(z-1) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have hδ := (norm_nonneg _).trans hp
  linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg (w-1))]

theorem near_quotient {a z : ℂ} (ha : ‖a‖ ≤ 2*δ) (hz : 1/2 ≤ ‖z‖) (hd : δ ≤ 1/64) :
    ‖(1+a) / (1+a/z) - 1‖ ≤ 8*δ := by
  have hδ : 0 ≤ δ := by linarith [norm_nonneg a]
  have he : ‖a/z‖ ≤ 4*δ := by
    rw [norm_div,div_le_iff₀ (show 0 < ‖z‖ by linarith)]
    linarith [mul_le_mul_of_nonneg_left hz hδ]
  have ht : 3/4 ≤ ‖1+a/z‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (-(a/z))
    rw [norm_one,norm_neg,sub_neg_eq_add] at hh
    linarith
  have ht' : 0 < ‖1+a/z‖ := by linarith
  rw [div_sub_one (norm_pos_iff.mp ht'),add_sub_add_left_eq_sub,norm_div,div_le_iff₀ ht']
  linarith [norm_sub_le a (a/z),mul_le_mul_of_nonneg_left ht hδ]

theorem near_both (hd : δ ≤ 1/64) (hn : Near q h δ i j) :
    1/2 ≤ ‖Z q h i j‖ ∧ 1/2 ≤ ‖W q h i j‖ := by
  unfold Near at hn
  exact ⟨(bounds (show ‖Z q h i j - 1‖ ≤ 28*δ by linarith [norm_nonneg (W q h i j-1)])
      (by linarith)).1,
    (bounds (show ‖W q h i j - 1‖ ≤ 28*δ by linarith [norm_nonneg (Z q h i j-1)])
      (by linarith)).1⟩

theorem Split.propagate (s : Split q h δ i k j) (hd : δ ≤ 1/64) :
    (1/2 ≤ ‖Z q h i j‖ ∨ 1/2 ≤ ‖W q h i j‖) ∧
    (1/2 ≤ ‖Z q h i j‖ → Near q h δ i k) ∧
    (1/2 ≤ ‖W q h i j‖ → Near q h δ k j) := by
  have hd' : δ ≤ 1/2 := by linarith
  have hδ := (norm_nonneg _).trans s.parent
  have hl := p_near s.left hd'
  have hr := p_near s.right hd'
  have hs := conditions_of_p s.ik s.kj hl hr
  have hx : 8*δ < ‖1 - xi q h i k j‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (xi q h i k j)
    rw [norm_one] at hh
    nlinarith [s.small]
  obtain ⟨_,ha,hb,_,_,_,hz,hw⟩ := actual_small s.ik s.kj s.left s.right s.parent hd' hx
  have ht : δ + 16*δ^2 ≤ 2*δ := by nlinarith
  refine ⟨norm_pair (by rw [ZW h hs.qi' hs.qj]; exact s.parent) hd,?_,?_⟩
  · intro hZ
    exact near_component (by rw [ZW h hs.qi' hs.qk]; exact s.left) hd
      (by rw [hz]; exact near_quotient (ha.trans ht) hZ hd)
  · intro hW
    unfold Near
    rw [add_comm]
    exact near_component (by rw [mul_comm,ZW h hs.qk' hs.qj]; exact s.right) hd
      (by rw [hw]; exact near_quotient (hb.trans ht) hW hd)

#print axioms XXZ.StringsIX.Segment.near_quotient
#print axioms XXZ.StringsIX.Segment.Split.propagate
end XXZ.StringsIX.Segment
end
