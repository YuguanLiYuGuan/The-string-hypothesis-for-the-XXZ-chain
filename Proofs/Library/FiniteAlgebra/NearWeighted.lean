import XXZ.PhaseThreeNearSigma

/-! Step 65, limits §2, equation (3). Deleting the terms outside
the smaller disks costs at most t times the sum of the H_i.
All sums count the roots of the actual XXZ polynomial with multiplicity. -/

noncomputable section
open Real Finset Filter
open scoped Topology
namespace XXZ.Arithmetic.Near

def selected (S : Finset ℝ) (r t : ℝ) (z : ℂ) : ℝ :=
  if ∃ x ∈ S, ‖(x:ℂ)-z‖ < r ∧ ‖(x:ℂ)-z‖ < exp (-(t * H z)) then H z else 0

def selectedWeight (n : ℕ) (S : Finset ℝ) (r t : ℝ) :=
  ((zeros n).map (selected S r t)).sum

private theorem kernel_le {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ha : 0 ≤ a)
    {x : ℝ} {z : ℂ} (h : exp (-a) ≤ ‖(x:ℂ)-z‖) :
    kernel x r z ≤ a := by
  have hp := (exp_pos _).trans_le h
  rw [kernel,posLog_apply,log_div hr.ne' hp.ne']
  apply max_le ha
  have ht := log_le_log (exp_pos _) h
  rw [log_exp] at ht
  linarith [log_nonpos hr.le hr']

private theorem kernel_sum_le (S : Finset ℝ) (z : ℂ) {r K t : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*r ≤ |x-y|)
    (hd : ∀ x ∈ S, ‖(x:ℂ)-z‖ < r → exp (-(K * H z)) ≤ ‖(x:ℂ)-z‖) :
    (∑ x ∈ S, kernel x r z) ≤ K * selected S r t z + t * H z := by
  have hzero (x : ℝ) (hx : r ≤ ‖(x:ℂ)-z‖) : kernel x r z = 0 := by
    rw [kernel,Real.posLog_eq_zero_iff,abs_of_nonneg (by positivity),
      div_le_iff₀ (hr.trans_le hx),one_mul]
    exact hx
  have hH := zero_le_one.trans (one_le_H z)
  by_cases h : ∃ x ∈ S, ‖(x:ℂ)-z‖ < r
  · obtain ⟨x,hx,h⟩ := h
    rw [sum_eq_single_of_mem x hx]
    · unfold selected
      split
      · exact (kernel_le hr hr' (mul_nonneg hK hH) (hd x hx h)).trans
          (le_add_of_nonneg_right (mul_nonneg ht hH))
      · rename_i h'
        rw [mul_zero,zero_add]
        exact kernel_le hr hr' (mul_nonneg ht hH) (le_of_not_gt fun hu => h' ⟨x,hx,h,hu⟩)
    · intro y hy hne
      apply hzero
      have ha := hs x hx y hy hne.symm
      have hb := norm_add_le ((x:ℂ)-z) (z-(y:ℂ))
      rw [sub_add_sub_cancel,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        norm_sub_rev z] at hb
      linarith
  · rw [sum_eq_zero fun x hx => hzero x (le_of_not_gt fun h' => h ⟨x,hx,h'⟩)]
    unfold selected
    split <;> positivity

theorem W_pos (n : ℕ) (hn : 2 ≤ n) : 0 < W n := by
  have h : 0 < Step33.dimR n := Step22.states_pos _
  have : 0 < n := by omega
  unfold W
  positivity

theorem weighted_sum_le {n : ℕ} (hn : 2 ≤ n) {C R r t : ℝ}
    (h : IntervalEstimate n C) (hc : 0 ≤ C) (hR : 1 ≤ R)
    (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 ≤ t) (hsep : 2*r ≤ 4*(1/R^2)^2)
    {D : Finset ℕ} (hD : ∀ s ∈ D, (s:ℝ) ≤ R) :
    (∑ s ∈ D, ∑ x ∈ nodes s, I n x r) * W n ≤
      (2 + log 5) * C * n * selectedWeight n (D.biUnion nodes) r t +
        t * (endpointConstant * W n) := by
  have h₅ := log_nonneg (by norm_num : (1:ℝ) ≤ 5)
  rw [← sum_biUnion (nodes_disjoint D)]
  unfold I
  rw [← sum_div,div_mul_cancel₀ _ (W_pos n hn).ne',
    ← Multiset.sum_map_sum (f := fun z (x : ℝ) => kernel x r z)]
  have ha := Multiset.sum_map_le_sum_map _ _ (s := zeros n) fun z hz =>
    kernel_sum_le (D.biUnion nodes) z hr hr'
      (by positivity : 0 ≤ (2+log 5) * C * n) ht
      (fun _ hx _ hy hne => hsep.trans (separation hD hx hy hne))
      (fun _ hx hd => h.local_bound hc hR hsep hD hx hz hd)
  rw [Multiset.sum_map_add,Multiset.sum_map_mul_left,Multiset.sum_map_mul_left] at ha
  exact ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (endpoint_sum_le_all n hn) ht))

theorem endpointConstant_pos : 0 < endpointConstant := by
  have h₂ := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h₃ := log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  unfold endpointConstant
  positivity

theorem weighted_lower {n : ℕ} (hn : 2 ≤ n) {C R r c : ℝ}
    (h : IntervalEstimate n C) (hc : 0 < C) (hR : 1 ≤ R) (hc' : 0 < c)
    (hr : 0 < r) (hr' : r ≤ 1) (hsep : 2*r ≤ 4*(1/R^2)^2)
    {D : Finset ℕ} (hD : ∀ s ∈ D, (s:ℝ) ≤ R)
    (hl : c * n ≤ ∑ s ∈ D, ∑ x ∈ nodes s, I n x r) :
    c / (2 * ((2 + log 5) * C)) * W n ≤ selectedWeight n (D.biUnion nodes) r
      (c / (2 * endpointConstant) * n) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he := endpointConstant_pos
  have h₅ := log_nonneg (by norm_num : (1:ℝ) ≤ 5)
  have hk : 0 < (2 + log 5)*C := by positivity
  have h' := (mul_le_mul_of_nonneg_right hl (W_pos n hn).le).trans
    (weighted_sum_le hn h hc.le hR hr hr' (t := c / (2 * endpointConstant) * n)
      (by positivity) hsep hD)
  rw [show c / (2 * endpointConstant) * n * (endpointConstant * W n) =
      c*n*W n/2 by field_simp] at h'
  apply le_of_mul_le_mul_left _ hp
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  rw [div_le_iff₀ (by positivity)]
  linarith

end XXZ.Arithmetic.Near
