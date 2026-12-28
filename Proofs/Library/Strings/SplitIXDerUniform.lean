import StringsIX.SplitIXDerIdentity

/-! Compact-uniform division for eq:split in thermal/04_inversion.tex.
Mathlib.Analysis.Complex.LocallyUniformLimit at the pinned mathlib4 revision
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Lean 4.36, Apache-2.0) supplies
TendstoLocallyUniformlyOn.deriv. The related logDeriv_of_subset in
TauCetiProject/TauCeti, TauCeti/Analysis/Calculus/LogDerivUniformlyOn.lean,
42c232351753f8efa24db70069ad189c0c6b22a0 (Lean 4.38.0-rc2, Apache-2.0)
requires convergence of the holomorphic function whose logarithmic
derivative is sought. Here only the product converges. No TauCeti
code is imported. -/
noncomputable section
namespace XXZ.StringsIX.SplitIX
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


open Segment.Plane.Origin

variable {α : Type*} {l : Filter α} {s : α → ℝ} {U K : Set ℂ}
  {A B H P : α → ℂ → ℂ} {d g : ℂ → ℂ}

theorem derivative (hu : IsOpen U)
    (hf : ∀ᶠ n in l, Factors U (A n) (B n) (H n) (P n))
    (hp : TendstoLocallyUniformlyOn P (fun _ => 1) l U) :
    TendstoLocallyUniformlyOn (fun n => deriv (P n)) (fun _ => 0) l U := by
  refine (hp.deriv (hf.mono fun _ h => h.differentiable) hu).congr_right ?_
  intro z _
  exact deriv_const _ _

theorem half_sum (hs : ∀ᶠ n in l, 1 ≤ s n)
    (hp : TendstoUniformlyOn P (fun _ => 1) l K)
    (hp' : TendstoUniformlyOn (fun n => deriv (P n)) (fun _ => 0) l K)
    (hh : TendstoUniformlyOn (fun n => scaled (s n) (H n)) g l K) :
    TendstoUniformlyOn (fun n z =>
      (deriv (P n) z / (s n:ℂ) + P n z * (scaled (s n) (H n) z - g z)) / 2)
      (fun _ => 0) l K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hs, Metric.tendstoUniformlyOn_iff.mp hp 1 one_pos,
    Metric.tendstoUniformlyOn_iff.mp hp' (ε/2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp hh (ε/2) (by positivity)] with n hn h h' hH z hz
  have h₁ := h z hz
  have h₂ := h' z hz
  have h₃ := hH z hz
  rw [dist_comm,dist_eq_norm] at h₁ h₃
  rw [dist_comm,dist_eq_norm,sub_zero] at h₂
  have ha := norm_le_norm_sub_add (P n z) 1
  rw [norm_one] at ha
  have h₄ := mul_le_mul_of_nonneg_right (show ‖P n z‖ ≤ 2 by linarith)
    (norm_nonneg (scaled (s n) (H n) z - g z))
  rw [dist_comm,dist_eq_norm,sub_zero,norm_div,norm_ofNat,div_lt_iff₀ (by norm_num : (0:ℝ)<2)]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hn),norm_mul]
  linarith [div_le_self (norm_nonneg (deriv (P n) z)) hn]

/-- The two limits, first on one compact set. The residual involving d
uses the expression which is regular even at zeros of the two factors. -/
theorem split_compact (hu : IsOpen U) (hku : K ⊆ U)
    (hs : ∀ᶠ n in l, 1 ≤ s n)
    (hf : ∀ᶠ n in l, Factors U (A n) (B n) (H n) (P n))
    (hp : TendstoUniformlyOn P (fun _ => 1) l K)
    (hp' : TendstoUniformlyOn (fun n => deriv (P n)) (fun _ => 0) l K)
    (hh : TendstoUniformlyOn (fun n => scaled (s n) (H n)) g l K)
    (hd : TendstoUniformlyOn (fun n z =>
      difference (s n) (A n) (B n) (H n) z - P n z * d z) (fun _ => 0) l K) :
    TendstoUniformlyOn (fun n => scaled (s n) (B n)) (fun z => g z/2 + d z) l K ∧
    TendstoUniformlyOn (fun n => scaled (s n) (A n)) (fun z => g z/2 - d z) l K := by
  have he := half_sum hs hp hp' hh
  have heq : ∀ᶠ n in l, ∀ z ∈ K,
      P n z * scaled (s n) (B n) z =
        (deriv (P n) z / (s n:ℂ) + P n z * scaled (s n) (H n) z) / 2 +
          difference (s n) (A n) (B n) (H n) z ∧
      P n z * scaled (s n) (A n) z =
        (deriv (P n) z / (s n:ℂ) + P n z * scaled (s n) (H n) z) / 2 -
          difference (s n) (A n) (B n) (H n) z := by
    filter_upwards [hf,prevent_zeros hp] with n h hp₀ z hz
    obtain ⟨ha,hb⟩ := h.cancel (hku hz)
      (norm_pos_iff.mp (lt_trans (by norm_num) (hp₀ z hz))) (s n)
    rw [← ha,← hb]
    exact h.split hu (hku hz) (s n)
  constructor
  · apply divide_uniform hp
    refine ((he.add hd).congr_right (g := fun _ => 0) (fun _ _ => add_zero _)).congr ?_
    filter_upwards [heq] with n h z hz
    simp only [Pi.add_apply,mul_sub,(h z hz).1]
    ring
  apply divide_uniform hp
  refine ((he.sub hd).congr_right (g := fun _ => 0) (fun _ _ => sub_zero _)).congr ?_
  filter_upwards [heq] with n h z hz
  simp only [Pi.sub_apply,mul_sub,(h z hz).2]
  ring

theorem split (hu : IsOpen U) (hs : ∀ᶠ n in l, 1 ≤ s n)
    (hf : ∀ᶠ n in l, Factors U (A n) (B n) (H n) (P n))
    (hp : TendstoLocallyUniformlyOn P (fun _ => 1) l U)
    (hh : TendstoLocallyUniformlyOn (fun n => scaled (s n) (H n)) g l U)
    (hd : TendstoLocallyUniformlyOn (fun n z =>
      difference (s n) (A n) (B n) (H n) z - P n z * d z) (fun _ => 0) l U) :
    TendstoLocallyUniformlyOn (fun n => scaled (s n) (B n)) (fun z => g z/2 + d z) l U ∧
    TendstoLocallyUniformlyOn (fun n => scaled (s n) (A n)) (fun z => g z/2 - d z) l U := by
  have hp' := derivative hu hf hp
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hu] at hp hp' hh hd
  simp only [tendstoLocallyUniformlyOn_iff_forall_isCompact hu]
  exact ⟨fun K hku hk => (split_compact hu hku hs hf (hp K hku hk)
    (hp' K hku hk) (hh K hku hk) (hd K hku hk)).1,
    fun K hku hk => (split_compact hu hku hs hf (hp K hku hk)
    (hp' K hku hk) (hh K hku hk) (hd K hku hk)).2⟩

/-- Restrict the same estimates to the v-segment used in VertDivide. -/
theorem vertical_difference (hu : IsOpen U) {v : ℂ} {y : ℝ}
    (hv : MapsTo (vertical v) (uIcc 0 y) U)
    (he : ∀ᶠ n in l, ‖A n v‖ = ‖B n v‖)
    (hf : ∀ᶠ n in l, Factors U (A n) (B n) (H n) (P n))
    (hp : TendstoLocallyUniformlyOn P (fun _ => 1) l U)
    (hd : TendstoLocallyUniformlyOn (fun n z =>
      difference (2*s n) (A n) (B n) (H n) z - P n z * d z) (fun _ => 0) l U) :
    Difference l s v y A B (fun n t => P n (vertical v t)) (d ∘ vertical v) := by
  have hc : Continuous (vertical v) := by unfold vertical; fun_prop
  have hk : IsCompact (vertical v '' uIcc 0 y) := isCompact_uIcc.image hc
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hu] at hp hd
  have hi : uIcc 0 y ⊆ vertical v ⁻¹' (vertical v '' uIcc 0 y) := subset_preimage_image _ _
  have h₁ := ((hp _ hv.image_subset hk).comp (vertical v)).mono hi
  have h₂ := ((hd _ hv.image_subset hk).comp (vertical v)).mono hi
  refine ⟨h₁,h₂.congr ?_,?_⟩
  · filter_upwards [hf,prevent_zeros h₁] with n h hn t ht
    have hn' : P n (vertical v t) ≠ 0 :=
      norm_pos_iff.mp (lt_trans (by norm_num) (hn t ht))
    simp only [Function.comp_apply,h.imbalance (hv ht) hn',mul_sub]
  filter_upwards [he,hf] with n hn h
  refine ⟨hn,fun t ht => ⟨h.left.analyticOnNhd hu _ (hv ht),
    h.right.analyticOnNhd hu _ (hv ht),fun hne => ?_⟩⟩
  exact mul_ne_zero_iff.mpr (h.nonzero (hv ht) hne)


#print axioms XXZ.StringsIX.SplitIX.derivative
#print axioms XXZ.StringsIX.SplitIX.half_sum
#print axioms XXZ.StringsIX.SplitIX.split_compact
#print axioms XXZ.StringsIX.SplitIX.split
#print axioms XXZ.StringsIX.SplitIX.vertical_difference
end XXZ.StringsIX.SplitIX
end
