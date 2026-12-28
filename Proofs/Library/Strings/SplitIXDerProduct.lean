import StringsIX.SplitIXDerUniform
import StringsIX.SplitIXDerMeanAnalytic

/-! The sum of the two weighted logarithmic derivatives in absolute
mean. The derivative estimate applies to P - 1 itself. Multiplication
by a deterministic coefficient is allowed to depend on the chain length,
in particular on a field converging to the limiting tilt. -/
noncomputable section
namespace XXZ.StringsIX.SplitIX
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] {w : Prob.Weights ι}
  {U : Set ℂ} {F G : Sigma ι → ℂ → ℂ}
  {A B P : Sigma ι → ℂ → ℂ} {s : ℕ → ℝ}
  {H D : ℕ → ℂ → ℂ} {g d : ℂ → ℂ}


theorem local_bound (hu : IsOpen U) (hg : ContinuousOn g U)
    (hh : TendstoLocallyUniformlyOn H g atTop U) :
    ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ L in atTop, ∀ z ∈ K, ‖H L z‖ ≤ C := by
  intro K hku hk
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hg.mono hku)
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact hu).mp hh K hku hk
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ one_pos] with L h z hz
  have hx := h z hz
  rw [dist_comm,dist_eq_norm] at hx
  linarith [norm_le_norm_sub_add (H L z) (g z),hC z hz,le_abs_self C]

theorem InMean.product (hp : InMean w U (fun n z => P n z - 1))
    (hu : IsOpen U) (hg : ContinuousOn g U) (hh : TendstoLocallyUniformlyOn H g atTop U) :
    InMean w U (fun n z => P n z * H n.1 z - g z) := by
  have ha := hp.mul (G := fun n => H n.1) (by
    intro K hku hk
    obtain ⟨C,hC,he⟩ := local_bound hu hg hh K hku hk
    exact ⟨C,hC,he.mono fun _ he' _ => he'⟩)
  have hb : InMean w U (fun n z => H n.1 z - g z) := by
    apply InMean.of_uniform
    intro K hku hk ε hε
    have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact hu).mp hh K hku hk
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with L h _ z hz
    have hx := h z hz
    rw [dist_comm,dist_eq_norm] at hx
    exact hx.le
  refine (ha.add hb).congr (Eventually.of_forall fun L i z _ => ?_)
  ring

theorem InMean.product_derivative (hp : InMean w U (fun n z => P n z - 1))
    (hu : IsOpen U)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P ⟨L,i⟩) U) :
    InMean w U (fun n => deriv (P n)) := by
  have h := hp.derivative hu (hf.mono fun _ e i => (e i).sub (differentiableOn_const 1))
  exact h.congr (Eventually.of_forall fun _ _ _ _ => deriv_sub_const _)

theorem InMean.sum (hp : InMean w U (fun n z => P n z - 1))
    (hu : IsOpen U) (hs : ∀ᶠ L in atTop, 1 ≤ s L)
    (hf : ∀ᶠ L in atTop, ∀ i, Factors U (A ⟨L,i⟩) (B ⟨L,i⟩) (H L) (P ⟨L,i⟩))
    (hg : ContinuousOn g U)
    (hh : TendstoLocallyUniformlyOn (fun L => scaled (s L) (H L)) g atTop U) :
    InMean w U (fun n z =>
      weightedA (s n.1) (A n) (B n) (H n.1) z +
      weightedB (s n.1) (A n) (B n) (H n.1) z - g z) := by
  have h := hp.product_derivative hu (hf.mono fun _ e i => (e i).differentiable)
  have h' := h.mul (G := fun n _ => (s n.1:ℂ)⁻¹) (by
    intro K _ _
    refine ⟨1,one_pos,?_⟩
    filter_upwards [hs] with L hL i z _
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hL)]
    exact inv_le_one_of_one_le₀ hL)
  refine (h'.add (hp.product hu hg hh)).congr ?_
  filter_upwards [hf] with L hL i z hz
  dsimp only
  rw [(hL i).sum hu hz,div_eq_mul_inv,add_sub_assoc]

/-- Both signs of eq:split, before division. The last hypothesis is the
regular difference estimate with a possibly length-dependent target. -/
theorem InMean.weighted (hp : InMean w U (fun n z => P n z - 1))
    (hu : IsOpen U) (hs : ∀ᶠ L in atTop, 1 ≤ s L)
    (hf : ∀ᶠ L in atTop, ∀ i, Factors U (A ⟨L,i⟩) (B ⟨L,i⟩) (H L) (P ⟨L,i⟩))
    (hg : ContinuousOn g U)
    (hh : TendstoLocallyUniformlyOn (fun L => scaled (s L) (H L)) g atTop U)
    (hc : ContinuousOn d U) (ht : TendstoLocallyUniformlyOn D d atTop U)
    (hd : InMean w U (fun n z =>
      difference (s n.1) (A n) (B n) (H n.1) z - P n z * D n.1 z)) :
    InMean w U (fun n z =>
      weightedB (s n.1) (A n) (B n) (H n.1) z - (g z/2 + d z)) ∧
    InMean w U (fun n z =>
      weightedA (s n.1) (A n) (B n) (H n.1) z - (g z/2 - d z)) := by
  have h₁ := (hp.sum hu hs hf hg hh).mul_const (1/2)
  have h₂ := hd.add (hp.product hu hc ht)
  constructor
  · refine (h₁.add h₂).congr (Eventually.of_forall fun L i z _ => ?_)
    simp only [difference_eq]
    ring
  refine (h₁.sub h₂).congr (Eventually.of_forall fun L i z _ => ?_)
  simp only [difference_eq]
  ring


open Segment.Plane.Origin

theorem InMean.tendsto (hf : InMean w U (fun n z => F n z - g z))
    (hu : IsOpen U) : TendstoLocallyUniformlyOn F g (Prob.large w) U := by
  have ht := hf.large hu
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hu] at ht ⊢
  intro K hku hk
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht K hku hk) ε hε] with n h z hz
  have hh := h z hz
  rw [dist_comm,dist_eq_norm,sub_zero] at hh
  rwa [dist_comm,dist_eq_norm]

theorem InMean.divide (hp : InMean w U (fun n z => P n z - 1))
    (hu : IsOpen U) (hg : ContinuousOn g U)
    (hf : InMean w U (fun n z => F n z - g z))
    (he : ∀ᶠ n in Prob.large w, ∀ z ∈ U, P n z ≠ 0 → F n z = P n z * G n z) :
    TendstoLocallyUniformlyOn G g (Prob.large w) U := by
  have h := hp.mul (G := fun _ => g) (by
    intro K hku hk
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hg.mono hku)
    exact ⟨|C|+1,by positivity,Eventually.of_forall fun _ _ z hz =>
      (hC z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩)
  have ht := (hf.sub h).large hu
  have hp' := hp.tendsto (g := fun _ => 1) hu
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hu] at hp' ht ⊢
  intro K hku hk
  apply divide_uniform (hp' K hku hk)
  refine (ht K hku hk).congr ?_
  filter_upwards [he,prevent_zeros (hp' K hku hk)] with n h₁ h₂ z hz
  simp only [h₁ z (hku hz) (norm_pos_iff.mp (lt_trans (by norm_num) (h₂ z hz)))]
  ring

theorem InMean.split (hp : InMean w U (fun n z => P n z - 1))
    (hu : IsOpen U) (hs : ∀ᶠ L in atTop, 1 ≤ s L)
    (hf : ∀ᶠ L in atTop, ∀ i, Factors U (A ⟨L,i⟩) (B ⟨L,i⟩) (H L) (P ⟨L,i⟩))
    (hg : ContinuousOn g U)
    (hh : TendstoLocallyUniformlyOn (fun L => scaled (s L) (H L)) g atTop U)
    (hc : ContinuousOn d U) (ht : TendstoLocallyUniformlyOn D d atTop U)
    (hd : InMean w U (fun n z =>
      difference (s n.1) (A n) (B n) (H n.1) z - P n z * D n.1 z)) :
    TendstoLocallyUniformlyOn (fun n => scaled (s n.1) (B n))
      (fun z => g z/2 + d z) (Prob.large w) U ∧
    TendstoLocallyUniformlyOn (fun n => scaled (s n.1) (A n))
      (fun z => g z/2 - d z) (Prob.large w) U := by
  obtain ⟨hB,hA⟩ := hp.weighted hu hs hf hg hh hc ht hd
  constructor
  · apply hp.divide hu ((hg.div_const 2).add hc) hB
    filter_upwards [(Prob.length w).eventually hf] with n h z hz hn
    exact ((h n.2).cancel hz hn (s n.1)).2
  apply hp.divide hu ((hg.div_const 2).sub hc) hA
  filter_upwards [(Prob.length w).eventually hf] with n h z hz hn
  exact ((h n.2).cancel hz hn (s n.1)).1


#print axioms XXZ.StringsIX.SplitIX.local_bound
#print axioms XXZ.StringsIX.SplitIX.InMean.product
#print axioms XXZ.StringsIX.SplitIX.InMean.product_derivative
#print axioms XXZ.StringsIX.SplitIX.InMean.sum
#print axioms XXZ.StringsIX.SplitIX.InMean.weighted
#print axioms XXZ.StringsIX.SplitIX.InMean.tendsto
#print axioms XXZ.StringsIX.SplitIX.InMean.divide
#print axioms XXZ.StringsIX.SplitIX.InMean.split
end XXZ.StringsIX.SplitIX
end
