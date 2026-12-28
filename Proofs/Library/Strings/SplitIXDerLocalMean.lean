import StringsIX.SplitIXDerProduct

/-! Convergence of the pointwise mean errors for holomorphic functions
implies the same estimate on compact sets. The limit need not be assumed
holomorphic. This follows first for its deterministic approximations by
taking expectations, then by the locally uniform limit theorem. -/
noncomputable section
namespace XXZ.StringsIX.SplitIX
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000

open Metric

variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] {w : Prob.Weights ι}
  {U : Set ℂ} {F G : Sigma ι → ℂ → ℂ}


theorem uniform_bound {K : Set ℂ} {a : ℕ → ℂ → ℝ}
    (ha : TendstoUniformlyOn a (fun _ => 0) atTop K) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ᶠ L in atTop, ∀ z ∈ K, a L z ≤ b L := by
  let T := fun L => insert (0:ℝ) (a L '' K)
  have hn (L : ℕ) : (T L).Nonempty := ⟨0,mem_insert _ _⟩
  have hb (ε : ℝ) (hε : 0 < ε) : ∀ᶠ L in atTop, ε ∈ upperBounds (T L) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ha ε hε] with L h y hy
    rcases hy with rfl | ⟨z,hz,rfl⟩
    · exact hε.le
    have hx := h z hz
    rw [dist_comm,Real.dist_eq,sub_zero] at hx
    exact (le_abs_self _).trans hx.le
  refine ⟨fun L => sSup (T L), Metric.tendsto_nhds.mpr (fun ε hε => ?_),?_⟩
  · filter_upwards [hb _ (half_pos hε)] with L h
    have h₀ : 0 ≤ sSup (T L) := le_csSup ⟨_,h⟩ (mem_insert _ _)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h₀]
    exact (csSup_le (hn L) h).trans_lt (half_lt_self hε)
  filter_upwards [hb _ one_pos] with L h z hz
  exact le_csSup ⟨_,h⟩ (mem_insert_of_mem 0 (mem_image_of_mem _ hz))

theorem InMean.of_local (hu : IsOpen U)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (F ⟨L,i⟩) U)
    (hm : TendstoLocallyUniformlyOn (fun (L : ℕ) z => ∑ i, w.p L i * ‖F ⟨L,i⟩ z‖)
      (fun _ => 0) atTop U) : InMean w U F := by
  intro K hku hk
  obtain ⟨δ,hδ,hKδ⟩ := hk.exists_cthickening_subset_open hu hku
  obtain ⟨b,hb,h⟩ := uniform_bound
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hu).mp hm _ hKδ hk.cthickening)
  have hi := thickening_subset_cthickening δ K
  have he : InMean w (thickening δ K) F :=
    InMean.of_bound isOpen_thickening hb
      (hf.mono fun _ e i => (e i).mono (hi.trans hKδ))
      (h.mono fun _ e z hz => e z (hi hz))
  exact he K (fun x hx => ball_subset_thickening hx δ (mem_ball_self hδ)) hk

theorem InMean.of_absolute {g : ℂ → ℂ} (hu : IsOpen U)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (F ⟨L,i⟩) U)
    (hm : TendstoLocallyUniformlyOn (fun (L : ℕ) z =>
      ∑ i, w.p L i * ‖F ⟨L,i⟩ z - g z‖) (fun _ => 0) atTop U) :
    DifferentiableOn ℂ g U ∧ InMean w U (fun n z => F n z - g z) := by
  let m := fun (L : ℕ) (z : ℂ) => ∑ i, (w.p L i:ℂ) * F ⟨L,i⟩ z
  have hd : ∀ᶠ L in atTop, DifferentiableOn ℂ (m L) U := by
    filter_upwards [hf] with L h
    exact DifferentiableOn.fun_sum fun i _ => (differentiableOn_const (w.p L i:ℂ)).mul (h i)
  have ht : TendstoLocallyUniformlyOn m g atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hu] at hm ⊢
    intro K hku hk
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hm K hku hk) ε hε,w.total] with L h e z hz
    have hx := h z hz
    rw [dist_comm,Real.dist_eq,sub_zero] at hx
    have hc : ∑ i, (w.p L i:ℂ) = 1 := by exact_mod_cast e
    have he : m L z - g z = ∑ i, (w.p L i:ℂ) * (F ⟨L,i⟩ z - g z) := by
      simp only [m,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hc,one_mul]
    rw [dist_comm,dist_eq_norm,he]
    refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt ?_ ((le_abs_self _).trans_lt hx))
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (w.pos L i)]
  have hg := ht.differentiableOn hd hu
  exact ⟨hg,InMean.of_local hu (hf.mono fun _ e i => (e i).sub hg) hm⟩

theorem Factors.regular {A B H P : ℂ → ℂ} (hf : Factors U A B H P)
    (hu : IsOpen U) (s : ℝ) : DifferentiableOn ℂ (difference s A B H) U := by
  have h₁ := hf.left.analyticOnNhd hu
  have h₂ := hf.right.analyticOnNhd hu
  exact ((((hf.left.mul h₂.deriv.differentiableOn).sub
    (h₁.deriv.differentiableOn.mul hf.right)).div hf.den hf.nz).div_const _)

theorem InMean.centered {D : ℕ → ℂ → ℂ} {d : ℂ → ℂ}
    (hp : InMean w U (fun n z => G n z - 1))
    (hu : IsOpen U) (hc : ContinuousOn d U) (ht : TendstoLocallyUniformlyOn D d atTop U)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (F ⟨L,i⟩) U)
    (hm : TendstoLocallyUniformlyOn (fun (L : ℕ) z =>
      ∑ i, w.p L i * ‖F ⟨L,i⟩ z - G ⟨L,i⟩ z * D L z‖) (fun _ => 0) atTop U) :
    DifferentiableOn ℂ d U ∧ InMean w U (fun n z => F n z - G n z * D n.1 z) := by
  have h := hp.product hu hc ht
  have h' := h.absolute hu
  have he : TendstoLocallyUniformlyOn (fun (L : ℕ) z =>
      ∑ i, w.p L i * ‖F ⟨L,i⟩ z - d z‖) (fun _ => 0) atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hu] at hm h' ⊢
    intro K hku hk
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hm K hku hk) _ (half_pos hε),
      Metric.tendstoUniformlyOn_iff.mp (h' K hku hk) _ (half_pos hε)] with L hm' h'' z hz
    have h₁ := hm' z hz
    have h₂ := h'' z hz
    rw [dist_comm,Real.dist_eq,sub_zero] at h₁ h₂
    rw [dist_comm,Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg
      (fun i _ => mul_nonneg (w.pos L i) (norm_nonneg _)))]
    apply lt_of_le_of_lt _ ((add_lt_add ((le_abs_self _).trans_lt h₁)
      ((le_abs_self _).trans_lt h₂)).trans_eq (add_halves _))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (w.pos L i)
  obtain ⟨hd,hf'⟩ := InMean.of_absolute hu hf he
  refine ⟨hd,(hf'.sub h).congr (Eventually.of_forall fun L i z _ => ?_)⟩
  ring


#print axioms XXZ.StringsIX.SplitIX.uniform_bound
#print axioms XXZ.StringsIX.SplitIX.InMean.of_local
#print axioms XXZ.StringsIX.SplitIX.InMean.of_absolute
#print axioms XXZ.StringsIX.SplitIX.Factors.regular
#print axioms XXZ.StringsIX.SplitIX.InMean.centered
end XXZ.StringsIX.SplitIX
end
