import StringsIX.SplitIXDerResult

/-! Passage from convergence in probability back to convergence in
absolute mean when the numerators have deterministic local bounds.
The product may instead be controlled by the inversion estimate on a
neighbourhood of each compact set. -/
noncomputable section
namespace XXZ.StringsIX.SplitIX
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000

open Metric XXZ.AnnalsGibbs.Inversion
open scoped Classical


variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] {w : Prob.Weights ι}
  {U : Set ℂ} {F G : Sigma ι → ℂ → ℂ}
  {A B P : Sigma ι → ℂ → ℂ} {s : ℕ → ℝ}
  {H D : ℕ → ℂ → ℂ} {g d : ℂ → ℂ}


omit [∀ L, Fintype (ι L)] in
theorem bound_on_compact {K : Set ℂ} (hk : IsCompact K)
    (hb : ∀ z ∈ K, ∃ C : ℝ, ∀ᶠ v in 𝓝 z, ∀ n, ‖F n v‖ ≤ C) :
    ∃ C : ℝ, ∀ n z, z ∈ K → ‖F n z‖ ≤ C := by
  choose C hC using fun x : K => hb x.val x.property
  choose r hr hd using fun x : K => Metric.mem_nhds_iff.mp (hC x)
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover
    (fun x : K => ball x.val (r x)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr _)⟩)
  refine ⟨∑ x ∈ s, |C x|,fun n z hz => ?_⟩
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hs hz)
  exact ((hd x hy n).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun y => |C y|) (fun _ _ => abs_nonneg _) hx)

theorem InMean.of_large (hu : IsOpen U) (hg : ContinuousOn g U)
    (hf : TendstoLocallyUniformlyOn F g (Prob.large w) U)
    (hb : ∀ z ∈ U, ∃ C : ℝ, ∀ᶠ v in 𝓝 z, ∀ n, ‖F n v‖ ≤ C) :
    InMean w U (fun n z => F n z - g z) := by
  intro K hku hk ε hε
  obtain ⟨B,hB⟩ := bound_on_compact (F := F) hk (fun z hz => hb z (hku hz))
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hg.mono hku)
  let R := |B| + |C|
  have hR : 0 ≤ R := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let S := {n | ∀ z ∈ K, ‖F n z - g z‖ < ε/2}
  have he : Tendsto (Prob.fail w S) atTop (𝓝 0) := by
    change ∀ᶠ n in Prob.large w, ∀ z ∈ K, ‖F n z - g z‖ < ε/2
    have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact hu).mp hf K hku hk
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (half_pos hε)] with n h z hz
    have hx := h z hz
    rwa [dist_comm,dist_eq_norm] at hx
  have ht := he.mul_const R
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε)),w.total] with L h hL
  let badWeight (i : ι L) := if (⟨L,i⟩ : Sigma ι) ∈ S then 0 else w.p L i
  have hpos (i : ι L) : 0 ≤ badWeight i := by
    unfold badWeight
    split <;> first | exact le_rfl | exact w.pos L i
  refine ⟨fun i => w.p L i * (ε/2) + badWeight i * R,fun i =>
    add_nonneg (mul_nonneg (w.pos L i) (half_pos hε).le) (mul_nonneg (hpos i) hR),?_,
    fun i z hz => ?_⟩
  · rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,hL,one_mul]
    change ε/2 + Prob.fail w S L * R < ε
    exact (add_lt_add_right h (ε/2)).trans_eq (add_halves _)
  by_cases hi : (⟨L,i⟩ : Sigma ι) ∈ S
  · exact (mul_le_mul_of_nonneg_left (hi z hz).le (w.pos L i)).trans
      (le_add_of_nonneg_right (mul_nonneg (hpos i) hR))
  have hr : ‖F ⟨L,i⟩ z - g z‖ ≤ R :=
    (norm_sub_le _ _).trans (add_le_add ((hB _ z hz).trans (le_abs_self _))
      ((hC z hz).trans (le_abs_self _)))
  dsimp only
  rw [show badWeight i = w.p L i from ite_eq_right hi]
  exact (mul_le_mul_of_nonneg_left hr (w.pos L i)).trans
    (le_add_of_nonneg_left (mul_nonneg (w.pos L i) (half_pos hε).le))

theorem InMean.of_controls
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (F ⟨L,i⟩) U)
    (hp : ∀ K, IsCompact K → K ⊆ U → ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∃ γ : ℝ, Control w.p (fun L i => F ⟨L,i⟩) V γ) : InMean w U F := by
  intro K hku hk
  obtain ⟨V,ho,hkV,hv,γ,h⟩ := hp K hk hku
  exact InMean.of_control (F := F) ho (hf.mono fun _ e i => (e i).mono hv) h K hkV hk

theorem conclusion_of_large (hu : IsOpen U) (hs : ∀ᶠ L in atTop, 1 ≤ s L)
    (hf : ∀ᶠ L in atTop, ∀ i, Factors U (A ⟨L,i⟩) (B ⟨L,i⟩) (H L) (P ⟨L,i⟩))
    (hp : InMean w U (fun n z => P n z - 1))
    (hg : ContinuousOn g U)
    (hh : TendstoLocallyUniformlyOn (fun L => scaled (s L) (H L)) g atTop U)
    (hc : ContinuousOn d U)
    (ht : TendstoLocallyUniformlyOn F d (Prob.large w) U)
    (hb : ∀ z ∈ U, ∃ C : ℝ, ∀ᶠ v in 𝓝 z, ∀ n, ‖F n v‖ ≤ C)
    (he : ∀ n z, z ∈ U → F n z = difference (s n.1) (A n) (B n) (H n.1) z) :
    Conclusion w U s A B H P g d := by
  have hd : TendstoLocallyUniformlyOn (fun _ => d) d (atTop : Filter ℕ) U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    exact fun ε hε _ _ => ⟨Set.univ, univ_mem, Eventually.of_forall fun _ _ _ =>
      by simpa only [dist_self] using hε⟩
  have hm := (InMean.of_large hu hc ht hb).sub (hp.product hu hc hd)
  have hx : InMean w U (fun n z =>
      difference (s n.1) (A n) (B n) (H n.1) z - P n z * d z) := by
    refine hm.congr (Eventually.of_forall fun L i z hz => ?_)
    dsimp only
    rw [he _ z hz]
    ring
  exact conclusion hu hs hf hp hg hh hc hd (hx.absolute hu)


#print axioms XXZ.StringsIX.SplitIX.bound_on_compact
#print axioms XXZ.StringsIX.SplitIX.InMean.of_large
#print axioms XXZ.StringsIX.SplitIX.InMean.of_controls
#print axioms XXZ.StringsIX.SplitIX.conclusion_of_large
end XXZ.StringsIX.SplitIX
end
