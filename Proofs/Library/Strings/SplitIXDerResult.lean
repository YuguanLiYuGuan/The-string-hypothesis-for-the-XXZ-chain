import StringsIX.SplitIXDerDen
import StringsIX.SplitIXDerLocalMean

/-! The conclusion of eq:split at D=M+2 in the spectral coordinate ζ.
The input from the two opposite shifts is a local bound on the pointwise
absolute means. The deterministic target may vary with the field. No
holomorphy of these targets at finite length is assumed. -/
noncomputable section
namespace XXZ.StringsIX.SplitIX
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


open AnnalsGibbs.Inversion
open AnnalsGibbs.Inversion.Reorder.Fusion
open Resonance.Opp.General


variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] {w : Prob.Weights ι}
  {U : Set ℂ} {F G : Sigma ι → ℂ → ℂ}
  {A B P : Sigma ι → ℂ → ℂ} {s : ℕ → ℝ}
  {H D : ℕ → ℂ → ℂ} {g d : ℂ → ℂ}


/-- Both signs of the split and the two regular expressions at zeros.
InMean bounds all points of a compact set at the same time. -/
structure Conclusion (w : Prob.Weights ι) (U : Set ℂ) (s : ℕ → ℝ)
    (A B : Sigma ι → ℂ → ℂ) (H : ℕ → ℂ → ℂ) (P : Sigma ι → ℂ → ℂ)
    (g d : ℂ → ℂ) : Prop where
  derivative : InMean w U (fun n => deriv (P n))
  holomorphic : DifferentiableOn ℂ d U
  regular : ∀ K ⊆ U, IsCompact K → ∀ᶠ n in Prob.large w,
    ∀ z ∈ K, ‖P n z - 1‖ < 1/2 ∧ A n z ≠ 0 ∧ B n z ≠ 0
  meanB : InMean w U (fun n z => weightedB (s n.1) (A n) (B n) (H n.1) z - (g z/2 + d z))
  meanA : InMean w U (fun n z => weightedA (s n.1) (A n) (B n) (H n.1) z - (g z/2 - d z))
  limitB : TendstoLocallyUniformlyOn (fun n => scaled (s n.1) (B n))
    (fun z => g z/2 + d z) (Prob.large w) U
  limitA : TendstoLocallyUniformlyOn (fun n => scaled (s n.1) (A n))
    (fun z => g z/2 - d z) (Prob.large w) U

theorem conclusion (hu : IsOpen U) (hs : ∀ᶠ L in atTop, 1 ≤ s L)
    (hf : ∀ᶠ L in atTop, ∀ i, Factors U (A ⟨L,i⟩) (B ⟨L,i⟩) (H L) (P ⟨L,i⟩))
    (hp : InMean w U (fun n z => P n z - 1))
    (hg : ContinuousOn g U)
    (hh : TendstoLocallyUniformlyOn (fun L => scaled (s L) (H L)) g atTop U)
    (hc : ContinuousOn d U) (ht : TendstoLocallyUniformlyOn D d atTop U)
    (hm : TendstoLocallyUniformlyOn (fun (L : ℕ) z => ∑ i, w.p L i *
      ‖difference (s L) (A ⟨L,i⟩) (B ⟨L,i⟩) (H L) z - P ⟨L,i⟩ z * D L z‖)
      (fun _ => 0) atTop U) : Conclusion w U s A B H P g d := by
  obtain ⟨hD,hd⟩ := hp.centered (F := fun n =>
    difference (s n.1) (A n) (B n) (H n.1)) hu hc ht
      (hf.mono fun L h i => (h i).regular hu (s L)) hm
  obtain ⟨hB,hA⟩ := hp.weighted hu hs hf hg hh hc ht hd
  obtain ⟨hb,ha⟩ := hp.split hu hs hf hg hh hc ht hd
  refine ⟨hp.product_derivative hu (hf.mono fun _ e i => (e i).differentiable),
    hD,?_,hB,hA,hb,ha⟩
  intro K hku hk
  have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact hu).mp
    (hp.tendsto (g := fun _ => 1) hu) K hku hk
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (1/2) (by norm_num),
    Segment.Plane.Origin.prevent_zeros h,(Prob.length w).eventually hf] with n e ne f z hz
  have he := e z hz
  rw [dist_comm,dist_eq_norm] at he
  exact ⟨he,(f n.2).nonzero (hku hz) (norm_pos_iff.mp (lt_trans (by norm_num) (ne z hz)))⟩

variable {per : Bool} {M : ℕ} {t b c γ : ℝ} {τ : ∀ L, ι L → ℂ → ℂ}

/-- ζ coordinates of the open and twisted periodic chains. Here s = rL,
A and B are the two actual fused eigenvalues, and P is stripProduct. -/
theorem strip_conclusion (hu : IsOpen U) (hv : ∀ ζ ∈ U, ζ.re ≠ 0)
    (hτ : ∀ᶠ L in atTop, ∀ i z, AnalyticAt ℂ (τ L i) z)
    (hp : Control w.p (fun L i z => stripProduct per M L t b c (τ L i) z - 1) U γ)
    (hc : ContinuousOn d U) (ht : TendstoLocallyUniformlyOn D d atTop U)
    (hm : TendstoLocallyUniformlyOn (fun (L : ℕ) z => ∑ i, w.p L i *
      ‖deriv (Resonance.Opp.General.value per (M+1) L t b c (Twisted.start M t z) (τ L i)) 0 /
        (scale per L:ℂ) - D L z * stripProduct per M L t b c (τ L i) z‖)
        (fun _ => 0) atTop U) :
    Conclusion w U (scale per)
      (fun n => stripFactor per M n.1 t b c (τ n.1 n.2) 0)
      (fun n => stripFactor per M n.1 t b c (τ n.1 n.2) 1)
      (fun L => stripDen per M L t b c)
      (fun n => stripProduct per M n.1 t b c (τ n.1 n.2))
      (logDeriv (stripBulk M t)) d := by
  have hf := hτ.mono fun L h i => strip_factors hv (h i) per M L t b c
  refine conclusion (D := D) hu ((eventually_gt_atTop 0).mono fun L hL => scale_one_le per hL)
    hf ?_ (strip_bulk_continuous hv M t) (strip_den_limit hu hv per M t b c) hc ht ?_
  · exact InMean.of_control hu (hf.mono fun _ e i =>
      (e i).differentiable.sub (differentiableOn_const 1)) hp
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hu] at hm ⊢
  intro K hku hk
  refine (hm K hku hk).congr ?_
  filter_upwards [hτ] with L h z hz
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  rw [strip_difference (hv z (hku hz)) (h i),mul_comm (D L z)]


#print axioms XXZ.StringsIX.SplitIX.conclusion
#print axioms XXZ.StringsIX.SplitIX.strip_conclusion
end XXZ.StringsIX.SplitIX
end
