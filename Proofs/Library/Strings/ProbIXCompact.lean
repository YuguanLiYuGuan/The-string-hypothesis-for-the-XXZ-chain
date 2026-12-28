import StringsIX.ProbIXDiagonal
import StringsIX.Large
import StringsIX.JoinResult
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Translate compact bounds for the normalized inversion identity to
countably many area tests. At almost every point all fixed fusion levels
pass with an exponential bound. In particular the compared quantity,
which is one plus the error, is eventually nonzero. -/
noncomputable section
namespace XXZ.StringsIX.ProbIX
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 250000


open Metric XXZ.AnnalsGibbs.Inversion
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {w : Prob.Weights ι}
    {U V S T : Set ℂ} {γ : ℝ} {f g : ∀ n, ι n → ℂ → ℂ}

def Comparison (w : Prob.Weights ι) (U : Set ℂ) (g : ℕ → Sigma ι → ℂ → ℂ) : Prop :=
  IsOpen U ∧ ∀ M T, IsCompact T → T ⊆ U →
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ y in Prob.large w, ∀ᵐ x ∂volume,
      x ∈ T → ‖g M y x‖ ≤ Real.exp (-(γ/2)*y.1)

theorem of_estimates (h : Estimates w.p f g V S γ)
    (hS : ∀ᵐ x ∂volume, x ∈ S) (ht : IsCompact T) (hv : T ⊆ V) :
    0 < γ ∧ ∀ᶠ y in Prob.large w, ∀ᵐ x ∂volume, x ∈ T →
      ‖g y.1 y.2 x‖ ≤ Real.exp (-(γ/2)*y.1) := by
  refine ⟨h.1.1,?_⟩
  filter_upwards [Prob.compact w g (fun n => Real.exp (-(γ/2)*n)) (h.2.2.2 T hv ht)]
    with y hy
  filter_upwards [hS] with x hx hT
  exact hy x ⟨hT,hx⟩

theorem of_control (h : Control w.p f V γ) (ht : IsCompact T) (hv : T ⊆ V) :
    0 < γ ∧ ∀ᶠ y in Prob.large w, ∀ᵐ x ∂volume, x ∈ T →
      ‖f y.1 y.2 x‖ ≤ Real.exp (-(γ/2)*y.1) := by
  refine ⟨h.1,?_⟩
  filter_upwards [Prob.compact w f (fun n => Real.exp (-(γ/2)*n)) (h.2.2 T hv ht)]
    with y hy
  exact ae_of_all _ hy

theorem open_of_bounds (h : ∀ T : Set ℂ, IsCompact T → T ⊆ U →
    ∃ V, IsOpen V ∧ T ⊆ V ∧ V ⊆ U) : IsOpen U := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨V,ho,hx',hv⟩ := h {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  exact mem_of_superset (ho.mem_nhds (hx' (mem_singleton _))) hv

theorem cover (ho : IsOpen U) :
    ∃ T : ℕ × ℕ → Set ℂ, (∀ j, IsCompact (T j)) ∧ (∀ j, T j ⊆ U) ∧
      ∀ x ∈ U, ∃ j, x ∈ T j := by
  obtain ⟨C,hc,hs,hu,_⟩ := ho.exists_iUnion_isClosed
  refine ⟨fun j => closedBall 0 j.1 ∩ C j.2,
    fun j => (isCompact_closedBall _ _).inter_right (hc j.2),
    fun j _ hx => hs j.2 hx.2,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, C n from hu.symm ▸ hx)
  obtain ⟨r,hr⟩ := exists_nat_gt (dist x 0)
  exact ⟨(r,n),mem_closedBall.mpr hr.le,hn⟩

variable {G : ℕ → Sigma ι → ℂ → ℂ} {b : ℕ → Sigma ι}

def Decay (U : Set ℂ) (G : ℕ → Sigma ι → ℂ → ℂ) (b : ℕ → Sigma ι) : Prop :=
  ∀ᵐ x ∂volume, x ∈ U → ∀ M, ∃ γ : ℝ, 0 < γ ∧
    ∀ᶠ n in atTop, ‖G M (b n) x‖ ≤ Real.exp (-(γ/2)*(b n).1)

theorem Comparison.tests (h : Comparison w U G) :
    ∃ F : (ℕ × ℕ × ℕ) → Sigma ι → Set ℂ, Small (Prob.large w) volume F ∧
      ∀ b, Passes volume F b → Decay U G b := by
  obtain ⟨T,ht,hs,hu⟩ := cover h.1
  choose δ hd using fun M j => h.2 M (T j) (ht j) (hs j)
  let F := fun (q : ℕ × ℕ × ℕ) (y : Sigma ι) =>
    {x | ¬ (x ∈ T q.2 → ‖G q.1 y x‖ ≤ Real.exp (-(δ q.1 q.2/2)*y.1))}
  refine ⟨F,?_,?_⟩
  · rintro ⟨M,j⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [(hd M j).2] with y hy
    exact (ae_iff.mp hy).symm
  intro b hb
  filter_upwards [hb] with x hx hU M
  obtain ⟨j,hj⟩ := hu x hU
  refine ⟨δ M j,(hd M j).1,?_⟩
  filter_upwards [hx (M,j)] with n hn
  exact (not_not.mp hn) hj

section
omit [∀ n, Fintype (ι n)]
theorem Decay.limits (h : Decay U G b) (hb : StrictMono (Sigma.fst ∘ b)) :
    ∀ᵐ x ∂volume, x ∈ U → ∀ M,
      Tendsto (fun n => 1 + G M (b n) x) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, 1 + G M (b n) x ≠ 0 := by
  filter_upwards [h] with x hx hu M
  obtain ⟨δ,hd,hh⟩ := hx hu M
  have ht : Tendsto (fun n => ((b n).1:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hb.tendsto_atTop
  have hs := Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.const_mul_atTop (half_pos hd))
  have hg : Tendsto (fun n => G M (b n) x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hs
    simpa only [Function.comp_apply,neg_mul] using hh
  have hm : Tendsto (fun n => 1 + G M (b n) x) atTop (𝓝 1) := by
    simpa only [add_zero] using hg.const_add 1
  exact ⟨hm,hm.eventually (eventually_ne_nhds one_ne_zero)⟩


theorem Decay.congr {G' : ℕ → Sigma ι → ℂ → ℂ} (h : Decay U G b)
    (he : ∀ᵐ x ∂volume, x ∈ U → ∀ M y, G M y x = G' M y x) : Decay U G' b := by
  filter_upwards [h,he] with x hx hy hu M
  obtain ⟨γ,hγ,hb⟩ := hx hu M
  refine ⟨γ,hγ,?_⟩
  filter_upwards [hb] with n hn
  rwa [← hy hu]

theorem Decay.log (h : Decay U G b) (hb : StrictMono (Sigma.fst ∘ b)) :
    ∀ᵐ x ∂volume, x ∈ U → ∀ M, Tendsto
      (fun n => Real.log ‖1 + G M (b n) x‖ / (b n).1) atTop (𝓝 0) := by
  filter_upwards [h.limits hb] with x hx hu M
  have ht : Tendsto (fun n => ((b n).1:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hb.tendsto_atTop
  exact ((hx hu M).1.norm.log (norm_ne_zero_iff.mpr one_ne_zero)).div_atTop ht

theorem Decay.nonzero (h : Decay U G b) (hb : StrictMono (Sigma.fst ∘ b))
    (hu : volume U ≠ 0) (M : ℕ) : ∀ᶠ n in atTop, (fun x => 1 + G M (b n) x) ≠ 0 := by
  obtain ⟨x,hx,ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hu
    (Eventually.filter_mono ae_restrict_le (h.limits hb))
  filter_upwards [(ht hx M).2] with n hn he
  exact hn (congrFun he x)

end

#print axioms XXZ.StringsIX.ProbIX.of_estimates
#print axioms XXZ.StringsIX.ProbIX.of_control
#print axioms XXZ.StringsIX.ProbIX.open_of_bounds
#print axioms XXZ.StringsIX.ProbIX.cover
#print axioms XXZ.StringsIX.ProbIX.Comparison.tests
#print axioms XXZ.StringsIX.ProbIX.Decay.limits
#print axioms XXZ.StringsIX.ProbIX.Decay.congr
#print axioms XXZ.StringsIX.ProbIX.Decay.log
#print axioms XXZ.StringsIX.ProbIX.Decay.nonzero
end XXZ.StringsIX.ProbIX
end
