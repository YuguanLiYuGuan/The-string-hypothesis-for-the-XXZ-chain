import XXZ.PhaseFourLineParent
import XXZ.PhaseFourLineFormula
/-! Step 70 §6. Uniform separation of the limiting logarithmic heights. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace XXZ.Step70.Angular
open Angles Fusion Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 650000


variable {μ : Measure Cylinder} {a x : ℝ} {p k b q : ℤ} {θ : CircleAngle}

lemma nearby (hn : Nearest (score a θ) k b) :
    ∀ᶠ φ in 𝓝 θ, Nearest (score a φ) k b := by
  unfold Nearest
  rw [eventually_all_finite (Set.finite_uIcc b k)]
  intro j hj
  by_cases h : j=k
  · exact Eventually.of_forall fun _ hk => (hk h).elim
  exact ((score_cont a k).continuousAt.eventually_lt (score_cont a j).continuousAt
    (hn j hj h)).mono fun _ he _ => he

lemma generic_limit (hi : Irrational a) {f g : CircleAngle → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᶠ φ in 𝓝 θ, Geometry (score a φ) → f φ ≤ g φ) : f θ ≤ g θ := by
  by_contra! hl
  obtain ⟨S,hS,hopen,hθ⟩ := mem_nhds_iff.mp (h.and
    (hg.continuousAt.eventually_lt hf.continuousAt hl))
  obtain ⟨y,hy,hg⟩ := (Measure.dense_of_ae (score_generic hi)).exists_mem_open hopen ⟨θ,hθ⟩
  exact (hS hg).2.not_ge ((hS hg).1 hy)

lemma bracket (hi : Irrational a) (hk : 0 < score a θ k) :
    ∃ p q : ℤ, p < k ∧ k < q ∧ score a θ p < score a θ k ∧ score a θ q < score a θ k := by
  obtain ⟨w,h₁,h₂⟩ := return_left hi (θ+k • turn a) hk
  obtain ⟨q,h₃,h₄⟩ := return_right hi θ hk k
  refine ⟨w+k,q,by omega,h₃,?_,h₄⟩
  rwa [←score_shift a θ (w+k) k,add_sub_cancel_right]

lemma compare_off (hi : Irrational a) (hu : Continuous (fun z : Cylinder => U μ z.1 z.2))
    (hs : Shifts μ a) (hp : p < k) (hq : k < q)
    (h₁ : score a θ p < score a θ k) (h₂ : score a θ q < score a θ k)
    (hb : Nearest (score a θ) k b) {d : ℝ} (hd : Margin a p q d) (hx : x ≠ 0) :
    d * (field x a θ k - field x a θ b) ≤ level μ x a θ k - level μ x a θ b := by
  refine generic_limit hi
    (continuous_const.mul ((field_cont hx a k).sub (field_cont hx a b)))
    ((level_cont hu hx a k).sub (level_cont hu hx a b)) ?_
  filter_upwards [nearby hb,
    (score_cont a p).continuousAt.eventually_lt (score_cont a k).continuousAt h₁,
    (score_cont a q).continuousAt.eventually_lt (score_cont a k).continuousAt h₂]
      with φ hφ hl hr hg
  exact long_step hg.1 (hs φ hg.1 x hx) (rotated_gaps (one_lt_cosh.mpr hx) a φ)
    (field_ranked hx _ _) hd hp hq hl hr hφ

lemma compare_away (hi : Irrational a) (hu : Continuous (fun z : Cylinder => U μ z.1 z.2))
    (hs : Shifts μ a) (hb : Nearest (score a θ) k b) (hne : b ≠ k) (hp : 0 < score a θ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, x ≠ 0 → c / cosh x ≤ level μ x a θ k - level μ x a θ b := by
  obtain ⟨p,q,hp,hq,h₁,h₂⟩ := bracket hi hp
  obtain ⟨d,hd,hg⟩ := positive_margin a p q
  have ht := hb b left_mem_uIcc hne
  have hw := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ score a θ k from norm_nonneg _)
    (score_pi a θ b) ht
  refine ⟨d*((cos (score a θ k)-cos (score a θ b))/2),mul_pos hd (half_pos (sub_pos.mpr hw)),?_⟩
  intro x hx
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (field_drop hx θ ht) hd.le).trans
    (compare_off hi hu hs hp hq h₁ h₂ hb hg hx)

lemma compare_weak (hi : Irrational a) (hu : Continuous (fun z : Cylinder => U μ z.1 z.2))
    (hs : Shifts μ a) (hb : Nearest (score a θ) k b) (hne : b ≠ k) (hx : x ≠ 0) :
    level μ x a θ b ≤ level μ x a θ k := by
  refine generic_limit hi (level_cont hu hx a b) (level_cont hu hx a k) ?_
  filter_upwards [nearby hb] with φ hφ hg
  obtain ⟨c,hc,hh⟩ := compare_away hi hu hs hφ hne (hg.2.1 k)
  exact sub_nonneg.mp ((div_pos hc (cosh_pos _)).le.trans (hh x hx))

lemma uniq_origin (hi : Irrational a) (h : score a θ k = 0) (hb : b ≠ k) :
    0 < score a θ b := by
  have h₀ := AddCircle.denseRange_zsmul_iff.mp (dense_irr hi)
  refine lt_of_le_of_ne (norm_nonneg _) ?_
  intro hh
  have he : k • turn a=b • turn a :=
    add_left_cancel ((norm_eq_zero.mp h).trans (norm_eq_zero.mp hh.symm).symm)
  have hu : (k-b) • turn a = 0 := by rw [sub_smul,he,sub_self]
  apply hb
  symm
  simpa [h₀,sub_eq_zero] using (addOrderOf_dvd_iff_zsmul_eq_zero.mpr hu)

lemma intermediate (hi : Irrational a) (hk : score a θ k = 0) (hne : b ≠ k) :
    ∃ j : ℤ, j ≠ k ∧ b ≠ j ∧ Nearest (score a θ) j b := by
  classical
  have hb := uniq_origin hi hk hne
  have h : ∃ q : ℤ, score a θ q < score a θ b ∧ k ∉ uIcc b q := by
    rcases lt_or_gt_of_ne hne with h|h
    · obtain ⟨w,hw,hq⟩ := return_left hi (θ+b • turn a) hb
      refine ⟨w+b,?_,by rw [mem_uIcc];omega⟩
      rwa [←score_shift a θ (w+b) b,add_sub_cancel_right]
    obtain ⟨w,hw,hq⟩ := return_right hi θ hb b
    exact ⟨w,hq,by rw [mem_uIcc];omega⟩
  obtain ⟨q,hq,hkq⟩ := h
  let I := (Finset.Icc (min b q) (max b q)).filter fun i => score a θ i < score a θ b
  have hI : I.Nonempty := ⟨q,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨min_le_right _ _,le_max_right _ _⟩,hq⟩⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image I (fun i => |i-b|) hI
  obtain ⟨hji,hjs⟩ := Finset.mem_filter.mp hj
  have ht := Finset.mem_Icc.mp hji
  have hbj : b ≠ j := (ne_of_apply_ne _ hjs.ne).symm
  refine ⟨j,fun he => hkq (he ▸ show j ∈ uIcc b q from ht),hbj,?_⟩
  intro i h₁ h₂
  rw [mem_uIcc] at h₁
  have hd : |i-b| < |j-b| := by
    simp only [abs_eq_max_neg];omega
  by_contra! h₃
  exact hd.not_ge (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),h₃.trans_lt hjs⟩))

theorem strict_comparison (hi : Irrational a) (hu : Continuous (fun z : Cylinder => U μ z.1 z.2))
    (hs : Shifts μ a) : StrictComparison μ a := by
  intro θ b k hne hb
  have h : 0 ≤ score a θ k := norm_nonneg _
  rcases lt_or_eq_of_le h with ht|ht
  · exact compare_away hi hu hs hb hne ht
  obtain ⟨j,hj,hb',hm⟩ := intermediate hi ht.symm hne
  have ha : Nearest (score a θ) k j := fun w _ hw =>
    ht ▸ uniq_origin hi ht.symm hw
  obtain ⟨c,hc,hh⟩ := compare_away hi hu hs hm hb' (uniq_origin hi ht.symm hj)
  exact ⟨c,hc,fun x hx => (hh x hx).trans
    (sub_le_sub (compare_weak hi hu hs ha hj hx) le_rfl)⟩

theorem strict_sample {s : Samples} {ν : FiniteMeasure Cylinder} {c : NNReal}
    (hi : Irrational a) (hv : shadow (ν:Measure Cylinder) c) (hs : s.obeys a)
    (hu : Tendsto s.u atTop (𝓝 a)) (hr : Tendsto s.roots atTop (𝓝 ν)) :
    StrictComparison (ν:Measure Cylinder) a :=
  strict_comparison hi hv.cont (sample_shifts hs hu hr hv)

theorem strict_reference (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (hs : Samples.Reference a) :
    StrictComparison (candidate a) a := by
  obtain ⟨t,ht,hu,ν,hν,hr⟩ := hs
  obtain ⟨c,hc⟩ := shadow_candidate ha hi
  rw [←hν] at hc ⊢
  exact strict_sample hi hc ht hu hr

end XXZ.Step70.Angular

namespace XXZ.Step65.Station
open Step33 Step37 Step37.FcWronskian Step70 Step70.Termwise Step70.Shift Step70.Angles
open Harmonic Fusion
variable {a c : ℝ} {u : ℕ → ℝ}
  (s : ∀ n, Physical.Data n (u n)) (r : ∀ n, Word n)

theorem strict_of_orders (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a)
    (hu : Tendsto u atTop (𝓝 a)) (hm : ∀ n, u n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (u n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, admissible c n (u n))
    (h : ∀ᵐ x : ℝ, AdjacentOrders s r x a) :
    Angular.StrictComparison (candidate a) a := by
  apply Angular.strict_reference ha hi
  exact ⟨sample s r,sample_relations s r hi hu hm hi' h,hu,
    roots_of_orders s r ha hi hu hm hi' hc ht h⟩

end XXZ.Step65.Station
end
