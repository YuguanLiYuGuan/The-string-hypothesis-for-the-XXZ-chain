import AnnalsGibbs.ClaudeTBATargetL

/-!
(1.6) for Δ > 1.  The measure lives on the cylinder ℂ/2πℤ with its two ends; the finite part is
identified with the string measure and the two ends carry no mass if ν = Σ_j j∫ρ_j.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis

section PhiGen
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {M : Model X μ} {Γ : Chars X μ} {h : Heights M Γ} {m : Measure (X × ℝ)} [IsFiniteMeasure m]

/-- 𝓗(x-x',r₁) - 𝓗(x-x',r₂) is integrable in (x,(x',v)) if r₁, r₂ are positive continuous functions of
(x',v) with bounded difference. -/
theorem Heights.int_prod (J : h.Joint) {r₁ r₂ : X × ℝ → ℝ} (c₁ : Continuous r₁) (c₂ : Continuous r₂)
    (h1 : ∀ᵐ p ∂m, 0 < r₁ p) (h2 : ∀ᵐ p ∂m, 0 < r₂ p) {C : ℝ} (hC : ∀ p, |r₁ p - r₂ p| ≤ C) :
    Integrable (fun q : X × (X × ℝ) => h.U (q.1 - q.2.1) (r₁ q.2) - h.U (q.1 - q.2.1) (r₂ q.2)) (μ.prod m) := by
  set S : Set (X × (X × ℝ)) := {q | 0 < r₁ q.2 ∧ 0 < r₂ q.2} with hS
  have a1 : IsOpen {q : X × (X × ℝ) | 0 < r₁ q.2} := isOpen_lt continuous_const (c₁.comp continuous_snd)
  have a2 : IsOpen {q : X × (X × ℝ) | 0 < r₂ q.2} := isOpen_lt continuous_const (c₂.comp continuous_snd)
  have hSo : IsOpen S := a1.inter a2
  have hm : ∀ᵐ q ∂(μ.prod m), q ∈ S := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hSo.measurableSet).2 (Eventually.of_forall fun x => ?_)
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  have hc : ContinuousOn (fun q : X × (X × ℝ) => h.U (q.1 - q.2.1) (r₁ q.2) - h.U (q.1 - q.2.1) (r₂ q.2)) S := by
    refine ContinuousOn.sub ?_ ?_
    · exact J.U_cont.comp (f := fun q : X × (X × ℝ) => (q.1 - q.2.1, r₁ q.2))
        (Continuous.continuousOn (by fun_prop)) fun q hq => ⟨mem_univ _, hq.1⟩
    · exact J.U_cont.comp (f := fun q : X × (X × ℝ) => (q.1 - q.2.1, r₂ q.2))
        (Continuous.continuousOn (by fun_prop)) fun q hq => ⟨mem_univ _, hq.2⟩
  have h3 := hc.aestronglyMeasurable (μ := μ.prod m) hSo.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem hm] at h3
  refine (integrable_prod_iff' h3).2 ⟨?_, ?_⟩
  · filter_upwards [h1, h2] with p hp1 hp2
    exact (Heights.D_tr J hp1 hp2).1.comp_sub_right p.1
  · have hi : Integrable (fun p : X × ℝ => π * |r₁ p - r₂ p|) m := by
      refine (integrable_const (π * C)).mono' (by fun_prop) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hC p) Real.pi_pos.le
    refine hi.congr ?_
    filter_upwards [h1, h2] with p hp1 hp2
    rw [← Heights.D_abs J hp1 hp2]
    exact (integral_sub_right_eq_self (fun x => abs (h.U x (r₁ p) - h.U x (r₂ p))) p.1).symm

end PhiGen

/-- Conjugation on the cylinder with its two ends. -/
def conjCyl : Cyl → Cyl := Sum.map (fun p => (p.1, -p.2)) (!·)

theorem meas_conjCyl : Measurable conjCyl :=
  measurable_fun_sum (measurable_inl.comp (measurable_fst.prodMk measurable_snd.neg))
    (measurable_inr.comp Measurable.of_discrete)

theorem inl_emb : MeasurableEmbedding (Sum.inl : Circ × ℝ → Cyl) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs => measurableSet_inl_image.2 hs⟩

/-- The part of μ on the cylinder without its ends. -/
def mC (μ : Measure Cyl) : Measure (Circ × ℝ) := μ.comap Sum.inl

instance (μ : Measure Cyl) [IsFiniteMeasure μ] : IsFiniteMeasure (mC μ) := by
  refine ⟨?_⟩
  rw [mC, inl_emb.comap_apply]
  exact measure_lt_top _ _

theorem ends_meas (b : Bool) : MeasurableSet ({Sum.inr b} : Set Cyl) := by
  rw [← image_singleton]
  exact measurableSet_inr_image.2 (measurableSet_singleton b)

theorem cyl_split (μ : Measure Cyl) : μ = (mC μ).map Sum.inl +
    (μ {Sum.inr true} • Measure.dirac (Sum.inr true) + μ {Sum.inr false} • Measure.dirac (Sum.inr false)) := by
  have hd : ∀ b : Bool, μ.restrict {Sum.inr b} = μ {Sum.inr b} • Measure.dirac (Sum.inr b) := fun b => by
    ext s hs
    rw [Measure.restrict_apply hs, smul_apply, Measure.dirac_apply' _ hs]
    by_cases hb : Sum.inr b ∈ s
    · rw [inter_eq_right.2 (singleton_subset_iff.2 hb), indicator_of_mem hb]; simp
    · rw [inter_singleton_eq_empty.2 hb, indicator_of_notMem hb]; simp
  have hdis : Disjoint ({Sum.inr true} : Set Cyl) {Sum.inr false} := by simp
  have e : ({Sum.inr true} ∪ {Sum.inr false} : Set Cyl) = (range Sum.inl)ᶜ := by
    ext p
    rcases p with p | b
    · simp
    · cases b <;> simp
  rw [mC, inl_emb.map_comap, ← hd, ← hd, ← Measure.restrict_union hdis (ends_meas _), e]
  exact (Measure.restrict_add_restrict_compl inl_emb.measurableSet_range).symm

section
variable {μ : Measure Cyl} [IsFiniteMeasure μ]

theorem cyl_mass : μ.real univ = (mC μ).real univ + (μ.real {Sum.inr true} + μ.real {Sum.inr false}) := by
  have h1 : μ univ = mC μ univ + (μ {Sum.inr true} + μ {Sum.inr false}) := by
    conv_lhs => rw [cyl_split μ]
    simp [Measure.map_apply measurable_inl MeasurableSet.univ]
  rw [measureReal_def, h1, ENNReal.toReal_add (measure_ne_top _ _) (by finiteness),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rfl

theorem cyl_integral {g : Cyl → ℝ} (hg : Integrable (fun p => g (Sum.inl p)) (mC μ)) :
    Integrable g μ ∧ ∫ p, g p ∂μ = ∫ p, g (Sum.inl p) ∂(mC μ) +
      (μ.real {Sum.inr true} * g (Sum.inr true) + μ.real {Sum.inr false} * g (Sum.inr false)) := by
  haveI : MeasurableSingletonClass Cyl := ⟨fun p => by
    rcases p with p | b
    · rw [← image_singleton]; exact measurableSet_inl_image.2 (measurableSet_singleton p)
    · exact ends_meas b⟩
  have h0 : Integrable g ((mC μ).map Sum.inl) := inl_emb.integrable_map_iff.2 hg
  have h1 : ∀ b : Bool, Integrable g (μ {Sum.inr b} • Measure.dirac (Sum.inr b)) := fun b =>
    (integrable_dirac eNorm_lt_top).smul_measure (measure_ne_top _ _)
  have h2 := (h1 true).add_measure (h1 false)
  constructor
  · rw [cyl_split μ]; exact h0.add_measure h2
  · conv_lhs => rw [cyl_split μ]
    rw [integral_add_measure h0 h2, integral_add_measure (h1 true) (h1 false), inl_emb.integral_map,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    rfl

theorem mC_symm (hμ : μ.map conjCyl = μ) : (mC μ).map (fun p : Circ × ℝ => (p.1, -p.2)) = mC μ := by
  have hm : Measurable (fun p : Circ × ℝ => (p.1, -p.2)) := by fun_prop
  ext A hA
  rw [Measure.map_apply hm hA, mC, inl_emb.comap_apply, inl_emb.comap_apply]
  conv_rhs => rw [← hμ, Measure.map_apply meas_conjCyl (measurableSet_inl_image.2 hA)]
  congr 1
  ext p
  rcases p with p | b <;> simp [conjCyl]

theorem ends_eq (hμ : μ.map conjCyl = μ) : μ {Sum.inr true} = μ {Sum.inr false} := by
  conv_lhs => rw [← hμ, Measure.map_apply meas_conjCyl (ends_meas true)]
  congr 1
  ext p
  rcases p with p | b
  · simp [conjCyl]
  · cases b <;> simp [conjCyl]

end

/-- |𝓗(x,s) - s/2| is bounded for s ≥ 1. -/
theorem UCirc_bounded : ∃ C, 0 ≤ C ∧ ∀ s, 1 ≤ s → ∀ x, |UCirc x s - s/2| ≤ C := by
  have h1 : Real.exp (-1) < 1/2 := by
    rw [Real.exp_neg, ← one_div]
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  set c := (1/2 - Real.exp (-1)) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  refine ⟨|Real.log c / 2|, abs_nonneg _, fun s hs x => ?_⟩
  have hu := UCirc_le x s
  rw [abs_of_nonneg (by linarith : 0 ≤ s)] at hu
  have hl : Real.log c / 2 + s/2 ≤ UCirc x s := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    change _ ≤ UCirc (x : Circ) s
    rw [UCirc_coe, USin_eq]
    have h2 : c * Real.exp s ≤ (Real.cosh s - Real.cos x) / 2 := by
      have h3 : 1 ≤ Real.exp (-1) * Real.exp s := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have h4 : Real.exp s / 2 ≤ Real.cosh s := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-s)]
      have h5 := Real.cos_le_one x
      rw [hc]; nlinarith
    have h6 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul hc0.ne' (Real.exp_pos s).ne', Real.log_exp] at h6
    linarith
  rw [abs_of_nonpos (by linarith)]
  exact (by linarith : -(UCirc x s - s/2) ≤ -(Real.log c / 2)).trans (neg_le_abs _)

section
variable {Δ : ℝ} (hΔ : 1 < Δ)

/-- At a height without mass the potential converges absolutely at almost every rapidity. -/
theorem circ_ae_int (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] {u : ℝ} (hu : ∀ᵐ p ∂m, p.2 ≠ u) :
    ∀ᵐ x : Circ, Integrable (fun p => kerCyl x u (Sum.inl p)) m := by
  obtain ⟨C, hC0, hC⟩ := UCirc_bounded
  have h2Δ : (1:ℝ) < 2 := by norm_num
  have J := circJoint h2Δ
  have h1 := (Heights.int_prod (m := m) J (r₁ := fun p => |u - p.2|) (r₂ := fun p => |u - p.2| + 1)
    (by fun_prop) (by fun_prop) (hu.mono fun p hp => abs_pos.2 (sub_ne_zero.2 hp.symm))
    (Eventually.of_forall fun p => by positivity) (C := 1) (fun p => by
      rw [sub_add_cancel_left, abs_neg, abs_one])).prod_right_ae
  filter_upwards [h1] with x hx
  have hc : Continuous fun p : Circ × ℝ => UCirc (x - p.1) (|u - p.2| + 1) :=
    J.U_cont.comp_continuous (f := fun p : Circ × ℝ => (x - p.1, |u - p.2| + 1)) (by fun_prop)
      fun p => ⟨mem_univ _, by change (0:ℝ) < |u - p.2| + 1; positivity⟩
  have h2 : Integrable (fun p : Circ × ℝ => UCirc (x - p.1) (|u - p.2| + 1) - (|p.2| / 2 - Real.log 2)) m := by
    refine (integrable_const (C + (1 + |u|)/2 + Real.log 2)).mono'
      (hc.sub (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have h3 := abs_le.1 (hC (|u - p.2| + 1) (by linarith [abs_nonneg (u - p.2)]) (x - p.1))
    have h4 := abs_le.1 (abs_abs_sub_abs_le_abs_sub (u - p.2) (-p.2))
    rw [abs_neg, sub_neg_eq_add, sub_add_cancel] at h4
    have h5 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    have h6 := abs_nonneg u
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  refine (hx.add h2).congr (Eventually.of_forall fun p => ?_)
  change (UCirc (x - p.1) |u - p.2| - UCirc (x - p.1) (|u - p.2| + 1)) +
    (UCirc (x - p.1) (|u - p.2| + 1) - (|p.2| / 2 - Real.log 2)) = UCirc (x - p.1) (u - p.2) - (|p.2| / 2 - Real.log 2)
  rw [UCirc_abs]; ring

variable {μ : Measure Cyl} [IsFiniteMeasure μ]

/-- V(x+iu₁) - V(x+iu₂); the contributions of the two ends cancel. -/
theorem circ_V_sub (hμ : μ.map conjCyl = μ) {u₁ u₂ : ℝ} (h1 : ∀ᵐ p ∂(mC μ), p.2 ≠ u₁)
    (h2 : ∀ᵐ p ∂(mC μ), p.2 ≠ u₂) :
    ∀ᵐ x : Circ, VC μ x u₁ - VC μ x u₂ = (circHeights Δ hΔ).W (mC μ) u₁ u₂ x := by
  filter_upwards [circ_ae_int (mC μ) h1, circ_ae_int (mC μ) h2] with x a1 a2
  have he : μ.real {Sum.inr true} = μ.real {Sum.inr false} := by
    rw [measureReal_def, measureReal_def, ends_eq hμ]
  have e : ∀ p : Circ × ℝ, kerCyl x u₁ (Sum.inl p) - kerCyl x u₂ (Sum.inl p) =
      (circHeights Δ hΔ).Phi u₁ u₂ x p := by
    intro p
    change (UCirc (x - p.1) (u₁ - p.2) - (|p.2| / 2 - Real.log 2)) -
      (UCirc (x - p.1) (u₂ - p.2) - (|p.2| / 2 - Real.log 2)) =
      UCirc (x - p.1) |u₁ - p.2| - UCirc (x - p.1) |u₂ - p.2|
    rw [UCirc_abs, UCirc_abs]; ring
  have b : ∀ u : ℝ, μ.real {Sum.inr true} * kerCyl x u (Sum.inr true) +
      μ.real {Sum.inr false} * kerCyl x u (Sum.inr false) = 0 := by
    intro u
    change μ.real {Sum.inr true} * (-u/2) + μ.real {Sum.inr false} * (u/2) = 0
    rw [he]; ring
  unfold VC
  rw [(cyl_integral a1).2, (cyl_integral a2).2, b, b, add_zero, add_zero, ← integral_sub a1 a2]
  exact integral_congr_ae (Eventually.of_forall e)

variable {H ρ : ℕ → Circ → ℝ} {I : ℕ → Circ → ℝ → ℝ}

/-- (1.6) for Δ > 1 with the mass at the ends. -/
theorem circ_target (hμ : μ.map conjCyl = μ) (hν : μ.real univ ≤ 1/2)
    (D : Densities (circleModel Δ hΔ) H ρ) (hH : ∀ n, BM (H (n+1))) (hp : ∀ n x, 0 < H (n+1) x)
    (hlow : ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x, c / (j:ℝ) ≤ H j x)
    (hI : (circHeights Δ hΔ).Momentum H I)
    (hP : ∀ᵐ p ∂((volume : Measure Circ).prod (volume.restrict (Ioo (0:ℝ) (Real.arcosh Δ)))),
      (circHeights Δ hΔ).Propagates (VC μ) I p.1 p.2) :
    μ = target volume (Real.arcosh Δ) ρ (fun x v => (Sum.inl (x, v) : Cyl)) +
      (μ {Sum.inr true} • Measure.dirac (Sum.inr true) + μ {Sum.inr false} • Measure.dirac (Sum.inr false)) ∧
    μ.real univ = (∑' j : ℕ, (j:ℝ) * ∫ x, ρ j x) + (μ.real {Sum.inr true} + μ.real {Sum.inr false}) := by
  set t := Real.arcosh Δ with ht
  have hm : mC μ = strM volume t ρ := by
    refine Heights.identify (h := circHeights Δ hΔ) (circJoint hΔ) D hH hI (mC_symm hμ) fun n => ?_
    have h1 : ∀ᵐ y ∂(volume.restrict (Ioo (0:ℝ) t)), ∀ᵐ x : Circ,
        (circHeights Δ hΔ).Propagates (VC μ) I x y ∧ (circHeights Δ hΔ).Propagates (VC μ) I x (t - y) :=
      ae_iter (P := fun p : Circ × ℝ => (circHeights Δ hΔ).Propagates (VC μ) I p.1 p.2 ∧
        (circHeights Δ hΔ).Propagates (VC μ) I p.1 (t - p.2)) (hP.and (ae_reflect hP))
    have h2 := (measurePreserving_add_left (volume : Measure ℝ) (((n+1 : ℕ):ℝ) * t)).quasiMeasurePreserving.ae
      (Heights.ae_height (mC μ))
    have h3 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (((n+1 : ℕ):ℝ) * t)).quasiMeasurePreserving.ae
      (Heights.ae_height (mC μ))
    change ∀ᵐ y ∂(volume.restrict (Ioo (0:ℝ) t)), ∀ᵐ x : Circ,
      I (n+2) x y = (circHeights Δ hΔ).W (mC μ) (((n+1 : ℕ):ℝ) * t + y) (((n+1 : ℕ):ℝ) * t - y) x
    filter_upwards [h1, ae_restrict_of_ae h2, ae_restrict_of_ae h3, ae_restrict_mem measurableSet_Ioo]
      with y a1 a2 a3 a4
    filter_upwards [a1, circ_V_sub hΔ hμ a2 a3] with x b1 b2
    have h4 := circ_E_zero hΔ hν hH hp hlow hI a4.1 a4.2 b1.1 b1.2 (n₀ := n+1) (by omega)
    rw [← b2]
    unfold Heights.E at h4
    change I (n+2) x y - VC μ x (((n+1 : ℕ):ℝ) * t + y) + VC μ x (((n+1 : ℕ):ℝ) * t - y) = 0 at h4
    linarith
  constructor
  · conv_lhs => rw [cyl_split μ, hm]
    congr 1
    exact strM_map (pt := fun x v => (Sum.inl (x, v) : Cyl)) t ρ measurable_inl
  · rw [cyl_mass, hm, strM_real D.intρ D.nonneg D.summ]

/-- **(1.6) for Δ > 1.**  Let l, T be the solution of (4.2)-(4.4), H = q T and ρ = T - H, let I satisfy
(4.14), and let μ be a conjugation invariant measure on the cylinder with its two ends, of mass
ν = Σ_j j∫ρ_j, whose potential V has the property of Lemma 5.2 almost everywhere.  Then
μ = Σ_j Σ_{k=1}^j (x ↦ x + iθ_{j,k})_*(ρ_j dx), θ_{j,k} = (2k-j-1)t, t = arcosh Δ, without mass at the
ends. -/
theorem strings_easyAxis {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    (hI : (circHeights Δ hΔ).Momentum (holes l T) I) (hμ : μ.map conjCyl = μ)
    (hν : μ.real univ = densityTBA volume (holes l T) T)
    (hP : ∀ᵐ p ∂((volume : Measure Circ).prod (volume.restrict (Ioo (0:ℝ) (Real.arcosh Δ)))),
      (circHeights Δ hΔ).Propagates (VC μ) I p.1 p.2) :
    μ = target volume (Real.arcosh Δ) (fun j x => T j x - holes l T j x)
      (fun x v => (Sum.inl (x, v) : Cyl)) := by
  have hlow := lemma_4_2_easyAxis hΔ hl hT
  have C : Competitor volume (circleModel Δ hΔ).S.s (holes l T) T :=
    equilibrium_competitor (circleModel Δ hΔ) hl hT
  have hd := holes_data (circleModel Δ hΔ) hl hT
  obtain ⟨e1, e2⟩ := densityTBA_eq C
  obtain ⟨h1, h2⟩ := circ_target hΔ hμ (by rw [hν]; exact e2) (Densities.of_competitor C)
    hd.1 hd.2 hlow hI hP
  have p1 := measureReal_nonneg (μ := μ) (s := {Sum.inr true})
  have p2 := measureReal_nonneg (μ := μ) (s := {Sum.inr false})
  rw [← e1, ← hν] at h2
  have h3 : μ {Sum.inr true} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by linarith)
  have h4 : μ {Sum.inr false} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by linarith)
  rw [h3, h4, zero_smul, zero_smul, add_zero, add_zero] at h1
  exact h1

/-- At z = 0 the condition ν = Σ_j j∫ρ_j follows from ν ≤ 1/2. -/
theorem strings_easyAxis_zero {b : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b 0 l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    (hI : (circHeights Δ hΔ).Momentum (holes l T) I) (hμ : μ.map conjCyl = μ)
    (hν : μ.real univ ≤ 1/2)
    (hP : ∀ᵐ p ∂((volume : Measure Circ).prod (volume.restrict (Ioo (0:ℝ) (Real.arcosh Δ)))),
      (circHeights Δ hΔ).Propagates (VC μ) I p.1 p.2) :
    μ = target volume (Real.arcosh Δ) (fun j x => T j x - holes l T j x)
      (fun x v => (Sum.inl (x, v) : Cyl)) := by
  refine strings_easyAxis hΔ hl hT hI hμ ?_ hP
  have hlow := lemma_4_2_easyAxis hΔ hl hT
  have C : Competitor volume (circleModel Δ hΔ).S.s (holes l T) T :=
    equilibrium_competitor (circleModel Δ hΔ) hl hT
  have hd := holes_data (circleModel Δ hΔ) hl hT
  obtain ⟨e1, e2⟩ := densityTBA_eq C
  obtain ⟨_, h2⟩ := circ_target hΔ hμ hν (Densities.of_competitor C) hd.1 hd.2 hlow hI hP
  have e3 : densityTBA volume (holes l T) T = 1/2 := density_zero (circleModel Δ hΔ) hl hT
  rw [← e1, e3] at h2
  have p1 := measureReal_nonneg (μ := μ) (s := {Sum.inr true})
  have p2 := measureReal_nonneg (μ := μ) (s := {Sum.inr false})
  rw [e3]; linarith

end

#print axioms strings_easyAxis
#print axioms strings_easyAxis_zero
end XXZ.AnnalsGibbs.TBA.Axis
