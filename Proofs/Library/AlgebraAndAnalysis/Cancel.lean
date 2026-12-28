import XXZ.Paper93BMixed
import XXZ.Paper93BRetained

/-! §8.6. Remove the extra assumptions of continuity and integrability of
the transform by convolution with smooth, compactly supported functions.
The limiting energies themselves are taken on the positive half-line. -/
noncomputable section
open Real Set MeasureTheory Filter ContinuousLinearMap
open scoped Convolution FourierTransform Topology ContDiff
namespace XXZ.Paper93B.Mixed
open Step70.Angles

variable {p s : ℕ} {ξ : ℝ → ℝ}

private def φ (n : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨(1/((n:ℝ)+1))/2,1/((n:ℝ)+1),by positivity,half_lt_self (by positivity)⟩

private def approx (ξ : ℝ → ℝ) (n : ℕ) := ((φ n).normed volume ⋆[lsmul ℝ ℝ] ξ)

private theorem continuous_approx (h : AxisDensity ξ) (n : ℕ) : Continuous (approx ξ n) :=
  (φ n).hasCompactSupport_normed.continuous_convolution_left _ (φ n).continuous_normed
    h.integrable.locallyIntegrable

private theorem approx_even (h : AxisDensity ξ) (n : ℕ) (x : ℝ) :
    approx ξ n (-x) = approx ξ n x := by
  simp only [approx,convolution,lsmul_apply,smul_eq_mul]
  rw [← integral_neg_eq_self (fun y => (φ n).normed volume y * ξ (-x-y))]
  simp only [ContDiffBump.normed_neg,show ∀ y : ℝ, -x - -y = -(x-y) by intro y; ring,h.even]

private theorem approx_ae (h : AxisDensity ξ) :
    ∀ᵐ x, Tendsto (fun n => approx ξ n x) atTop (𝓝 (ξ x)) := by
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ:=φ) (K:=2)
    tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun n => by simp only [φ]; linarith) h.integrable.locallyIntegrable

private theorem approx_bound {C : ℝ} (hc : ∀ x, |ξ x| ≤ C*exp (-|x|)) (n : ℕ) (x : ℝ) :
    |approx ξ n x| ≤ C*exp 1 * exp (-|x|) := by
  have hc₀ : 0 ≤ C := by simpa using (abs_nonneg _).trans (hc 0)
  let B := C*exp 1 * exp (-|x|)
  have hi : Integrable (fun y => (φ n).normed volume y * B) := (φ n).integrable_normed.mul_const B
  rw [← Real.norm_eq_abs,approx,convolution]
  have h : ∀ᵐ y, ‖lsmul ℝ ℝ ((φ n).normed volume y) (ξ (x-y))‖ ≤ (φ n).normed volume y * B := by
    refine Eventually.of_forall fun y => ?_
    rw [lsmul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg ((φ n).nonneg_normed y)]
    by_cases hy : (φ n).normed volume y = 0
    · simp [hy]
    have hv : y ∈ Function.support ((φ n).normed volume) := hy
    rw [ContDiffBump.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at hv
    have hy' : |y| ≤ 1 := by
      refine hv.le.trans ?_
      change 1/((n:ℝ)+1) ≤ 1
      exact (div_le_one (by positivity)).mpr (by simp)
    refine mul_le_mul_of_nonneg_left ((hc _).trans ?_) ((φ n).nonneg_normed y)
    unfold B
    rw [mul_assoc,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hc₀
    linarith [abs_sub_abs_le_abs_sub x y]
  simpa only [integral_mul_const,ContDiffBump.integral_normed,one_mul] using
    norm_integral_le_of_norm_le hi h

private theorem approx_axis (h : AxisDensity ξ) (n : ℕ) : AxisDensity (approx ξ n) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨(φ n).integrable_normed.integrable_convolution _ h.integrable,
    (continuous_approx h n).measurable,approx_even h n,⟨_,approx_bound hC n⟩⟩

private theorem bump_profile (n : ℕ) : InvertibleProfile ((φ n).normed volume) := by
  let f := (φ n).normed volume
  have hf : Integrable f := (φ n).integrable_normed
  have he : ∀ x, f (-x) = f x := (φ n).normed_neg
  have hc : HasCompactSupport (fun x => (f x:ℂ)) :=
    HasCompactSupport.comp_left ((φ n).hasCompactSupport_normed (μ:=volume)) Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ (fun x => (f x:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((φ n).contDiff_normed (μ:=volume))
  let F := hc.toSchwartzMap hd
  have hi : Integrable (𝓕 (fun x => (f x:ℂ))) := (𝓕 F).integrable
  have hπ : (2*π)⁻¹ ≠ (0:ℝ) := by positivity
  refine ⟨hf,(φ n).continuous_normed,?_⟩
  refine (hi.comp_mul_left' hπ).norm.mono' (cosineTransform_continuous hf).aestronglyMeasurable ?_
  refine Eventually.of_forall fun a => ?_
  change ‖cosineTransform f a‖ ≤ ‖𝓕 (fun x => (f x:ℂ)) ((2*π)⁻¹*a)‖
  rw [cosineTransform_fourier hf he,mul_inv_cancel_left₀ (by positivity),Complex.norm_real]

private theorem approx_profile (h : AxisDensity ξ) (n : ℕ) : InvertibleProfile (approx ξ n) := by
  let f := (φ n).normed volume
  have hf : Integrable f := (φ n).integrable_normed
  have he : ∀ x, f (-x) = f x := (φ n).normed_neg
  have hg := approx_axis h n
  have heq : (fun x => (approx ξ n x : ℂ)) =
      ((fun x => (f x:ℂ)) ⋆[lsmul ℂ ℂ] (fun x => (ξ x:ℂ))) := by
    ext x : 1
    simp only [approx,convolution,lsmul_apply,smul_eq_mul,← Complex.ofReal_mul,
      integral_complex_ofReal,f]
  have heq' : cosineTransform (approx ξ n) = fun a => cosineTransform f a * cosineTransform ξ a := by
    ext a
    have h₁ : Integrable (fun x => (f x:ℂ)) := hf.ofReal
    have h₂ : Integrable (fun x => (ξ x:ℂ)) := h.integrable.ofReal
    have hq := Real.fourier_smul_convolution_eq (E:=ℝ) (F₁:=ℂ) h₁ h₂ (a/(2*π))
    rw [← heq,cosineTransform_fourier hg.integrable hg.even,
      cosineTransform_fourier hf he,cosineTransform_fourier h.integrable h.even,smul_eq_mul,
      mul_div_cancel₀ a (by positivity : 2*π ≠ 0),← Complex.ofReal_mul,Complex.ofReal_inj] at hq
    exact hq
  refine ⟨hg.integrable,continuous_approx h n,?_⟩
  rw [heq']
  exact transform_mul_integrable (bump_profile n) h.integrable

private structure Approximation (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  meas : ∀ n, Measurable (f n)
  bound : ∃ C : ℝ, ∀ n x, |f n x| ≤ C*exp (-|x|)
  limit : ∀ᵐ x ∂positiveAxis, Tendsto (fun n => f n x) atTop (𝓝 (g x))

private theorem approx_data (h : AxisDensity ξ) : Approximation (approx ξ) ξ := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨fun n => (continuous_approx h n).measurable,⟨_,approx_bound hC⟩,
    ae_restrict_of_ae (approx_ae h)⟩

private theorem residual_data (hp : 0 < p) (hs : p < s) (h : AxisDensity ξ) (i : ℕ) :
    Approximation (fun n => (residual ((p:ℝ)/s) s (approx ξ n) i).density)
      (residual ((p:ℝ)/s) s ξ i).density := by
  have h₁ := (Merged.symmetric hp hs i).1
  obtain ⟨C,hC⟩ := h₁.bound
  have h₂ := approx_data h
  obtain ⟨D,hD⟩ := h₂.bound
  simp only [residual]
  split
  · exact ⟨fun _ => h₁.measurable,⟨_,fun _ => hC⟩,Eventually.of_forall fun _ => tendsto_const_nhds⟩
  refine ⟨fun n => h₁.measurable.sub (measurable_const.mul (h₂.meas n)),
    ⟨C+(1/2)*D,fun n x => ?_⟩,?_⟩
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),add_mul,mul_assoc]
    exact add_le_add (hC x) (mul_le_mul_of_nonneg_left (hD n x) (by norm_num))
  filter_upwards [h₂.limit] with x hx
  exact tendsto_const_nhds.sub (hx.const_mul _)

variable {f g : ℕ → ℝ → ℝ} {u v : ℝ → ℝ}

private theorem single (hf : Approximation f u) (θ : ℝ) :
    Tendsto (fun n => singleIntegral (f n) θ) atTop (𝓝 (singleIntegral u θ)) := by
  obtain ⟨C,hC⟩ := hf.bound
  unfold singleIntegral
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * weightedSingle x) ?_ ?_ (weightedSingle_integrable.restrict.const_mul _) ?_
  · refine Eventually.of_forall fun n => ((hf.meas n).mul ?_).aestronglyMeasurable
    unfold detX
    fun_prop
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_mul,weightedSingle]
    exact (mul_le_mul (hC n x) (logDetX_bound hx θ) (abs_nonneg _)
      ((abs_nonneg _).trans (hC n x))).trans_eq (by ring)
  filter_upwards [hf.limit] with x hx
  exact hx.mul_const _

private theorem double (hf : Approximation f u) (hg : Approximation g v)
    (K : ℝ × ℝ → ℝ) (hK : Measurable K) (B : ℝ)
    (hb : ∀ x y, 0 < x → 0 < y → x ≠ y → |K (x,y)| ≤ B*pairBound x y) :
    Tendsto (fun n => ∫ z, f n z.1 * g n z.2 * K z ∂positivePair) atTop
      (𝓝 (∫ z, u z.1 * v z.2 * K z ∂positivePair)) := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨D,hD⟩ := hg.bound
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => (C*D*B) * weightedPair z) ?_ ?_ (weightedPair_positive_integrable.const_mul _) ?_
  · exact Eventually.of_forall fun n =>
      ((((hf.meas n).comp measurable_fst).mul ((hg.meas n).comp measurable_snd)).mul
        hK).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [positivePair_ae] with z hz
    have h := mul_le_mul (hC n z.1) (hD n z.2) (abs_nonneg _) ((abs_nonneg _).trans (hC n z.1))
    rw [Real.norm_eq_abs,abs_mul,abs_mul,weightedPair]
    refine (mul_le_mul h (hb z.1 z.2 hz.1 hz.2.1 hz.2.2)
      (abs_nonneg _) (le_trans (by positivity) h)).trans_eq ?_
    ring
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.limit,
    Measure.quasiMeasurePreserving_snd.ae hg.limit] with z hx hy
  exact (hx.mul hy).mul_const _

private theorem pair (hf : Approximation f u) (hg : Approximation g v) (θ ψ : ℝ) :
    Tendsto (fun n => pairIntegral (f n) (g n) θ ψ) atTop (𝓝 (pairIntegral u v θ ψ)) := by
  refine double hf hg (fun z => logPair θ ψ z.1 z.2) (logPair_measurable θ ψ) 1 ?_
  exact fun _ _ hx hy he => (logPair_bound hx.le hy.le he θ ψ).trans_eq (one_mul _).symm

private theorem centre_limit (p : ℕ) (hs : 0 < s) (hf : AxisDensity ξ) :
    Tendsto (fun n => centre p s (approx ξ n)) atTop (𝓝 (centre p s ξ)) := by
  refine double (approx_data hf) (approx_data hf)
    (fun z => log |centerImage p s z.1-centerImage p s z.2|) ?_ (2*s) ?_
  · unfold centerImage
    fun_prop
  exact fun _ _ hx hy he => logCenter_bound p hs hx hy he

private theorem energy_limit (hp : 0 < p) (hs : p < s) (h : AxisDensity ξ) :
    let α := (p:ℝ)/s
    Tendsto (fun n => Merged.energy α s (residual α s (approx ξ n))) atTop
      (𝓝 (Merged.energy α s (residual α s ξ))) := by
  let α := (p:ℝ)/s
  let R := Merged.row α s
  let A n := residual α s (approx ξ n)
  let B := residual α s ξ
  have h₀ (i : ℕ) : Approximation (fun n => (A n i).density) (B i).density :=
    residual_data hp hs h i
  have h₁ (i : ℕ) :
      Tendsto (fun n => detSingle α (A n i)) atTop (𝓝 (detSingle α (B i))) :=
    (single (h₀ i) ((R i).endpoint α)).const_mul (2*((R i).len:ℝ))
  have h₂ (i j k l : ℕ) :
      Tendsto (fun n => detMemberPair α (A n i) (A n j) k l) atTop
        (𝓝 (detMemberPair α (B i) (B j) k l)) := by
    have H (θ : ℝ) := pair (h₀ i) (h₀ j) θ ((R j).member α l)
    exact ((((H ((R i).member α k + 2*(π*α))).add
        (H ((R i).member α k - 2*(π*α)))).div_const 2).sub
        (H ((R i).endpoint α + π*α))).sub (H ((R i).endpoint α - π*α))
  have h₃ (i j : ℕ) :
      Tendsto (fun n => detPair α (A n i) (A n j)) atTop (𝓝 (detPair α (B i) (B j))) :=
    tendsto_finsetSum (Finset.range (R i).len) fun k _ =>
      tendsto_finsetSum (Finset.range (R j).len) fun l _ => h₂ i j k l
  exact (tendsto_finsetSum (Finset.range (s+2)) fun i _ => h₁ i).add
    (tendsto_finsetSum (Finset.range (s+2)) fun i _ =>
      tendsto_finsetSum (Finset.range (s+2)) fun j _ => h₃ i j)

/-- Equality (lim-cancel) with the limiting rows specified by (fus-endmerge).
The only analytic requirements on the even centre density are measurability,
integrability and an exponential bound. No differentiability or Fourier
integrability is needed. -/
theorem cancellation (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (h : AxisDensity ξ) :
    Merged.energy ((p:ℝ)/s) s (residual ((p:ℝ)/s) s ξ) + (s:ℝ)/4*centre p s ξ =
      Merged.energy ((p:ℝ)/s) s (Merged.row ((p:ℝ)/s) s) := by
  have hl := (energy_limit hp hs h).add ((centre_limit p (hp.trans hs) h).const_mul ((s:ℝ)/4))
  refine tendsto_nhds_unique hl ?_
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (smooth hp hs hr (approx_axis h n) (approx_profile h n)).symm)

open scoped ENNReal

/-- The positive coordinate x is counted once, with measure ξ(x) dx.
The map l_s is the signed real map in (fus-Lambda). -/
def push (p s : ℕ) (ξ : ℝ → ℝ) : Measure ℝ :=
  Measure.map (centerImage p s) (positiveAxis.withDensity fun x => ENNReal.ofReal (ξ x))

def logarithmicEnergy (ν : Measure ℝ) :=
  ∫ z : ℝ × ℝ, log |z.1-z.2| ∂(ν.prod ν)

theorem push_energy (p s : ℕ) (h : AxisDensity ξ) (hn : ∀ᵐ x ∂positiveAxis, 0 ≤ ξ x) :
    logarithmicEnergy (push p s ξ) = centre p s ξ := by
  have hm : Measurable (centerImage p s) := by unfold centerImage; fun_prop
  have hd : Measurable (fun x => ENNReal.ofReal (ξ x)) := h.measurable.ennreal_ofReal
  have hlog : Measurable (fun z : ℝ × ℝ => log |z.1-z.2|) := by fun_prop
  have hprod : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (ξ z.1) *
      ENNReal.ofReal (ξ z.2)) := (hd.comp measurable_fst).mul (hd.comp measurable_snd)
  rw [logarithmicEnergy,push,Measure.map_prod_map _ _ hm hm,
    integral_map (hm.prodMap hm).aemeasurable hlog.aestronglyMeasurable,prod_withDensity hd hd,
    integral_withDensity_eq_integral_toReal_smul
      hprod (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top),centre]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn,
    Measure.quasiMeasurePreserving_snd.ae hn] with z h₁ h₂
  simp only [Prod.map,ENNReal.toReal_mul,ENNReal.toReal_ofReal h₁,ENNReal.toReal_ofReal h₂,
    smul_eq_mul]

/-- The hypotheses are equations (fus-endmerge) only almost everywhere
on the positive half-line. No separate occupation limit is prescribed. -/
structure EndMerge (α : ℝ) (s : ℕ) (ρ : ℕ → ℝ → ℝ) (ξ : ℝ → ℝ) : Prop where
  ordinary : ∀ i < s, ρ i =ᵐ[positiveAxis] (ordinaryRow α i).density
  left : (fun x => ρ s x + ξ x/2) =ᵐ[positiveAxis]
    (fun x => 2/((state α s).u:ℝ)*densityKernel (1/(s:ℝ)) x)
  right : (fun x => ρ (s+1) x + ξ x/2) =ᵐ[positiveAxis]
    (fun x => 2/((state α s).v:ℝ)*densityKernel (1/(s:ℝ)) x)

def individual (α : ℝ) (s : ℕ) (ρ : ℕ → ℝ → ℝ) (i : ℕ) : DetRow :=
  { Merged.row α s i with density := ρ i }

variable {α : ℝ} {ρ : ℕ → ℝ → ℝ}

private theorem individual_ae (hs : 1 < s) (h : EndMerge α s ρ ξ) {i : ℕ}
    (hi : i ∈ Finset.range (s+2)) :
    ρ i =ᵐ[positiveAxis] (residual α s ξ i).density := by
  by_cases h₀ : i < s
  · simpa only [residual,ite_eq_left h₀,Merged.ordinary α h₀] using h.ordinary i h₀
  obtain ⟨hu,hv⟩ := Merged.terminal α hs
  simp only [residual,ite_eq_right h₀]
  rw [Finset.mem_range] at hi
  rcases (show i = s ∨ i = s+1 by omega) with e|e <;> subst i
  · rw [hu]
    filter_upwards [h.left] with x hx
    linarith
  · rw [hv]
    filter_upwards [h.right] with x hx
    linarith

private theorem individual_energy (hs : 1 < s) (h : EndMerge α s ρ ξ) :
    Merged.energy α s (individual α s ρ) = Merged.energy α s (residual α s ξ) := by
  let R := residual α s ξ
  let T := individual α s ρ
  let J := Finset.range (s+2)
  have h₁ (i : ℕ) (hi : i ∈ J) (θ : ℝ) :
      singleIntegral (T i).density θ = singleIntegral (R i).density θ := by
    refine integral_congr_ae ?_
    filter_upwards [individual_ae hs h hi] with x hx
    exact congrArg (fun y => y * log ‖detX x θ‖) hx
  have h₂ (i j : ℕ) (hi : i ∈ J) (hj : j ∈ J) (θ ψ : ℝ) :
      pairIntegral (T i).density (T j).density θ ψ =
        pairIntegral (R i).density (R j).density θ ψ := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (individual_ae hs h hi),
      Measure.quasiMeasurePreserving_snd.ae (individual_ae hs h hj)] with z hx hy
    exact congrArg₂ (fun x y => x*y*logPair θ ψ z.1 z.2) hx hy
  have h₃ (i : ℕ) (hi : i ∈ J) : detSingle α (T i) = detSingle α (R i) := by
    rw [detSingle,detSingle,h₁ i hi]
    rfl
  have h₄ (i j : ℕ) (hi : i ∈ J) (hj : j ∈ J) : detPair α (T i) (T j) = detPair α (R i) (R j) := by
    refine Finset.sum_congr (s₁:=Finset.range (T i).len) rfl fun k _ =>
      Finset.sum_congr (s₁:=Finset.range (T j).len) rfl fun l _ => ?_
    simp only [detMemberPair,h₂ i j hi hj]
    rfl
  exact congrArg₂ (·+·) (Finset.sum_congr rfl h₃)
    (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h₄ i j hi hj)

/-- The cancellation applies to each choice of limiting densities, with the actual
pushforward measure ν_f of the centres. -/
theorem lim_cancel (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s)
    (h : AxisDensity ξ) (hn : ∀ᵐ x ∂positiveAxis, 0 ≤ ξ x)
    (hm : EndMerge ((p:ℝ)/s) s ρ ξ) :
    Merged.energy ((p:ℝ)/s) s (individual ((p:ℝ)/s) s ρ) +
        (s:ℝ)/4*logarithmicEnergy (push p s ξ) =
      Merged.energy ((p:ℝ)/s) s (Merged.row ((p:ℝ)/s) s) := by
  rw [individual_energy (by omega) hm,push_energy p s h hn,cancellation hp hs hr h]

/-- Only the two individual subsequential limits enter the averaging argument.
The equation for their sum follows from the row identities. -/
theorem retained {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s)
    (E : ∀ n, Finset (Ω n)) (d : ℕ)
    (discard : ∀ᶠ n in atTop, fraction (E n) ≤ (n:ℝ)^d * exp (-√(n:ℝ)))
    (F H : ∀ n, Ω n → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (price : ∀ᶠ n in atTop, ∀ i, |F n i| + |H n i| ≤ C*log (2*n))
    (extract : ∀ m : ℕ → ℕ, StrictMono m → ∀ i : ∀ n, Ω (m n), (∀ n, i n ∉ E (m n)) →
      ∃ (j : ℕ → ℕ) (ρ : ℕ → ℝ → ℝ) (ξ : ℝ → ℝ), StrictMono j ∧
        AxisDensity ξ ∧ (∀ᵐ x ∂positiveAxis, 0 ≤ ξ x) ∧ EndMerge ((p:ℝ)/s) s ρ ξ ∧
        Tendsto (fun r => F (m (j r)) (i (j r))) atTop
          (𝓝 (Merged.energy ((p:ℝ)/s) s (individual ((p:ℝ)/s) s ρ))) ∧
        Tendsto (fun r => H (m (j r)) (i (j r))) atTop
          (𝓝 ((s:ℝ)/4*logarithmicEnergy (push p s ξ)))) :
    Tendsto (fun n => -2*log (sin (π*((p:ℝ)/s))) + branchMean (fun i => F n i + H n i))
      atTop (𝓝 (rationalDetValue p s)) := by
  rw [← Merged.value_eq_rationalDetValue hp hs hr,Merged.value]
  refine tendsto_const_nhds.add (Rational.retained E d discard F H hc price ?_)
  intro m hm i hi
  obtain ⟨j,ρ,ξ,hj,hξ,hn,he,hF,hH⟩ := extract m hm i hi
  exact ⟨j,_,_,hj,lim_cancel hp hs hr hξ hn he,hF,hH⟩

#print axioms XXZ.Paper93B.Mixed.cancellation
#print axioms XXZ.Paper93B.Mixed.lim_cancel
#print axioms XXZ.Paper93B.Mixed.retained
end XXZ.Paper93B.Mixed
