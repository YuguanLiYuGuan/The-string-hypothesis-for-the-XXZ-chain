import XXZ.PhaseFourGAnglePotential

/-! Step 68, step68_exact.md §3. Folding the negative half-axis into the
positive one gives both the difference and sum kernels. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

structure AxisDensity (f : ℝ → ℝ) : Prop where
  integrable : Integrable f
  measurable : Measurable f
  even : ∀ x, f (-x) = f x
  bound : ∃ C : ℝ, ∀ x, |f x| ≤ C*exp (-|x|)

variable {f g : ℝ → ℝ} {c : ℝ}

def axisSingle (f : ℝ → ℝ) (θ : ℝ) := ∫ x, f x * cylinderLog x θ

def axisTerm (f g : ℝ → ℝ) (c θ : ℝ) (z : ℝ × ℝ) :=
  f z.1 * g z.2 * cylinderLog (c*(z.1-z.2)) θ

def axisPair (f g : ℝ → ℝ) (c θ : ℝ) :=
  ∫ z : ℝ × ℝ, axisTerm f g c θ z ∂(volume.prod volume)

def positiveDiff (f g : ℝ → ℝ) (c θ : ℝ) := ∫ z, axisTerm f g c θ z ∂positivePair
def positiveSum (f g : ℝ → ℝ) (c θ : ℝ) :=
  ∫ z, f z.1 * g z.2 * cylinderLog (c*(z.1+z.2)) θ ∂positivePair

theorem integral_even_half (hf : ∀ x : ℝ, f (-x) = f x) :
    (∫ x, f x ∂positiveAxis) = (∫ x, f x) / 2 := by
  have he := integral_comp_abs (f:=f)
  have ha (x : ℝ) : f |x| = f x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,hf]
  simp_rw [ha] at he
  rw [he,positiveAxis]
  ring

private theorem reflect_integrable {F : ℝ × ℝ → ℝ} (h : Integrable F (volume.prod volume)) :
    Integrable (fun z : ℝ × ℝ => F (z.1,-z.2)) positivePair := by
  have hp := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  rw [positivePair,positiveAxis,Measure.prod_restrict]
  exact (hp.integrable_comp_of_integrable h).restrict

theorem integral_full_fold {F : ℝ × ℝ → ℝ} (h : Integrable F (volume.prod volume))
    (he : ∀ x y : ℝ, F (-x,-y) = F (x,y)) :
    (∫ z, F z ∂(volume.prod volume)) / 2 =
    (∫ z, F z ∂positivePair) + (∫ z, F (z.1,-z.2) ∂positivePair) := by
  have hd : Integrable F positivePair := by
    rw [positivePair,positiveAxis,Measure.prod_restrict]
    exact h.restrict
  have hs := reflect_integrable h
  let J (x : ℝ) := ∫ y : ℝ, F (x,y)
  have hJ (x : ℝ) : J (-x) = J x := by
    unfold J
    rw [← integral_neg_eq_self (fun y => F (-x,y))]
    simp only [he]
  rw [integral_prod _ h,← integral_even_half hJ,integral_prod _ hd,integral_prod _ hs,
    ← integral_add hd.integral_prod_left hs.integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h.prod_right_ae] with x hx
  change (∫ y, F (x,y)) =
    (∫ y in Ioi (0:ℝ), F (x,y)) + ∫ y in Ioi (0:ℝ), F (x,-y)
  rw [integral_comp_neg_Ioi 0 (fun y => F (x,y)),neg_zero,add_comm,
    ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hx.integrableOn hx.integrableOn,Iic_union_Ioi,Measure.restrict_univ]

namespace AxisDensity

theorem single_integrable (hf : AxisDensity f) (θ : ℝ) :
    Integrable (fun x => f x*cylinderLog x θ) := by
  obtain ⟨A,hA⟩ := hf.bound
  refine (weightedSingle_integrable.const_mul A).mono' ?_ ?_
  · refine (hf.measurable.mul ?_).aestronglyMeasurable
    unfold cylinderLog
    fun_prop
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
  have hb := cylinderLog_bound (x:=x) (y:=0) (c:=1) le_rfl (by simpa using hx) θ
  rw [sub_zero,one_mul,one_mul] at hb
  rw [Real.norm_eq_abs,abs_mul,weightedSingle]
  exact (mul_le_mul (hA x) hb (abs_nonneg _) ((abs_nonneg _).trans (hA x))).trans_eq (by ring)

theorem pair_integrable (hf : AxisDensity f) (hg : AxisDensity g) (hc : 1 ≤ c) (θ : ℝ) :
    Integrable (axisTerm f g c θ) (volume.prod volume) := by
  obtain ⟨A,hA⟩ := hf.bound
  obtain ⟨B,hB⟩ := hg.bound
  refine (weightedPair_integrable.const_mul (A*B*c)).mono' ?_ ?_
  · unfold axisTerm
    refine (((hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)).mul
      ?_).aestronglyMeasurable
    unfold cylinderLog
    fun_prop
  have hne : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), z.1 ≠ z.2 := by
    refine (Measure.ae_prod_iff_ae_ae (p:=fun z : ℝ × ℝ => z.1 ≠ z.2)
      (by measurability)).mpr ?_
    exact Eventually.of_forall fun x => (Measure.ae_ne volume x).mono fun _ hy => Ne.symm hy
  filter_upwards [hne] with z hz
  have h := mul_le_mul (hA z.1) (hB z.2) (abs_nonneg _) ((abs_nonneg _).trans (hA z.1))
  rw [axisTerm,Real.norm_eq_abs,abs_mul,abs_mul,weightedPair]
  exact (mul_le_mul h (cylinderLog_bound hc (sub_ne_zero.mpr hz) θ) (abs_nonneg _)
    (le_trans (by positivity) h)).trans_eq (by ring)

theorem diff_integrable (hf : AxisDensity f) (hg : AxisDensity g) (hc : 1 ≤ c) (θ : ℝ) :
    Integrable (axisTerm f g c θ) positivePair := by
  rw [positivePair,positiveAxis,Measure.prod_restrict]
  exact (hf.pair_integrable hg hc θ).restrict

theorem sum_integrable (hf : AxisDensity f) (hg : AxisDensity g) (hc : 1 ≤ c) (θ : ℝ) :
    Integrable (fun z => f z.1 * g z.2 * cylinderLog (c*(z.1+z.2)) θ) positivePair := by
  simpa only [axisTerm,hg.even,sub_neg_eq_add] using
    reflect_integrable (hf.pair_integrable hg hc θ)

theorem axisPair_fold (hf : AxisDensity f) (hg : AxisDensity g) (hc : 1 ≤ c) (θ : ℝ) :
    axisPair f g c θ / 2 = positiveDiff f g c θ + positiveSum f g c θ := by
  have he (x y : ℝ) : axisTerm f g c θ (-x,-y) = axisTerm f g c θ (x,y) := by
    simp only [axisTerm,hf.even,hg.even,show -x - -y = -(x-y) by ring,mul_neg,cylinderLog_neg]
  have h := integral_full_fold (hf.pair_integrable hg hc θ) he
  simpa only [axisTerm,hg.even,sub_neg_eq_add,axisPair,positiveDiff,positiveSum] using h

theorem logDetX_integral (hf : AxisDensity f) (θ : ℝ) :
    singleIntegral f θ = axisSingle f θ - (∫ x, f x)/2 * log 4 := by
  have he (x : ℝ) : f (-x) * cylinderLog (-x) θ = f x * cylinderLog x θ := by
    rw [hf.even,cylinderLog_neg]
  have hi : Integrable (fun x => f x*cylinderLog x θ) positiveAxis :=
    (hf.single_integrable θ).restrict
  have hu : Integrable f positiveAxis := hf.integrable.restrict
  have h : (fun x => f x*log ‖detX x θ‖) =ᵐ[positiveAxis]
      fun x => 2*(f x*cylinderLog x θ)-f x*log 4 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [logDetX_eq_cylinderLog (show 0 < x from hx).ne']
    ring
  rw [singleIntegral,integral_congr_ae h,integral_sub (hi.const_mul _) (hu.mul_const _),
    integral_const_mul,integral_mul_const,integral_even_half (f:=fun x => f x*cylinderLog x θ) he,
    integral_even_half hf.even,axisSingle]
  ring

theorem logPair_integral (hf : AxisDensity f) (hg : AxisDensity g) (θ ψ : ℝ) :
    pairIntegral f g θ ψ = positiveDiff f g 1 (θ-ψ) + positiveSum f g 1 (θ+ψ) -
      (∫ x, f x)/2 * ((∫ x, g x)/2) * log 4 := by
  have hp : Integrable (fun z => f z.1*g z.2) positivePair :=
    hf.integrable.restrict.mul_prod hg.integrable.restrict
  have hh : (fun z : ℝ × ℝ => f z.1*g z.2*logPair θ ψ z.1 z.2) =ᵐ[positivePair]
      fun z => axisTerm f g 1 (θ-ψ) z + f z.1*g z.2*cylinderLog (1*(z.1+z.2)) (θ+ψ)
         - f z.1*g z.2*log 4 := by
    filter_upwards [positivePair_ae] with z hz
    rw [logPair_eq_cylinderLog hz.1 hz.2.1 hz.2.2,axisTerm,one_mul,one_mul]
    ring
  have hd := hf.diff_integrable hg (c:=1) le_rfl (θ-ψ)
  have hs := hf.sum_integrable hg (c:=1) le_rfl (θ+ψ)
  rw [pairIntegral,integral_congr_ae hh]
  erw [integral_sub (hd.add hs) (hp.mul_const _),
    integral_add hd hs,integral_mul_const,integral_prod_mul,integral_even_half hf.even,
    integral_even_half hg.even]
  rfl

end AxisDensity
end XXZ.Step70.Angles
