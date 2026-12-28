import AnnalsGibbs.ClaudeTBASys
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
Convolution with finite measures in L^p, 1 ≤ p < ∞, and the Banach lattice C_b ∩ L^p.  The row elimination of Section 4.4 then
gives the inverse of I - 𝒦q on every L^p (08_easyplane.tex:122-128, 151-153).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Young's inequality for a finite measure -/

section Young
variable (ν : Measure ℝ) [IsFiniteMeasure ν]

theorem lintegral_shift {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, ∫⁻ y, g (x - y) ∂ν = ν univ * ∫⁻ x, g x := by
  have h1 : Measurable (Function.uncurry fun x y : ℝ => g (x - y)) := hg.comp (measurable_fst.sub measurable_snd)
  rw [lintegral_lintegral_swap h1.aemeasurable]
  simp only [lintegral_sub_right_eq_self g]
  rw [lintegral_const, mul_comm]

/-- Jensen's inequality at one point. -/
theorem mcv_rpow_le {r : ℝ} (hr : 1 ≤ r) {f : ℝ → ℝ} (hf : Measurable f) (x : ℝ) :
    ‖mcv ν f x‖ₑ ^ r ≤ ν univ ^ (r - 1) * ∫⁻ y, ‖f (x - y)‖ₑ ^ r ∂ν := by
  have h0 : 0 < r := by linarith
  have hm : AEStronglyMeasurable (fun y => f (x - y)) ν :=
    (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have h1 : ‖mcv ν f x‖ₑ ≤ ∫⁻ y, ‖f (x - y)‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
  have hp : (1:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hm
  rw [eLpNorm_one_eq_lintegral_eNorm hm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using h0) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal h0.le, ENNReal.toReal_one] at h2
  refine (ENNReal.rpow_le_rpow (h1.trans h2) h0.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel h0.ne', ENNReal.rpow_one,
    mul_comm]
  congr 2
  field_simp

/-- ‖ν * f‖_p ≤ ν(ℝ) ‖f‖_p, 1 ≤ p < ∞, for measurable f. -/
theorem eLpNorm_mcv_le {p : ℝ≥0∞} (h1 : 1 ≤ p) (hp : p ≠ ∞) {f : ℝ → ℝ} (hf : Measurable f)
    (hm : AEStronglyMeasurable (mcv ν f) volume) : eLpNorm (mcv ν f) p volume ≤ ν univ * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le h1).ne'
  obtain ⟨r, hr⟩ : ∃ r, r = p.toReal := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp h1
  have h0 : 0 < r := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable, ← hr]
  have h2 : ∫⁻ x, ‖mcv ν f x‖ₑ ^ r ≤ ν univ ^ r * ∫⁻ x, ‖f x‖ₑ ^ r := by
    calc _ ≤ ∫⁻ x, ν univ ^ (r - 1) * ∫⁻ y, ‖f (x - y)‖ₑ ^ r ∂ν := lintegral_mono fun x => mcv_rpow_le ν hr1 hf x
      _ = ν univ ^ (r - 1) * ∫⁻ x, ∫⁻ y, ‖f (x - y)‖ₑ ^ r ∂ν :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (measure_ne_top _ _))
      _ = ν univ ^ (r - 1) * (ν univ * ∫⁻ x, ‖f x‖ₑ ^ r) := by
          rw [lintegral_shift ν (g := fun x => ‖f x‖ₑ ^ r) (hf.eNorm.pow_const r)]
      _ = _ := by
          rw [← mul_assoc]
          congr 1
          nth_rewrite 2 [← ENNReal.rpow_one (ν univ)]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
  refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel h0.ne', ENNReal.rpow_one]

end Young

/-! ### The space C_b ∩ L^p -/

section Space
variable (p : ℝ≥0∞) [hp : Fact (1 ≤ p)]

/-- Pairs of a bounded continuous function and its class in L^p. -/
def bpSub : Submodule ℝ ((ℝ →ᵇ ℝ) × Lp ℝ p (volume : Measure ℝ)) where
  carrier := {q | q.1 =ᵐ[volume] q.2}
  add_mem' := by
    intro q q' hq hq'
    have h : ((q + q').2 : ℝ → ℝ) =ᵐ[volume] q.2 + q'.2 := Lp.coeFn_add _ _
    filter_upwards [hq, hq', h] with x h1 h2 h3
    rw [h3]
    change q.1 x + q'.1 x = q.2 x + q'.2 x
    rw [h1, h2]
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℝ p (volume : Measure ℝ)] with x hx
    exact hx.symm
  smul_mem' := by
    intro c q hq
    have h : ((c • q).2 : ℝ → ℝ) =ᵐ[volume] c • q.2 := Lp.coeFn_smul _ _
    filter_upwards [hq, h] with x h1 h2
    rw [h2]
    change c • q.1 x = c • q.2 x
    rw [h1]

theorem isClosed_bpSub : IsClosed (bpSub p : Set ((ℝ →ᵇ ℝ) × Lp ℝ p (volume : Measure ℝ))) := by
  refine IsSeqClosed.isClosed fun q q₀ hq hq₀ => ?_
  have h1 : Tendsto (fun n => (q n).1) atTop (𝓝 q₀.1) := (continuous_fst.tendsto q₀).comp hq₀
  have h2 : Tendsto (fun n => (q n).2) atTop (𝓝 q₀.2) := (continuous_snd.tendsto q₀).comp hq₀
  obtain ⟨ns, hns, h3⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  have h4 : ∀ᵐ x, ∀ n, (q n).1 x = (q n).2 x := ae_all_iff.2 hq
  filter_upwards [h3, h4] with x hx h5
  have h6 : Tendsto (fun n => (q (ns n)).1 x) atTop (𝓝 (q₀.1 x)) :=
    (((ContinuousEvalConst.continuous_eval_const x).tendsto q₀.1).comp h1).comp hns.tendsto_atTop
  simp only [h5] at h6
  exact tendsto_nhds_unique h6 hx

/-- The space C_b ∩ L^p with the larger of the two norms. -/
def BP : Type := ↥(bpSub p)

instance : NormedAddCommGroup (BP p) := inferInstanceAs (NormedAddCommGroup ↥(bpSub p))
instance : NormedSpace ℝ (BP p) := inferInstanceAs (NormedSpace ℝ ↥(bpSub p))
instance : CompleteSpace (BP p) := (isClosed_bpSub p).completeSpace_coe

namespace BP
variable {p}

/-- The underlying function. -/
def fn (f : BP p) : ℝ →ᵇ ℝ := f.1.1

theorem ae_eq (f : BP p) : f.fn =ᵐ[volume] f.1.2 := f.2

theorem memLp (f : BP p) : MemLp f.fn p volume := (Lp.memLp f.1.2).ae_eq f.ae_eq.symm

/-- The element defined by a bounded continuous function in L^p. -/
def mk (f : ℝ →ᵇ ℝ) (hf : MemLp f p volume) : BP p := ⟨(f, hf.toLp f), hf.coeFn_toLp.symm⟩

@[simp] theorem fn_mk (f : ℝ →ᵇ ℝ) (hf : MemLp f p volume) : (mk f hf).fn = f := rfl

theorem ext {f g : BP p} (h : f.fn = g.fn) : f = g := by
  refine Subtype.ext (Prod.ext h (Lp.ext ?_))
  filter_upwards [f.ae_eq, g.ae_eq] with x h1 h2
  rw [← h1, ← h2, h]

theorem norm_eq (f : BP p) : ‖f‖ = max ‖f.fn‖ (eLpNorm f.fn p volume).toReal := by
  have h : ‖f.1.2‖ = (eLpNorm f.fn p volume).toReal := by rw [Lp.norm_def, eLpNorm_congr_ae f.ae_eq]
  rw [← h]
  rfl

theorem norm_fn_le (f : BP p) : ‖f.fn‖ ≤ ‖f‖ := by rw [norm_eq]; exact le_max_left _ _

theorem eLpNorm_le (f : BP p) : (eLpNorm f.fn p volume).toReal ≤ ‖f‖ := by rw [norm_eq]; exact le_max_right _ _

theorem norm_le {f : BP p} {C : ℝ} (h1 : ‖f.fn‖ ≤ C) (h2 : (eLpNorm f.fn p volume).toReal ≤ C) : ‖f‖ ≤ C := by
  rw [norm_eq]; exact max_le h1 h2

/-- The inclusion in the bounded continuous functions. -/
def incl : BP p →L[ℝ] (ℝ →ᵇ ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp (bpSub p).subtypeL

instance : Lattice (BP p) := Subtype.lattice (α := (ℝ →ᵇ ℝ) × Lp ℝ p (volume : Measure ℝ))
  (P := fun q => q ∈ bpSub p)
  (fun q q' hq hq' => by
    have h : ((q ⊔ q').2 : ℝ → ℝ) =ᵐ[volume] (q.2 : ℝ → ℝ) ⊔ q'.2 := Lp.coeFn_sup _ _
    filter_upwards [show q.1 =ᵐ[volume] q.2 from hq, show q'.1 =ᵐ[volume] q'.2 from hq', h]
      with x h1 h2 h3
    rw [h3]
    change q.1 x ⊔ q'.1 x = q.2 x ⊔ q'.2 x
    rw [h1, h2])
  (fun q q' hq hq' => by
    have h : ((q ⊓ q').2 : ℝ → ℝ) =ᵐ[volume] (q.2 : ℝ → ℝ) ⊓ q'.2 := Lp.coeFn_inf _ _
    filter_upwards [show q.1 =ᵐ[volume] q.2 from hq, show q'.1 =ᵐ[volume] q'.2 from hq', h]
      with x h1 h2 h3
    rw [h3]
    change q.1 x ⊓ q'.1 x = q.2 x ⊓ q'.2 x
    rw [h1, h2])

theorem le_iff {f g : BP p} : f ≤ g ↔ ∀ x, f.fn x ≤ g.fn x := by
  constructor
  · intro h x
    exact (show f.1 ≤ g.1 from h).1 x
  · intro h
    have h2 : f.1.2 ≤ g.1.2 := by
      rw [← Lp.coeFn_le]
      filter_upwards [f.ae_eq, g.ae_eq] with x h1 h2
      rw [← h1, ← h2]
      exact h x
    exact (show f.1 ≤ g.1 from ⟨h, h2⟩)

theorem fn_abs (f : BP p) (x : ℝ) : (|f|).fn x = |f.fn x| := rfl

instance : IsOrderedAddMonoid (BP p) where
  add_le_add_left f g h k := le_iff.2 fun x => by
    have := le_iff.1 h x
    change f.fn x + k.fn x ≤ g.fn x + k.fn x
    linarith

instance : HasSolidNorm (BP p) where
  solid f g h := by
    have h1 : ∀ x, |f.fn x| ≤ |g.fn x| := fun x => by
      rw [← fn_abs, ← fn_abs]; exact le_iff.1 h x
    have h2 : ‖f.fn‖ ≤ ‖g‖ := (BoundedContinuousFunction.norm_le (norm_nonneg g)).2 fun x =>
      (h1 x).trans ((g.fn.norm_coe_le_norm x).trans g.norm_fn_le)
    refine BP.norm_le h2 (le_trans ?_ g.eLpNorm_le)
    exact ENNReal.toReal_mono g.memLp.ne
      (eLpNorm_mono (map_continuous f.fn).aestronglyMeasurable fun x => by simpa only [Real.norm_eq_abs] using h1 x)

end BP

variable {p}

theorem cvB_eLpNorm (ht : p ≠ ∞) (ν : Measure ℝ) [IsFiniteMeasure ν] (f : BP p) :
    eLpNorm (cvB ν f.fn) p volume ≤ ν univ * eLpNorm f.fn p volume :=
  eLpNorm_mcv_le ν hp.out ht (map_continuous f.fn).measurable (map_continuous (cvB ν f.fn)).aestronglyMeasurable

/-- Convolution on C_b ∩ L^p as a linear map. -/
def cvPL (ht : p ≠ ∞) (ν : Measure ℝ) [IsFiniteMeasure ν] : BP p →ₗ[ℝ] BP p where
  toFun f := BP.mk (cvB ν f.fn) ((cvB_eLpNorm ht ν f).trans_lt (ENNReal.mul_lt_top (measure_lt_top _ _) f.memLp))
  map_add' f g := BP.ext ((cvB ν).map_add f.fn g.fn)
  map_smul' c f := BP.ext ((cvB ν).map_smul c f.fn)

theorem cvPL_bound (ht : p ≠ ∞) (ν : Measure ℝ) [IsFiniteMeasure ν] (f : BP p) : ‖cvPL ht ν f‖ ≤ ν.real univ * ‖f‖ := by
  refine BP.norm_le ?_ ?_
  · refine ((cvB ν).le_opNorm _).trans ?_
    exact mul_le_mul (cvB_norm ν) f.norm_fn_le (norm_nonneg _) (by positivity)
  · have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top ν univ) f.memLp.ne) (cvB_eLpNorm ht ν f)
    rw [ENNReal.toReal_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left f.eLpNorm_le measureReal_nonneg)

/-- Convolution on C_b ∩ L^p. -/
def cvP (ht : p ≠ ∞) (ν : Measure ℝ) [IsFiniteMeasure ν] : BP p →L[ℝ] BP p :=
  LinearMap.mkContinuous (cvPL ht ν) (ν.real univ) (cvPL_bound ht ν)

theorem mul_eLpNorm (a : ℝ →ᵇ ℝ) (f : BP p) :
    eLpNorm (a * f.fn : ℝ →ᵇ ℝ) p volume ≤ ENNReal.ofReal ‖a‖ * eLpNorm f.fn p volume :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (map_continuous (a * f.fn)).aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)) p

/-- Multiplication by a bounded continuous function on C_b ∩ L^p as a linear map. -/
def muPL (a : ℝ →ᵇ ℝ) : BP p →ₗ[ℝ] BP p where
  toFun f := BP.mk (a * f.fn) ((mul_eLpNorm a f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.memLp))
  map_add' f g := BP.ext (mul_add a f.fn g.fn)
  map_smul' c f := BP.ext (mul_smul_comm c a f.fn)

theorem muPL_bound (a : ℝ →ᵇ ℝ) (f : BP p) : ‖muPL a f‖ ≤ ‖a‖ * ‖f‖ := by
  refine BP.norm_le ?_ ?_
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left f.norm_fn_le (norm_nonneg _))
  · have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.memLp.ne) (mul_eLpNorm a f)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left f.eLpNorm_le (norm_nonneg _))

/-- Multiplication by a bounded continuous function on C_b ∩ L^p. -/
def muP (a : ℝ →ᵇ ℝ) : BP p →L[ℝ] BP p := LinearMap.mkContinuous (muPL a) ‖a‖ (muPL_bound a)

/-- C_b ∩ L^p, 1 ≤ p < ∞, as a space on which the row elimination acts. -/
def repP (ht : p ≠ ∞) : Rep (BP p) where
  fn := BP.incl
  inj := fun _ _ h => BP.ext h
  nonneg _ := BP.le_iff
  cv ν := cvP ht ν
  fn_cv _ _ _ := rfl
  cv_norm ν := LinearMap.mkContinuous_norm_le _ (by positivity) (cvPL_bound ht ν)
  mu a := muP a
  fn_mu _ _ := rfl

end Space

#print axioms eLpNorm_mcv_le
#print axioms repP
end XXZ.AnnalsGibbs.TBA.Plane
end
