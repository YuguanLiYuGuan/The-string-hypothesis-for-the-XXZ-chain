import AnnalsGibbs.ClaudeTBAProp43
import AnnalsGibbs.ClaudeTBAScat
import AnnalsGibbs.ClaudeTBAPlaneVar

/-!
Convolution on the rapidity space X (the line or the circle) with nonnegative integrable bounded
kernels, for functions in L¹ + L^∞: associativity, series and norms.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- Continuous nonnegative kernels, integrable and bounded. -/
structure Ker (μ : Measure X) (k : X → ℝ) : Prop where
  cont : Continuous k
  nonneg : ∀ x, 0 ≤ k x
  int : Integrable k μ
  bdd : ∃ A, ∀ x, k x ≤ A

/-- Measurable functions dominated by a constant plus an integrable function. -/
def LX (μ : Measure X) (F : X → ℝ) : Prop :=
  AEStronglyMeasurable F μ ∧ ∃ C, ∃ g : X → ℝ, Integrable g μ ∧ ∀ᵐ x ∂μ, |F x| ≤ C + g x

variable {k f g F G : X → ℝ}

theorem conv_swap (k f : X → ℝ) (x : X) : conv μ k f x = ∫ y, k (x - y) * f y ∂μ := by
  unfold conv convolution
  rw [← integral_sub_left_eq_self (fun y => k (x - y) * f y) μ x]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [sub_sub_cancel, ContinuousLinearMap.mul_apply'])

theorem LX.of_int (h : Integrable F μ) : LX μ F :=
  ⟨h.aestronglyMeasurable, 0, fun x => |F x|, h.abs, Eventually.of_forall fun x => by simp⟩

theorem LX.of_ae {M : ℝ} (hm : AEStronglyMeasurable F μ) (h : ∀ᵐ x ∂μ, |F x| ≤ M) : LX μ F :=
  ⟨hm, M, fun _ => 0, integrable_zero _ _ _, by simpa only [add_zero] using h⟩

theorem LX.of_bm (h : BM F) : LX μ F := by
  obtain ⟨M, hM⟩ := h.bdd
  exact LX.of_ae h.meas.aestronglyMeasurable (Eventually.of_forall hM)

theorem Ker.lx (h : Ker μ k) : LX μ k := LX.of_int h.int

theorem LX.add (h : LX μ F) (h' : LX μ G) : LX μ fun x => F x + G x := by
  obtain ⟨h1, C, g, h2, h3⟩ := h
  obtain ⟨h1', C', g', h2', h3'⟩ := h'
  refine ⟨h1.add h1', C + C', fun x => g x + g' x, h2.add h2', ?_⟩
  filter_upwards [h3, h3'] with x a1 a2
  linarith [abs_add_le (F x) (G x)]

theorem LX.smul (h : LX μ F) (c : ℝ) : LX μ fun x => c * F x := by
  obtain ⟨h1, C, g, h2, h3⟩ := h
  refine ⟨h1.const_mul c, |c| * C, fun x => |c| * g x, h2.const_mul _, ?_⟩
  filter_upwards [h3] with x a1
  rw [abs_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left a1 (abs_nonneg c)

theorem LX.zero : LX μ fun _ : X => (0:ℝ) := LX.of_int (integrable_zero _ _ _)

theorem LX.congr (h : LX μ F) (e : F =ᵐ[μ] G) : LX μ G := by
  obtain ⟨h1, C, g, h2, h3⟩ := h
  refine ⟨h1.congr e, C, g, h2, ?_⟩
  filter_upwards [h3, e] with x a1 a2
  rwa [← a2]

theorem Ker.comp_sub (h : Ker μ k) (x : X) : Continuous fun y => k (x - y) :=
  h.cont.comp (continuous_const.sub continuous_id)

theorem LX.int (hk : Ker μ k) (hF : LX μ F) (x : X) : Integrable (fun y => k (x - y) * F y) μ := by
  obtain ⟨h1, C, g, h2, h3⟩ := hF
  obtain ⟨A, hA⟩ := hk.bdd
  have hs : Integrable (fun y => k (x - y)) μ := hk.int.comp_sub_left x
  refine ((hs.mul_const |C|).add (h2.abs.const_mul A)).mono'
    ((hk.comp_sub x).aestronglyMeasurable.mul h1) ?_
  filter_upwards [h3] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk.nonneg _)]
  have a1 : |F y| ≤ |C| + |g y| := hy.trans (add_le_add (le_abs_self _) (le_abs_self _))
  have a2 := hk.nonneg (x - y)
  have a3 := abs_nonneg (g y)
  have a4 := mul_le_mul_of_nonneg_left a1 a2
  have a5 := mul_le_mul_of_nonneg_right (hA (x - y)) a3
  change k (x - y) * |F y| ≤ k (x - y) * |C| + A * |g y|
  linarith

theorem conv_congr_ae (h : F =ᵐ[μ] G) (x : X) : conv μ k F x = conv μ k G x := by
  rw [conv_swap, conv_swap]
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

theorem conv_add (hk : Ker μ k) (hF : LX μ F) (hG : LX μ G) (x : X) :
    conv μ k (fun y => F y + G y) x = conv μ k F x + conv μ k G x := by
  rw [conv_swap, conv_swap, conv_swap, ← integral_add (hF.int hk x) (hG.int hk x)]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_add _ _ _)

theorem conv_smul (k F : X → ℝ) (c : ℝ) (x : X) :
    conv μ k (fun y => c * F y) x = c * conv μ k F x := by
  rw [conv_swap, conv_swap, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

theorem conv_zero (k : X → ℝ) (x : X) : conv μ k (fun _ => 0) x = 0 := by
  rw [conv_swap]; simp

theorem conv_zero_left (F : X → ℝ) (x : X) : conv μ (fun _ => 0) F x = 0 := by
  rw [conv_swap]; simp

theorem conv_add_left (hk : Ker μ k) (hf : Ker μ f) (hF : LX μ F) (x : X) :
    conv μ (fun u => k u + f u) F x = conv μ k F x + conv μ f F x := by
  rw [conv_swap, conv_swap, conv_swap, ← integral_add (hF.int hk x) (hF.int hf x)]
  exact integral_congr_ae (Eventually.of_forall fun y => add_mul _ _ _)

theorem conv_const (k : X → ℝ) (c : ℝ) (x : X) : conv μ k (fun _ => c) x = c * ∫ y, k y ∂μ := by
  rw [conv_swap, integral_mul_const, integral_sub_left_eq_self (fun y => k y) μ x, mul_comm]

/-- k * (f * g) = (k * f) * g for g in L¹ + L^∞. -/
theorem conv_assoc (hk : Ker μ k) (hf : Ker μ f) (hg : LX μ g) (x : X) :
    conv μ k (conv μ f g) x = conv μ (conv μ k f) g x := by
  obtain ⟨hgm, C, G, hG, hle⟩ := id hg
  obtain ⟨A, hA⟩ := hk.bdd
  have hA0 : 0 ≤ A := (hk.nonneg 0).trans (hA 0)
  have i1 : Integrable (fun p : X × X => k (x - p.1) * f (p.1 - p.2)) (μ.prod μ) := by
    have h1 : Integrable (fun y => k (x - y)) μ := hk.int.comp_sub_left x
    have h2 : Integrable (fun u => f (-u)) μ := hf.int.comp_neg
    have h3 := (h1.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) h2 (μ := μ)).swap
    refine h3.congr (Eventually.of_forall fun p => ?_)
    change k (x - p.1) * f (-(p.2 - p.1)) = _
    rw [neg_sub]
  have i2 : Integrable (fun p : X × X => |G p.2| * f (p.1 - p.2)) (μ.prod μ) :=
    (hG.abs.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf.int (μ := μ)).congr
      (Eventually.of_forall fun p => rfl)
  have hm : AEStronglyMeasurable (fun p : X × X => k (x - p.1) * (f (p.1 - p.2) * g p.2))
      (μ.prod μ) :=
    ((hk.cont.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable).mul
      (((hf.cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul hgm.comp_snd)
  have hae : ∀ᵐ p ∂(μ.prod μ), |g p.2| ≤ C + G p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hle
  have i3 : Integrable (Function.uncurry fun y w => k (x - y) * (f (y - w) * g w)) (μ.prod μ) := by
    refine ((i1.const_mul |C|).add (i2.const_mul A)).mono' hm (hae.mono fun p hp => ?_)
    simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, Function.uncurry]
    have a1 := hA (x - p.1)
    have a2 := hk.nonneg (x - p.1)
    have a3 := hf.nonneg (p.1 - p.2)
    have a4 : |g p.2| ≤ |C| + |G p.2| := hp.trans (add_le_add (le_abs_self _) (le_abs_self _))
    have a5 := abs_nonneg (G p.2)
    rw [abs_of_nonneg a2, abs_of_nonneg a3]
    calc k (x - p.1) * (f (p.1 - p.2) * |g p.2|)
        ≤ k (x - p.1) * (f (p.1 - p.2) * (|C| + |G p.2|)) := by gcongr
      _ = |C| * (k (x - p.1) * f (p.1 - p.2)) + k (x - p.1) * (|G p.2| * f (p.1 - p.2)) := by ring
      _ ≤ _ := by gcongr
  have h1 : conv μ k (conv μ f g) x = ∫ y, ∫ w, k (x - y) * (f (y - w) * g w) ∂μ ∂μ := by
    rw [conv_swap]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only; rw [conv_swap, integral_const_mul])
  rw [h1, integral_integral_swap i3, conv_swap]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change ∫ y, k (x - y) * (f (y - w) * g w) ∂μ = conv μ k f (x - w) * g w
  have h2 : conv μ k f (x - w) = ∫ y, k (x - y) * f (y - w) ∂μ := by
    rw [conv_swap, ← integral_sub_right_eq_self (fun y => k (x - w - y) * f y) w]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only; rw [show x - w - (y - w) = x - y by abel])
  rw [h2, ← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

theorem conv_abs_le (hk : Ker μ k) (F : X → ℝ) (x : X) :
    |conv μ k F x| ≤ conv μ k (fun y => |F y|) x := by
  rw [conv_swap, conv_swap]
  refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only; rw [abs_mul, abs_of_nonneg (hk.nonneg _)])

theorem conv_sup (hk : Ker μ k) {M : ℝ} (hF : AEStronglyMeasurable F μ) (hM : ∀ᵐ x ∂μ, |F x| ≤ M)
    (x : X) : |conv μ k F x| ≤ (∫ y, k y ∂μ) * M := by
  refine (conv_abs_le hk F x).trans ?_
  rw [mul_comm, ← conv_const k M x, conv_swap, conv_swap]
  have hF' : LX μ fun y => |F y| := LX.of_ae hF.norm (M := M) (by simpa only [abs_abs] using hM)
  refine integral_mono_ae (hF'.int hk x) ((hk.int.comp_sub_left x).mul_const M) ?_
  filter_upwards [hM] with y hy
  exact mul_le_mul_of_nonneg_left hy (hk.nonneg _)

theorem conv_int (hk : Ker μ k) (hF : Integrable F μ) : Integrable (conv μ k F) μ :=
  hk.int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hF

theorem integral_conv (hk : Ker μ k) (hF : Integrable F μ) :
    ∫ x, conv μ k F x ∂μ = (∫ x, k x ∂μ) * ∫ x, F x ∂μ :=
  MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hk.int hF

theorem conv_L1 (hk : Ker μ k) (hF : Integrable F μ) :
    ∫ x, |conv μ k F x| ∂μ ≤ (∫ x, k x ∂μ) * ∫ x, |F x| ∂μ := by
  rw [← integral_conv hk hF.abs]
  exact integral_mono (conv_int hk hF).abs (conv_int hk hF.abs) fun x => conv_abs_le hk F x

theorem LX.conv (hk : Ker μ k) (hF : LX μ F) : LX μ (TBA.conv μ k F) := by
  have hm : AEStronglyMeasurable (fun p : X × X => k (p.1 - p.2) * F p.2) (μ.prod μ) :=
    ((hk.cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul hF.1.comp_snd
  have hm' : AEStronglyMeasurable (TBA.conv μ k F) μ := by
    have e : TBA.conv μ k F = fun x => ∫ y, k (x - y) * F y ∂μ := funext fun x => conv_swap k F x
    rw [e]; exact hm.integral_prod_right'
  obtain ⟨h1, C, g, h2, h3⟩ := id hF
  refine ⟨hm', |C| * ∫ y, k y ∂μ, TBA.conv μ k fun y => |g y|, conv_int hk h2.abs,
    Eventually.of_forall fun x => ?_⟩
  refine (conv_abs_le hk F x).trans ?_
  have hF' : LX μ fun y => |F y| :=
    ⟨h1.norm, C, g, h2, by simpa only [abs_abs] using h3⟩
  rw [← conv_const k |C| x, conv_swap, conv_swap, conv_swap,
    ← integral_add ((hk.int.comp_sub_left x).mul_const _) ((LX.of_int h2.abs).int hk x)]
  refine integral_mono_ae (hF'.int hk x)
    (((hk.int.comp_sub_left x).mul_const _).add ((LX.of_int h2.abs).int hk x)) ?_
  filter_upwards [h3] with y hy
  change k (x - y) * |F y| ≤ k (x - y) * |C| + k (x - y) * |g y|
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hy.trans (add_le_add (le_abs_self _) (le_abs_self _))) (hk.nonneg _)

/-! ### Series -/

/-- Series that can be integrated term by term against k. -/
structure Exch (μ : Measure X) (k : X → ℝ) (F : ℕ → X → ℝ) : Prop where
  int : ∀ j x, Integrable (fun y => k (x - y) * F j y) μ
  sum : ∀ x, Summable fun j => ∫ y, |k (x - y) * F j y| ∂μ

theorem Exch.of_L1 {F : ℕ → X → ℝ} (hk : Ker μ k) (hi : ∀ j, Integrable (F j) μ)
    (hs : Summable fun j => ∫ y, |F j y| ∂μ) : Exch μ k F where
  int j x := (LX.of_int (hi j)).int hk x
  sum x := by
    obtain ⟨A, hA⟩ := hk.bdd
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun y => abs_nonneg _) (fun j => ?_)
      (hs.mul_left A)
    rw [← integral_const_mul]
    refine integral_mono ((LX.of_int (hi j)).int hk x).abs ((hi j).abs.const_mul A) fun y => ?_
    change |k (x - y) * F j y| ≤ A * |F j y|
    rw [abs_mul, abs_of_nonneg (hk.nonneg _)]
    exact mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _)

theorem Exch.of_sup {F : ℕ → X → ℝ} (hk : Ker μ k) (hm : ∀ j, AEStronglyMeasurable (F j) μ)
    {M : ℕ → ℝ} (hM : Summable M) (hF : ∀ j y, |F j y| ≤ M j) : Exch μ k F where
  int j x := (LX.of_ae (hm j) (Eventually.of_forall (hF j))).int hk x
  sum x := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun y => abs_nonneg _) (fun j => ?_)
      (hM.mul_right (∫ y, k y ∂μ))
    rw [← integral_const_mul, ← integral_sub_left_eq_self (fun y => M j * k y) μ x]
    refine integral_mono ((LX.of_ae (hm j) (Eventually.of_forall (hF j))).int hk x).abs
      ((hk.int.comp_sub_left x).const_mul _) fun y => ?_
    change |k (x - y) * F j y| ≤ M j * k (x - y)
    rw [abs_mul, abs_of_nonneg (hk.nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hF j y) (hk.nonneg _)

theorem Exch.hasSum {F : ℕ → X → ℝ} (h : Exch μ k F) {f : X → ℝ}
    (hf : ∀ᵐ y ∂μ, HasSum (fun j => F j y) (f y)) (x : X) :
    HasSum (fun j => conv μ k (F j) x) (conv μ k f x) := by
  have h1 := hasSum_integral_of_summable_integral_norm (h.int · x)
    (by simpa only [Real.norm_eq_abs] using h.sum x)
  have e : ∫ y, ∑' j, k (x-y) * F j y ∂μ = conv μ k f x := by
    rw [conv_swap]
    exact integral_congr_ae (hf.mono fun y hy => (hy.mul_left _).tsum_eq)
  rw [e] at h1
  simpa only [conv_swap] using h1

#print axioms conv_assoc
#print axioms Exch.hasSum
end XXZ.AnnalsGibbs.TBA.Axis
end
