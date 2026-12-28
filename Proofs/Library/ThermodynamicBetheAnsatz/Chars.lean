import AnnalsGibbs.ClaudeTBAAxKer
import AnnalsGibbs.ClaudeTBAKap
import AnnalsGibbs.ClaudeTBAFourier

/-!
Transforms on the two rapidity spaces.  The characters e^{ikx} are indexed by k in ℝ on the line and
by k in ℤ on the circle; τ(k) = |k|.  They separate the continuous integrable bounded functions, so
an identity between convolutions of the kernels of (4.1) follows from the identity of the multipliers.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- Continuous, integrable and bounded functions on the rapidity space. -/
structure Reg (μ : Measure X) (f : X → ℝ) : Prop where
  cont : Continuous f
  int : Integrable f μ
  bdd : ∃ C, ∀ x, |f x| ≤ C

theorem Ker.reg {k : X → ℝ} (h : Ker μ k) : Reg μ k :=
  ⟨h.cont, h.int, h.bdd.imp fun C hC x => by rw [abs_of_nonneg (h.nonneg x)]; exact hC x⟩

theorem Reg.bm {f : X → ℝ} (h : Reg μ f) : BM f := ⟨h.cont.measurable, h.bdd⟩

theorem Reg.add {f g : X → ℝ} (hf : Reg μ f) (hg : Reg μ g) : Reg μ fun x => f x + g x := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨D, hD⟩ := hg.bdd
  exact ⟨hf.cont.add hg.cont, hf.int.add hg.int, C + D, fun x =>
    (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem Reg.smul {f : X → ℝ} (hf : Reg μ f) (c : ℝ) : Reg μ fun x => c * f x := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨continuous_const.mul hf.cont, hf.int.const_mul c, |c| * C, fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩

theorem Reg.sub {f g : X → ℝ} (hf : Reg μ f) (hg : Reg μ g) : Reg μ fun x => f x - g x := by
  have h := hf.add (hg.smul (-1))
  have e : (fun x => f x + -1 * g x) = fun x => f x - g x := by funext x; ring
  rwa [e] at h

theorem Reg.conv {k f : X → ℝ} (hk : Integrable k μ) (hf : Reg μ f) : Reg μ (TBA.conv μ k f) := by
  obtain ⟨C, hC⟩ := hf.bdd
  refine ⟨BddAbove.continuous_convolution_right_of_integrable _ ⟨C, ?_⟩ hk hf.cont,
    hk.integrable_convolution _ hf.int, (∫ y, |k y| ∂μ) * C, fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩; exact hC x
  · unfold TBA.conv convolution
    rw [← integral_mul_const]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hk.abs.mul_const C) (Eventually.of_forall fun y => ?_)
    rw [ContinuousLinearMap.mul_apply', norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)

/-- Unitary characters separating the continuous integrable bounded functions; τ is |k|. -/
structure Chars (X : Type*) [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) where
  ι : Type
  grp : AddCommGroup ι
  c : ι → X → ℂ
  τ : ι → ℝ
  cont : ∀ k, Continuous (c k)
  norm : ∀ k x, ‖c k x‖ = 1
  add : ∀ k x y, c k (x + y) = c k x * c k y
  mul : ∀ k l x, c (k + l) x = c k x * c l x
  pts : ∀ x y, (∀ k, c k x = c k y) → x = y
  τ_zero : τ 0 = 0
  τ_pos : ∀ k, k ≠ 0 → 0 < τ k
  τ_nonneg : ∀ k, 0 ≤ τ k
  sep : ∀ f : X → ℝ, Reg μ f → (∀ k, ∫ x, c k x * (f x : ℂ) ∂μ = 0) → ∀ x, f x = 0

attribute [instance] Chars.grp

namespace Chars
variable (Γ : Chars X μ) {f g : X → ℝ}

theorem c_zero (x : X) : Γ.c 0 x = 1 := by
  have h := Γ.mul 0 0 x
  rw [add_zero] at h
  have h1 : Γ.c 0 x ≠ 0 := fun h2 => by have := Γ.norm 0 x; rw [h2, norm_zero] at this; norm_num at this
  exact mul_left_cancel₀ h1 (by rw [← h, mul_one])

theorem ne_zero (k : Γ.ι) (x : X) : Γ.c k x ≠ 0 := fun h => by
  have := Γ.norm k x; rw [h, norm_zero] at this; norm_num at this

theorem c_neg (k : Γ.ι) (x : X) : Γ.c (-k) x = (starRingEnd ℂ) (Γ.c k x) := by
  have h := Γ.mul (-k) k x
  rw [neg_add_cancel, Γ.c_zero] at h
  rw [← Complex.inv_eq_conj (Γ.norm k x)]
  exact eq_inv_of_mul_eq_one_left h.symm

/-- The transform. -/
def tr (f : X → ℝ) (k : Γ.ι) : ℂ := ∫ x, Γ.c k x * (f x : ℂ) ∂μ

theorem int (hf : Integrable f μ) (k : Γ.ι) : Integrable (fun x => Γ.c k x * (f x : ℂ)) μ :=
  hf.ofReal.bdd_mul (c := 1) (Γ.cont k).aestronglyMeasurable
    (Eventually.of_forall fun x => (Γ.norm k x).le)

theorem tr_add (hf : Integrable f μ) (hg : Integrable g μ) (k : Γ.ι) :
    Γ.tr (fun x => f x + g x) k = Γ.tr f k + Γ.tr g k := by
  unfold tr
  rw [← integral_add (Γ.int hf k) (Γ.int hg k)]
  congr 1; funext x; push_cast; ring

theorem tr_smul (c : ℝ) (f : X → ℝ) (k : Γ.ι) : Γ.tr (fun x => c * f x) k = c * Γ.tr f k := by
  unfold tr
  rw [← integral_const_mul]
  congr 1; funext x; push_cast; ring

theorem tr_sub (hf : Integrable f μ) (hg : Integrable g μ) (k : Γ.ι) :
    Γ.tr (fun x => f x - g x) k = Γ.tr f k - Γ.tr g k := by
  unfold tr
  rw [← integral_sub (Γ.int hf k) (Γ.int hg k)]
  congr 1; funext x; push_cast; ring

theorem tr_conv (hf : Integrable f μ) (hg : Integrable g μ) (k : Γ.ι) :
    Γ.tr (TBA.conv μ f g) k = Γ.tr f k * Γ.tr g k := by
  have h := integral_convolution (μ := μ) (ν := μ) (ContinuousLinearMap.mul ℝ ℂ)
    (Γ.int hf k) (Γ.int hg k)
  have e : ∀ x : X, (convolution (fun w => Γ.c k w * (f w : ℂ)) (fun w => Γ.c k w * (g w : ℂ))
      (ContinuousLinearMap.mul ℝ ℂ) μ) x = Γ.c k x * (TBA.conv μ f g x : ℂ) := by
    intro x
    unfold TBA.conv convolution
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.mul_apply']
    rw [show Γ.c k x = Γ.c k y * Γ.c k (x - y) by rw [← Γ.add]; congr 1; abel]
    push_cast; ring
  unfold tr
  rw [← integral_congr_ae (Eventually.of_forall e), h, ContinuousLinearMap.mul_apply']

theorem ext (hf : Reg μ f) (hg : Reg μ g) (h : ∀ k, Γ.tr f k = Γ.tr g k) : f = g := by
  funext x
  have h1 := Γ.sep _ (hf.sub hg) (fun k => by
    have := Γ.tr_sub hf.int hg.int k
    rw [h k, sub_self] at this
    exact this) x
  linarith
end Chars

/-- The characters e^{ikx}, k real, on the line. -/
def lineChars : Chars ℝ volume where
  ι := ℝ
  grp := inferInstance
  c := fun k x => Complex.exp (k * x * Complex.I)
  τ := fun k => |k|
  cont := fun k => by fun_prop
  norm := Plane.norm_osc
  add := fun k x y => by rw [← Complex.exp_add]; congr 1; push_cast; ring
  mul := fun k l x => by rw [← Complex.exp_add]; congr 1; push_cast; ring
  pts := fun x y h => by
    by_contra hne
    have hd : ((x:ℂ) - y) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    have h1 := h (π / (x - y))
    have h2 : Complex.exp (((π / (x - y) : ℝ) : ℂ) * x * Complex.I) =
        Complex.exp (((π / (x - y) : ℝ) : ℂ) * y * Complex.I) * Complex.exp (π * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
    rw [h1, Complex.exp_pi_mul_I] at h2
    have h3 := Complex.exp_ne_zero (((π / (x - y) : ℝ) : ℂ) * y * Complex.I)
    have h4 : Complex.exp (((π / (x - y) : ℝ) : ℂ) * y * Complex.I) * 2 = 0 := by
      linear_combination h2
    exact h3 (by simpa using h4)
  τ_zero := abs_zero
  τ_pos := fun k hk => abs_pos.2 hk
  τ_nonneg := abs_nonneg
  sep := fun f hf h x => by
    have h1 := Plane.ft_inj (f := f) (g := fun _ => 0) ⟨hf.cont, hf.int, hf.bdd⟩ Plane.CI.zero
      fun k => by rw [Plane.ft_zero]; exact h k
    rw [h1]

/-- A continuous function on the circle with vanishing coefficients is zero. -/
theorem circ_sep {f : Circ → ℝ} (hf : Continuous f)
    (h : ∀ k : ℤ, ∫ x, ek k x * (f x : ℂ) = 0) (x : Circ) : f x = 0 := by
  let F : C(Circ, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp hf⟩
  have h0 : ∀ n : ℤ, fourierCoeff F n = 0 := by
    intro n
    have h1 := h (-n)
    rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure] at h1
    have hT : (ENNReal.ofReal (2 * π)).toReal ≠ 0 := by
      rw [ENNReal.toReal_ofReal (by positivity)]; positivity
    exact (smul_eq_zero.1 h1).resolve_left hT
  have h2 : fourierCoeff F = 0 := funext h0
  have h3 := has_pointwise_sum_fourier_series_of_summable (f := F)
    (by rw [h2]; exact summable_zero) x
  rw [h2] at h3
  simp only [Pi.zero_apply, zero_smul] at h3
  have h4 : ((f x : ℝ) : ℂ) = 0 := h3.unique hasSum_zero
  exact Complex.ofReal_eq_zero.1 h4

/-- The characters e^{ikx}, k an integer, on the circle. -/
def circChars : Chars Circ volume where
  ι := ℤ
  grp := inferInstance
  c := ek
  τ := fun k => |(k:ℝ)|
  cont := continuous_ek
  norm := norm_ek
  add := fun k x y => by
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      induction y using QuotientAddGroup.induction_on with
      | H y =>
        change ek k ((x + y : ℝ) : Circ) = ek k (x : Circ) * ek k (y : Circ)
        rw [ek_coe, ek_coe, ek_coe, ← Complex.exp_add]
        congr 1; push_cast; ring
  mul := fun k l x => (ek_mul k l x).symm
  pts := fun x y h => by
    have h1 := h 1
    unfold ek at h1
    rw [fourier_one, fourier_one] at h1
    exact AddCircle.injective_toCircle Real.two_pi_pos.ne' (Subtype.ext h1)
  τ_zero := by simp
  τ_pos := fun k hk => abs_pos.2 (by exact_mod_cast hk)
  τ_nonneg := fun k => abs_nonneg _
  sep := fun f hf h => circ_sep hf.cont h

#print axioms lineChars
#print axioms circChars
#print axioms Chars.ext
end XXZ.AnnalsGibbs.TBA.Axis
end
