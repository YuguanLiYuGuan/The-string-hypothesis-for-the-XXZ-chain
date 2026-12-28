import AnnalsGibbs.ClaudeTBAElim
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
Function spaces for Lemma 4.5.  The space 𝓔 of bounded continuous integrable functions, with the
larger of the uniform norm and the L¹ norm, is a Banach lattice.  It embeds in every L^p.
Convolution with a finite positive measure and multiplication by a bounded continuous
function act on it and on the bounded continuous functions.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Convolution with a measure -/

section Conv

/-- (ν * f)(x) = ∫ f(x-y) dν(y). -/
def mcv (ν : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, f (x - y) ∂ν

variable (ν ν' : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure ν']

theorem integrable_shift (f : ℝ →ᵇ ℝ) (x : ℝ) : Integrable (fun y => f (x - y)) ν :=
  (integrable_const ‖f‖).mono' (f.continuous.comp (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun y => f.norm_coe_le_norm _)

theorem continuous_mcv (f : ℝ →ᵇ ℝ) : Continuous (mcv ν f) := by
  refine continuous_of_dominated (bound := fun _ => ‖f‖) (fun x => ?_) (fun x => ?_)
    (integrable_const _) (Eventually.of_forall fun y => ?_)
  · exact (f.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun y => f.norm_coe_le_norm _
  · exact f.continuous.comp (by fun_prop)

theorem norm_mcv_le (f : ℝ →ᵇ ℝ) (x : ℝ) : ‖mcv ν f x‖ ≤ ν.real univ * ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => f (x - y)) (C := ‖f‖)
    (Eventually.of_forall fun y => f.norm_coe_le_norm _)
  rw [mul_comm]
  exact h

/-- Convolution on the bounded continuous functions. -/
def cvB : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ofNormedAddCommGroup (mcv ν f) (continuous_mcv ν f) (ν.real univ * ‖f‖)
        (norm_mcv_le ν f)
      map_add' := fun f g => by
        ext x
        exact integral_add (integrable_shift ν f x) (integrable_shift ν g x)
      map_smul' := fun c f => by
        ext x
        exact integral_const_mul c _ }
    (ν.real univ) fun f => (norm_le (by positivity)).2 (norm_mcv_le ν f)

theorem cvB_apply (f : ℝ →ᵇ ℝ) (x : ℝ) : cvB ν f x = ∫ y, f (x - y) ∂ν := rfl

theorem cvB_norm : ‖cvB ν‖ ≤ ν.real univ := LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem cvB_pos : Pos (cvB ν) := fun _ hf x => integral_nonneg fun y => hf (x - y)

theorem cvB_add : cvB (ν + ν') = cvB ν + cvB ν' := by
  ext f x
  exact integral_add_measure (integrable_shift ν f x) (integrable_shift ν' f x)

theorem cvB_conv : cvB (ν ∗ ν') = cvB ν * cvB ν' := by
  ext f x
  change ∫ y, f (x - y) ∂(ν ∗ ν') = ∫ y, (∫ v, f (x - y - v) ∂ν') ∂ν
  rw [integral_conv (integrable_shift (ν ∗ ν') f x)]
  simp only [sub_sub]

theorem cvB_const (c x : ℝ) : cvB ν (const ℝ c) x = ν.real univ * c := by
  rw [cvB_apply]
  simp

end Conv

/-! ### Bounded continuous integrable functions -/

/-- Pairs of a bounded continuous function and its class in L¹. -/
def bintSub : Submodule ℝ ((ℝ →ᵇ ℝ) × Lp ℝ 1 (volume : Measure ℝ)) where
  carrier := {p | p.1 =ᵐ[volume] p.2}
  add_mem' := by
    intro p q hp hq
    have h : ((p + q).2 : ℝ → ℝ) =ᵐ[volume] p.2 + q.2 := Lp.coeFn_add _ _
    filter_upwards [hp, hq, h] with x h1 h2 h3
    rw [h3]
    change p.1 x + q.1 x = p.2 x + q.2 x
    rw [h1, h2]
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)] with x hx
    exact hx.symm
  smul_mem' := by
    intro c p hp
    have h : ((c • p).2 : ℝ → ℝ) =ᵐ[volume] c • p.2 := Lp.coeFn_smul _ _
    filter_upwards [hp, h] with x h1 h2
    rw [h2]
    change c • p.1 x = c • p.2 x
    rw [h1]

theorem isClosed_bintSub : IsClosed (bintSub : Set ((ℝ →ᵇ ℝ) × Lp ℝ 1 (volume : Measure ℝ))) := by
  refine IsSeqClosed.isClosed fun p q hp hq => ?_
  have h1 : Tendsto (fun n => (p n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq
  have h2 : Tendsto (fun n => (p n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
  obtain ⟨ns, hns, h3⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  have h4 : ∀ᵐ x, ∀ n, (p n).1 x = (p n).2 x := ae_all_iff.2 hp
  filter_upwards [h3, h4] with x hx h5
  have h6 : Tendsto (fun n => (p (ns n)).1 x) atTop (𝓝 (q.1 x)) :=
    (((ContinuousEvalConst.continuous_eval_const x).tendsto q.1).comp h1).comp hns.tendsto_atTop
  simp only [h5] at h6
  exact tendsto_nhds_unique h6 hx

/-- The space L¹ ∩ C_b. -/
def BInt : Type := ↥bintSub

instance : NormedAddCommGroup BInt := inferInstanceAs (NormedAddCommGroup ↥bintSub)
instance : NormedSpace ℝ BInt := inferInstanceAs (NormedSpace ℝ ↥bintSub)
instance : CompleteSpace BInt := isClosed_bintSub.completeSpace_coe

namespace BInt

/-- The underlying function. -/
def fn (f : BInt) : ℝ →ᵇ ℝ := f.1.1

theorem ae_eq (f : BInt) : f.fn =ᵐ[volume] f.1.2 := f.2

theorem integrable (f : BInt) : Integrable f.fn := (L1.integrable_coeFn f.1.2).congr f.ae_eq.symm

/-- The element defined by a bounded continuous integrable function. -/
def mk (f : ℝ →ᵇ ℝ) (hf : Integrable f) : BInt := ⟨(f, hf.toL1 f), hf.coeFn_toL1.symm⟩

@[simp] theorem fn_mk (f : ℝ →ᵇ ℝ) (hf : Integrable f) : (mk f hf).fn = f := rfl

theorem ext {f g : BInt} (h : f.fn = g.fn) : f = g := by
  refine Subtype.ext (Prod.ext h (Lp.ext ?_))
  filter_upwards [f.ae_eq, g.ae_eq] with x h1 h2
  rw [← h1, ← h2, h]

theorem fn_add (f g : BInt) : (f + g).fn = f.fn + g.fn := rfl
theorem fn_sub (f g : BInt) : (f - g).fn = f.fn - g.fn := rfl
theorem fn_neg (f : BInt) : (-f).fn = -f.fn := rfl
theorem fn_zero : (0 : BInt).fn = 0 := rfl
theorem fn_smul (c : ℝ) (f : BInt) : (c • f).fn = c • f.fn := rfl

theorem norm_eq (f : BInt) : ‖f‖ = max ‖f.fn‖ (∫ x, |f.fn x|) := by
  have h : ‖f.1.2‖ = ∫ x, |f.fn x| := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [f.ae_eq] with x hx
    rw [hx, Real.norm_eq_abs]
  rw [← h]
  rfl

theorem norm_fn_le (f : BInt) : ‖f.fn‖ ≤ ‖f‖ := by rw [norm_eq]; exact le_max_left _ _

theorem abs_le_norm (f : BInt) (x : ℝ) : |f.fn x| ≤ ‖f‖ :=
  (f.fn.norm_coe_le_norm x).trans f.norm_fn_le

theorem integral_abs_le (f : BInt) : ∫ x, |f.fn x| ≤ ‖f‖ := by rw [norm_eq]; exact le_max_right _ _

theorem norm_le {f : BInt} {C : ℝ} (h1 : ‖f.fn‖ ≤ C) (h2 : ∫ x, |f.fn x| ≤ C) : ‖f‖ ≤ C := by
  rw [norm_eq]; exact max_le h1 h2

/-- The inclusion in the bounded continuous functions. -/
def incl : BInt →L[ℝ] (ℝ →ᵇ ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp bintSub.subtypeL

theorem incl_apply (f : BInt) : incl f = f.fn := rfl

theorem incl_injective : Function.Injective incl := fun _ _ h => ext h

instance : Lattice BInt := Subtype.lattice (α := (ℝ →ᵇ ℝ) × Lp ℝ 1 (volume : Measure ℝ))
  (P := fun p => p ∈ bintSub)
  (fun p q hp hq => by
    have h : ((p ⊔ q).2 : ℝ → ℝ) =ᵐ[volume] (p.2 : ℝ → ℝ) ⊔ q.2 := Lp.coeFn_sup _ _
    filter_upwards [show p.1 =ᵐ[volume] p.2 from hp, show q.1 =ᵐ[volume] q.2 from hq, h]
      with x h1 h2 h3
    rw [h3]
    change p.1 x ⊔ q.1 x = p.2 x ⊔ q.2 x
    rw [h1, h2])
  (fun p q hp hq => by
    have h : ((p ⊓ q).2 : ℝ → ℝ) =ᵐ[volume] (p.2 : ℝ → ℝ) ⊓ q.2 := Lp.coeFn_inf _ _
    filter_upwards [show p.1 =ᵐ[volume] p.2 from hp, show q.1 =ᵐ[volume] q.2 from hq, h]
      with x h1 h2 h3
    rw [h3]
    change p.1 x ⊓ q.1 x = p.2 x ⊓ q.2 x
    rw [h1, h2])

theorem le_iff {f g : BInt} : f ≤ g ↔ ∀ x, f.fn x ≤ g.fn x := by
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

theorem nonneg_iff {f : BInt} : 0 ≤ f ↔ ∀ x, 0 ≤ f.fn x := le_iff

theorem fn_abs (f : BInt) (x : ℝ) : (|f|).fn x = |f.fn x| := rfl

instance : IsOrderedAddMonoid BInt where
  add_le_add_left f g h k := le_iff.2 fun x => by
    have := le_iff.1 h x
    change f.fn x + k.fn x ≤ g.fn x + k.fn x
    linarith

instance : HasSolidNorm BInt where
  solid f g h := by
    have h1 : ∀ x, |f.fn x| ≤ |g.fn x| := fun x => by
      rw [← fn_abs, ← fn_abs]; exact le_iff.1 h x
    have h2 : ‖f.fn‖ ≤ ‖g‖ := (BoundedContinuousFunction.norm_le (norm_nonneg g)).2 fun x =>
      (h1 x).trans (g.abs_le_norm x)
    exact BInt.norm_le h2
      ((integral_mono f.integrable.abs g.integrable.abs h1).trans g.integral_abs_le)

end BInt

/-! ### The operators on L¹ ∩ C_b -/

section Operators
variable (ν ν' : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure ν']

theorem integrable_prod_shift {f : ℝ → ℝ} (hc : Continuous f) (hf : Integrable f) :
    Integrable (fun p : ℝ × ℝ => f (p.1 - p.2)) (volume.prod ν) := by
  refine (integrable_prod_iff' (hc.comp (by fun_prop)).aestronglyMeasurable).2
    ⟨Eventually.of_forall fun y => hf.comp_sub_right y, ?_⟩
  have h : (fun y => ∫ x, ‖f (x - y)‖) = fun _ => ∫ x, ‖f x‖ := by
    funext y
    exact integral_sub_right_eq_self (fun x => ‖f x‖) y
  change Integrable (fun y => ∫ x, ‖f (x - y)‖) ν
  rw [h]
  exact integrable_const _

theorem integrable_mcv {f : ℝ → ℝ} (hc : Continuous f) (hf : Integrable f) :
    Integrable (mcv ν f) := (integrable_prod_shift ν hc hf).integral_prod_left

theorem integral_abs_mcv_le {f : ℝ → ℝ} (hc : Continuous f) (hf : Integrable f) :
    ∫ x, |mcv ν f x| ≤ ν.real univ * ∫ x, |f x| := by
  have h1 := integrable_prod_shift ν hc hf
  have h2 : ∀ x, |mcv ν f x| ≤ ∫ y, |f (x - y)| ∂ν := fun x => abs_integral_le_integral_abs
  have h3 : Integrable fun x => ∫ y, |f (x - y)| ∂ν := h1.abs.integral_prod_left
  refine (integral_mono (integrable_mcv ν hc hf).abs h3 h2).trans (le_of_eq ?_)
  rw [integral_integral_swap (f := fun x y => |f (x - y)|) h1.abs]
  have h4 : ∀ y, ∫ x, |f (x - y)| = ∫ x, |f x| := fun y =>
    integral_sub_right_eq_self (fun x => |f x|) y
  simp only [h4]
  rw [integral_const, smul_eq_mul]

theorem integral_mcv {f : ℝ → ℝ} (hc : Continuous f) (hf : Integrable f) :
    ∫ x, mcv ν f x = ν.real univ * ∫ x, f x := by
  have h1 := integrable_prod_shift ν hc hf
  unfold mcv
  rw [integral_integral_swap (f := fun x y => f (x - y)) h1]
  have h4 : ∀ y, ∫ x, f (x - y) = ∫ x, f x := fun y => integral_sub_right_eq_self f y
  simp only [h4]
  rw [integral_const, smul_eq_mul]

/-- Convolution on L¹ ∩ C_b as a linear map. -/
def cvL : BInt →ₗ[ℝ] BInt where
  toFun f := BInt.mk (cvB ν f.fn) (integrable_mcv ν f.fn.continuous f.integrable)
  map_add' f g := BInt.ext ((cvB ν).map_add f.fn g.fn)
  map_smul' c f := BInt.ext ((cvB ν).map_smul c f.fn)

theorem cvL_bound (f : BInt) : ‖cvL ν f‖ ≤ ν.real univ * ‖f‖ := by
  refine BInt.norm_le ?_ ?_
  · refine ((cvB ν).le_opNorm _).trans ?_
    exact mul_le_mul (cvB_norm ν) f.norm_fn_le (norm_nonneg _) (by positivity)
  · refine (integral_abs_mcv_le ν f.fn.continuous f.integrable).trans ?_
    exact mul_le_mul_of_nonneg_left f.integral_abs_le (by positivity)

/-- Convolution on L¹ ∩ C_b. -/
def cvE : BInt →L[ℝ] BInt := LinearMap.mkContinuous (cvL ν) (ν.real univ) (cvL_bound ν)

theorem fn_cvE (f : BInt) : (cvE ν f).fn = cvB ν f.fn := rfl

theorem cvE_norm : ‖cvE ν‖ ≤ ν.real univ := LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem cvE_pos : Pos (cvE ν) := fun _ hf =>
  BInt.nonneg_iff.2 fun x => integral_nonneg fun y => BInt.nonneg_iff.1 hf (x - y)

theorem cvE_add : cvE (ν + ν') = cvE ν + cvE ν' := by
  refine ContinuousLinearMap.ext fun f => BInt.ext ?_
  rw [fn_cvE, cvB_add]
  rfl

theorem cvE_conv : cvE (ν ∗ ν') = cvE ν * cvE ν' := by
  refine ContinuousLinearMap.ext fun f => BInt.ext ?_
  rw [fn_cvE, cvB_conv]
  rfl

theorem integrable_mul_bdd (a : ℝ →ᵇ ℝ) (f : BInt) : Integrable (a * f.fn) :=
  f.integrable.bdd_mul (c := ‖a‖) a.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => a.norm_coe_le_norm x)

/-- Multiplication by a bounded continuous function, as a bilinear map. -/
def mulL : (ℝ →ᵇ ℝ) →ₗ[ℝ] BInt →ₗ[ℝ] BInt :=
  LinearMap.mk₂ ℝ (fun a f => BInt.mk (a * f.fn) (integrable_mul_bdd a f))
    (fun a b f => BInt.ext (add_mul a b f.fn))
    (fun c a f => BInt.ext (smul_mul_assoc c a f.fn))
    (fun a f g => BInt.ext (mul_add a f.fn g.fn))
    (fun c a f => BInt.ext (mul_smul_comm c a f.fn))

theorem mulL_bound (a : ℝ →ᵇ ℝ) (f : BInt) : ‖mulL a f‖ ≤ 1 * ‖a‖ * ‖f‖ := by
  rw [one_mul]
  have h0 : (mulL a f).fn = a * f.fn := rfl
  refine BInt.norm_le ?_ ?_
  · rw [h0]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left f.norm_fn_le (norm_nonneg _))
  · have h : ∀ x, |(mulL a f).fn x| ≤ ‖a‖ * |f.fn x| := fun x => by
      rw [h0, mul_apply, abs_mul]
      exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (abs_nonneg _)
    refine (integral_mono (mulL a f).integrable.abs (f.integrable.abs.const_mul _) h).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left f.integral_abs_le (norm_nonneg _)

/-- Multiplication by a bounded continuous function, as a bounded bilinear map. -/
def mulE : (ℝ →ᵇ ℝ) →L[ℝ] BInt →L[ℝ] BInt := LinearMap.mkContinuous₂ mulL 1 mulL_bound

theorem fn_mulE (a : ℝ →ᵇ ℝ) (f : BInt) : (mulE a f).fn = a * f.fn := rfl

theorem mulE_apply (a : ℝ →ᵇ ℝ) (f : BInt) (x : ℝ) : (mulE a f).fn x = a x * f.fn x := rfl

theorem mulE_pos {a : ℝ →ᵇ ℝ} (ha : ∀ x, 0 ≤ a x) : Pos (mulE a) := fun _ hf =>
  BInt.nonneg_iff.2 fun x => mul_nonneg (ha x) (BInt.nonneg_iff.1 hf x)

theorem mulE_mul (a b : ℝ →ᵇ ℝ) (f : BInt) : mulE (a * b) f = mulE a (mulE b f) :=
  BInt.ext (mul_assoc a b f.fn)

theorem mulE_one (f : BInt) : mulE 1 f = f := BInt.ext (one_mul f.fn)

end Operators

#print axioms isClosed_bintSub
#print axioms cvE_conv
end XXZ.AnnalsGibbs.TBA.Plane
end
