import Path
import HS.HilbertSchmidt

/-! Two consecutive steps, thermal/03_gibbs.tex:36–51.
We extend by zero off the admissible triples on the finite product space.
The middle occupation is summed; the two intervening records are determined. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

abbrev tailLaw := pathMeasure.prod (Measure.count : Measure Bool)
abbrev siteLaw := pathMeasure.prod tailLaw
abbrev H := Lp ℂ 2 siteLaw

def cost (b Δ w : ℂ) : ℝ := Real.exp (‖w‖ + ‖b * Δ‖)
def link (b Δ w : ℂ) (s t : Triple) : ℂ :=
  if legal s ∧ legal t then
    b ^ t.2.1.events.length * Complex.exp
      ((if t.2.2 then w else 0) - b * Δ * (interaction s t : ℂ))
  else 0

theorem link_measurable (b Δ w : ℂ) : Measurable (Function.uncurry (link b Δ w)) := by
  have hp : Measurable (fun p : Triple × Triple => b ^ p.2.2.1.events.length) :=
    (measurable_of_countable (fun k : ℕ => b ^ k)).comp
      (length_measurable.comp measurable_snd.snd.fst)
  have hw : Measurable (fun p : Triple × Triple => if p.2.2.2 then w else 0) :=
    (measurable_of_countable (fun l : Bool => if l then w else (0:ℂ))).comp measurable_snd.snd.snd
  have hi := Complex.continuous_ofReal.measurable.comp interaction_measurable
  exact Measurable.ite ((measurable_fst legal_measurable).inter (measurable_snd legal_measurable))
    (hp.mul (Complex.continuous_exp.measurable.comp
      (hw.sub (measurable_const.mul hi)))) measurable_const

theorem link_bound (b Δ w : ℂ) (s t : Triple) :
    ‖link b Δ w s t‖ ≤ cost b Δ w * ‖b ^ t.2.1.events.length‖ := by
  unfold link
  split
  · rename_i h
    have hI := interaction_range h.1 h.2
    have hi : ‖b*Δ*(interaction s t : ℂ)‖ ≤ ‖b*Δ‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hI.1]
      exact mul_le_of_le_one_right (norm_nonneg _) hI.2
    have hw : ‖(if t.2.2 then w else (0:ℂ))‖ ≤ ‖w‖ := by split <;> simp
    rw [norm_mul, mul_comm,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
      ((norm_sub_le _ _).trans (add_le_add hw hi)))
  · rw [norm_zero]
    unfold cost
    positivity

def middle (s t : Triple) (l : Bool) : Triple := (s.2.1,t.1,l)

def stepTerm (b Δ w : ℂ) (l : Bool) (p : Triple × Triple) :=
  link b Δ w p.1 (middle p.1 p.2 l) * link b Δ w (middle p.1 p.2 l) p.2

def kernel (b Δ w : ℂ) (p : Triple × Triple) :=
  stepTerm b Δ w false p + stepTerm b Δ w true p

def endWeight (b : ℂ) (t : Triple) : ℂ :=
  b ^ t.1.events.length * b ^ t.2.1.events.length

theorem endWeight_L2 (b : ℂ) : MemLp (endWeight b) 2 siteLaw := by
  have h := HilbertSchmidt.memLp_prod_mul (weight_memLp b)
    (HilbertSchmidt.memLp_prod_mul (weight_memLp b)
      (memLp_const (μ := (Measure.count : Measure Bool)) (p := 2) (1:ℂ)))
  simpa only [endWeight, mul_one] using! h

theorem step_measurable (b Δ w : ℂ) (l : Bool) : Measurable (stepTerm b Δ w l) := by
  have hm : Measurable (fun p : Triple × Triple => middle p.1 p.2 l) :=
    measurable_fst.snd.fst.prodMk (measurable_snd.fst.prodMk measurable_const)
  exact ((link_measurable b Δ w).comp (measurable_fst.prodMk hm)).mul
    ((link_measurable b Δ w).comp (hm.prodMk measurable_snd))

theorem step_bound (b Δ w : ℂ) (l : Bool) (p : Triple × Triple) :
    ‖stepTerm b Δ w l p‖ ≤ (cost b Δ w)^2 * ‖endWeight b p.2‖ := by
  unfold stepTerm endWeight
  rw [norm_mul, norm_mul]
  refine le_trans (mul_le_mul (link_bound _ _ _ _ _) (link_bound _ _ _ _ _)
    (norm_nonneg _) (by unfold cost; positivity)) ?_
  simp only [middle]
  exact le_of_eq (by ring)

theorem step_L2 (b Δ w : ℂ) (l : Bool) : MemLp (stepTerm b Δ w l) 2 (siteLaw.prod siteLaw) := by
  have h := HilbertSchmidt.memLp_prod_mul
    (memLp_const (μ := siteLaw) (p := 2) (1:ℂ)) (endWeight_L2 b)
  refine (h.norm.const_mul (cost b Δ w ^ 2)).mono'
    (step_measurable b Δ w l).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  simpa only [one_mul] using step_bound b Δ w l p

theorem kernel_L2 (b Δ w : ℂ) : MemLp (kernel b Δ w) 2 (siteLaw.prod siteLaw) :=
  (step_L2 b Δ w false).add (step_L2 b Δ w true)

def twoStep (b Δ w : ℂ) : H →L[ℂ] H :=
  HilbertSchmidt.integralKernelL (kernel_L2 b Δ w)

theorem compact_twoStep (b Δ w : ℂ) : IsCompactOperator (twoStep b Δ w) :=
  HilbertSchmidt.isCompactOperator_integralKernelL (kernel_L2 b Δ w)

theorem twoStep_ae (b Δ w : ℂ) (F : H) :
    ⇑(twoStep b Δ w F) =ᵐ[siteLaw]
      fun s => ∫ t, kernel b Δ w (s,t) * F t ∂siteLaw := by
  rw [twoStep, HilbertSchmidt.integralKernelL_apply]
  exact (HilbertSchmidt.memLp_integralKernel (kernel_L2 b Δ w) (Lp.memLp F)).coeFn_toLp

end XXZ.AnnalsGibbs.Original
