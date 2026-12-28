import InsMeans

/- The Fubini arguments of InsKernelTail and InsAnswerBlock with arbitrary
   measurable insertion data, to allow a missing interaction at either end. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000
variable {d : ℕ} {f : Triple → ℂ}

def applyRow (U : Data d) (Δ : ℝ) (w : Params) (X : Physical d) (f : Triple → ℂ) (s : Triple) : ℂ :=
  ∫ t, kernel U X w.1 w.2 Δ (s,t) * f t ∂siteLaw

theorem applyRow_ae {F : H} (U : Data d) (Δ : ℝ) (w : Params) (X : Physical d)
    (hf : ⇑F =ᵐ[siteLaw] f) :
    ⇑(inserted Δ w U X F) =ᵐ[siteLaw] applyRow U Δ w X f := by
  filter_upwards [operator_ae U X w.1 w.2 Δ F] with s hs
  refine hs.trans (integral_congr_ae ?_)
  filter_upwards [hf] with r hr
  exact congrArg (kernel U X w.1 w.2 Δ (s,r) * ·) hr

/-- The interior and the right site are jointly absolutely integrable
for every choice of the left site and the initial spin configuration. -/
theorem kernel_tail_integrable (U : Data d) (Δ : ℝ) (w : Params) (X : Physical d) (hf : MemLp f 2 siteLaw)
    (s : Triple) (y : Bits d) :
    Integrable (fun p : Triple × Interior d =>
      term U X w.1 w.2 Δ y ((s,p.1),p.2) * f p.1)
        (siteLaw.prod (interiorLaw d)) := by
  let c := factor d ‖w.1‖ (‖w.2‖ + ‖w.1 * (Δ:ℂ)‖) X
  have hc : 0 ≤ c := by unfold c factor; positivity
  have hi := hf.norm.integrable_mul ((endWeight_L2 (‖w.1‖:ℂ)).norm.const_mul c)
  have hm : AEStronglyMeasurable (fun p : Triple × Interior d =>
      term U X w.1 w.2 Δ y ((s,p.1),p.2) * f p.1)
      (siteLaw.prod (interiorLaw d)) :=
    ((term_measurable U X w.1 w.2 Δ y).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_fst
  refine ⟨hm,?_⟩
  rw [hasFiniteIntegral_def,lintegral_prod _ hm.aemeasurable.eNorm]
  refine lt_of_le_of_lt (lintegral_mono ?_) hi.hasFiniteIntegral
  intro t
  change (∫⁻ B, ‖term U X w.1 w.2 Δ y ((s,t),B) * f t‖ₑ ∂interiorLaw d) ≤
    ‖‖f t‖ * (c * exterior ‖w.1‖ (s,t))‖ₑ
  have hn : 0 ≤ c * exterior ‖w.1‖ (s,t) := by unfold exterior; positivity
  rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) hn),
    ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  simp_rw [eNorm_mul,mul_comm _ ‖f t‖ₑ]
  rw [lintegral_const_mul' ‖f t‖ₑ _ eNorm_ne_top]
  refine mul_le_mul_right ?_ _
  exact (Finset.single_le_sum (f := fun x =>
    ∫⁻ B, ‖term U X w.1 w.2 Δ x ((s,t),B)‖ₑ ∂interiorLaw d)
    (fun _ _ => zero_le) (Finset.mem_univ y)).trans
      (absolute_bound U X le_rfl le_rfl (s,t))

/-- The kernel can first be integrated against f for fixed s and
each initial spin string separately. -/
theorem kernel_tail_slice (U : Data d) (Δ : ℝ) (w : Params) (X : Physical d) (hf : MemLp f 2 siteLaw)
    (s : Triple) (y : Bits d) :
    (∫ t, (∫ B, term U X w.1 w.2 Δ y ((s,t),B) ∂interiorLaw d) *
        f t ∂siteLaw) =
      ∫ B, ∫ A, ∑ i : Bool, ∫ C,
        term U X w.1 w.2 Δ y ((s,A,C,i),B) * f (A,C,i)
          ∂pathMeasure ∂pathMeasure ∂interiorLaw d := by
  have hi := kernel_tail_integrable U Δ w X hf s y
  simp_rw [← integral_mul_const]
  refine (integral_prod _ hi).symm.trans ((integral_prod_symm _ hi).trans ?_)
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with B hB
  exact integral_siteLaw_order _ hB

theorem kernel_row_integrable (U : Data d) (Δ : ℝ) (w : Params) (X : Physical d)
    (hf : MemLp f 2 siteLaw) (s : Triple) :
    Integrable (fun t => kernel U X w.1 w.2 Δ (s,t) * f t) siteLaw := by
  simp only [kernel,Finset.sum_mul,← integral_mul_const]
  exact integrable_finsetSum _ fun y _ => (kernel_tail_integrable U Δ w X hf s y).integral_prod_left

/-- With d = r+1 there are r unrestricted interior records. For d = 1
the interior space has a single element. -/
theorem blockRow_tail (U : Data d) (Δ : ℝ) (w : Params) (X : Physical d) (hf : MemLp f 2 siteLaw)
    (s : Triple) :
    applyRow U Δ w X f s =
      ∑ y : Bits d, ∫ B : Interior d, ∫ A : Record, ∑ i : Bool, ∫ C : Record,
        term U X w.1 w.2 Δ y ((s,A,C,i),B) * f (A,C,i)
          ∂pathMeasure ∂pathMeasure ∂interiorLaw d := by
  have hi (y : Bits d) : Integrable (fun t =>
      (∫ B, term U X w.1 w.2 Δ y ((s,t),B) ∂interiorLaw d) * f t) siteLaw := by
    simp_rw [← integral_mul_const]
    exact (kernel_tail_integrable U Δ w X hf s y).integral_prod_left
  simp only [applyRow,kernel,Finset.sum_mul]
  rw [integral_finsetSum _ (fun y _ => hi y)]
  exact Finset.sum_congr rfl fun y _ => kernel_tail_slice U Δ w X hf s y


end XXZ.AnnalsGibbs.Original.Insertion.Ends
end
