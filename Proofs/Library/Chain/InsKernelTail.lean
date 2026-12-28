import InsRankPhysicalProduct

/-! A fixed left site s, not just almost every s. The absolute bound
on the interior sum has no dependence on s. Fubini then allows the
interior records to be integrated after the right triple. The last two
coordinates of that triple are integrated in the order spin, record.
We use integral_prod and integral_prod_symm from leanprover-community/mathlib4
v4.36.0, Apache-2.0, fc4f59e577feb1a4956671bc04ac18aaaf8cd842. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 950000
variable {d : ℕ} {f : Triple → ℂ}

theorem integral_siteLaw_order (g : Triple → ℂ) (hg : Integrable g siteLaw) :
    (∫ t, g t ∂siteLaw) =
      ∫ A, ∑ i : Bool, ∫ C, g (A,C,i) ∂pathMeasure ∂pathMeasure := by
  rw [integral_prod _ hg]
  apply integral_congr_ae
  filter_upwards [hg.prod_right_ae] with A hA
  rw [integral_prod_symm _ hA,integral_count]

/-- The interior and the right site are jointly absolutely integrable
for every choice of the left site and the initial spin configuration. -/
theorem kernel_tail_integrable (Δ : ℝ) (w : Params) (X : Physical d) (hf : MemLp f 2 siteLaw)
    (s : Triple) (y : Bits d) :
    Integrable (fun p : Triple × Interior d =>
      term (physical d) X w.1 w.2 Δ y ((s,p.1),p.2) * f p.1)
        (siteLaw.prod (interiorLaw d)) := by
  let c := factor d ‖w.1‖ (‖w.2‖ + ‖w.1 * (Δ:ℂ)‖) X
  have hc : 0 ≤ c := by unfold c factor; positivity
  have hi := hf.norm.integrable_mul ((endWeight_L2 (‖w.1‖:ℂ)).norm.const_mul c)
  have hm : AEStronglyMeasurable (fun p : Triple × Interior d =>
      term (physical d) X w.1 w.2 Δ y ((s,p.1),p.2) * f p.1)
      (siteLaw.prod (interiorLaw d)) :=
    ((term_measurable (physical d) X w.1 w.2 Δ y).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_fst
  refine ⟨hm,?_⟩
  rw [hasFiniteIntegral_def,lintegral_prod _ hm.aemeasurable.eNorm]
  refine lt_of_le_of_lt (lintegral_mono ?_) hi.hasFiniteIntegral
  intro t
  change (∫⁻ B, ‖term (physical d) X w.1 w.2 Δ y ((s,t),B) * f t‖ₑ ∂interiorLaw d) ≤
    ‖‖f t‖ * (c * exterior ‖w.1‖ (s,t))‖ₑ
  have hn : 0 ≤ c * exterior ‖w.1‖ (s,t) := by unfold exterior; positivity
  rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) hn),
    ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  simp_rw [eNorm_mul,mul_comm _ ‖f t‖ₑ]
  rw [lintegral_const_mul' ‖f t‖ₑ _ eNorm_ne_top]
  refine mul_le_mul_right ?_ _
  exact (Finset.single_le_sum (f := fun x =>
    ∫⁻ B, ‖term (physical d) X w.1 w.2 Δ x ((s,t),B)‖ₑ ∂interiorLaw d)
    (fun _ _ => zero_le) (Finset.mem_univ y)).trans
      (absolute_bound (physical d) X le_rfl le_rfl (s,t))

/-- The kernel can first be integrated against f for fixed s and
each initial spin string separately. -/
theorem kernel_tail_slice (Δ : ℝ) (w : Params) (X : Physical d) (hf : MemLp f 2 siteLaw)
    (s : Triple) (y : Bits d) :
    (∫ t, (∫ B, term (physical d) X w.1 w.2 Δ y ((s,t),B) ∂interiorLaw d) *
        f t ∂siteLaw) =
      ∫ B, ∫ A, ∑ i : Bool, ∫ C,
        term (physical d) X w.1 w.2 Δ y ((s,A,C,i),B) * f (A,C,i)
          ∂pathMeasure ∂pathMeasure ∂interiorLaw d := by
  have hi := kernel_tail_integrable Δ w X hf s y
  simp_rw [← integral_mul_const]
  refine (integral_prod _ hi).symm.trans ((integral_prod_symm _ hi).trans ?_)
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with B hB
  exact integral_siteLaw_order _ hB

theorem kernel_row_integrable (Δ : ℝ) (w : Params) (X : Physical d)
    (hf : MemLp f 2 siteLaw) (s : Triple) :
    Integrable (fun t => kernel (physical d) X w.1 w.2 Δ (s,t) * f t) siteLaw := by
  simp only [kernel,Finset.sum_mul,← integral_mul_const]
  exact integrable_finsetSum _ fun y _ => (kernel_tail_integrable Δ w X hf s y).integral_prod_left

/-- With d = r+1 there are r unrestricted interior records. For d = 1
the interior space has a single element. -/
theorem blockRow_tail (Δ : ℝ) (w : Params) (X : Physical d) (hf : MemLp f 2 siteLaw)
    (s : Triple) :
    blockRow Δ w X f s =
      ∑ y : Bits d, ∫ B : Interior d, ∫ A : Record, ∑ i : Bool, ∫ C : Record,
        term (physical d) X w.1 w.2 Δ y ((s,A,C,i),B) * f (A,C,i)
          ∂pathMeasure ∂pathMeasure ∂interiorLaw d := by
  have hi (y : Bits d) : Integrable (fun t =>
      (∫ B, term (physical d) X w.1 w.2 Δ y ((s,t),B) ∂interiorLaw d) * f t) siteLaw := by
    simp_rw [← integral_mul_const]
    exact (kernel_tail_integrable Δ w X hf s y).integral_prod_left
  simp only [blockRow,kernel,Finset.sum_mul]
  rw [integral_finsetSum _ (fun y _ => hi y)]
  exact Finset.sum_congr rfl fun y _ => kernel_tail_slice Δ w X hf s y

#print axioms integral_siteLaw_order
#print axioms kernel_tail_integrable
#print axioms kernel_row_integrable
#print axioms blockRow_tail
end XXZ.AnnalsGibbs.Original.Insertion
end
