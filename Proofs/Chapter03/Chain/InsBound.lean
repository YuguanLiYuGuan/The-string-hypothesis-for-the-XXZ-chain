import InsBoundData

/-! Bounded local insertions, thermal/03_gibbs.tex:138–145.
The absolute integral over unrestricted interior records is estimated
before integrating the outside variables. The kernel is dominated by
a scalar times a fixed L² function of the right triple. The final step
uses the CantorSzemeredi integral operator bound (see HS/SOURCE.md). -/
noncomputable section
open MeasureTheory
open scoped ENNReal Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass

set_option maxHeartbeats 1000000
variable {d : ℕ} (D : Data d) (X : Physical d) {b z Δ : ℂ} {R S : ℝ}

theorem term_measurable (b z Δ : ℂ) (x : Bits d) :
    Measurable (term D X b z Δ x) := by
  have hn := measurable_of_countable (fun n : ℕ => b ^ n)
  have hw : Measurable (endWeight b) :=
    (hn.comp (length_measurable.comp measurable_fst)).mul
      (hn.comp (length_measurable.comp measurable_snd.fst))
  have hx : Measurable (fun p => X x (D.output x p)) :=
    (measurable_of_countable (X x)).comp (D.output_measurable x)
  have hi : Measurable (fun p => ∏ i, Complex.exp ((if x i then z else 0) -
      b * Δ * ((D.interaction x p i).val : ℂ))) := by
    refine Finset.measurable_fun_prod _ fun i _ => ?_
    exact Complex.continuous_exp.measurable.comp (measurable_const.sub (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_subtype_coe.comp (D.interaction_measurable x i)))))
  have hj : Measurable (fun p : Sample d => ∏ j, b ^ (p.2 j).events.length) := by
    have hl : Measurable (fun B : UnrestrictedRecord => B.events.length) :=
      measurable_fst.comp (comap_measurable UnrestrictedRecord.code)
    exact Finset.measurable_fun_prod _ fun j _ =>
      hn.comp (hl.comp ((measurable_pi_apply j).comp measurable_snd))
  have ht : Measurable (fun p : Sample d => if p.1.2.2.2 then z else 0) :=
    (measurable_of_countable (fun a : Bool => if a then z else 0)).comp measurable_fst.snd.snd.snd
  have he : Measurable (fun p => Complex.exp ((if p.1.2.2.2 then z else 0) -
      b * Δ * ((D.last x p).val : ℂ))) :=
    Complex.continuous_exp.measurable.comp (ht.sub (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_subtype_coe.comp (D.last_measurable x)))))
  exact Measurable.ite ((measurable_fst.fst legal_measurable).inter
    ((measurable_fst.snd legal_measurable).inter
      (D.allow_measurable x (measurableSet_singleton true))))
    (((hx.mul hi).mul hj).mul (he.mul (hw.comp measurable_fst.snd))) measurable_const

theorem kernel_measurable (b z Δ : ℂ) : Measurable (kernel D X b z Δ) :=
  Finset.measurable_fun_sum _ fun x _ =>
    ((term_measurable D X b z Δ x).stronglyMeasurable.integral_prod_right'
      (ν := interiorLaw d)).measurable

/-- The two records of t are balanced. Their L² estimate is uniform
in b when its norm is at most R. -/
def exterior (R : ℝ) (p : Triple × Triple) := ‖endWeight R p.2‖

theorem exterior_L2 (R : ℝ) : MemLp (exterior R) 2 (siteLaw.prod siteLaw) := by
  have h := HilbertSchmidt.memLp_prod_mul
    (memLp_const (μ := siteLaw) (p := 2) (1:ℂ)) (endWeight_L2 R)
  simpa only [exterior, one_mul] using! h.norm

private theorem exterior_bound (hb : ‖b‖ ≤ R) (p : Triple × Triple) :
    ‖endWeight b p.2‖ ≤ exterior R p := by
  have hr := (norm_nonneg b).trans hb
  simp only [exterior, endWeight, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb _)
    (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity) (by positivity)

private theorem last_bound (hs : ‖z‖ + ‖b*Δ‖ ≤ S)
    (a : Bool) (u : Set.Icc (0:ℝ) 1) :
    ‖Complex.exp ((if a then z else 0) - b * Δ * (u.val : ℂ))‖ ≤ Real.exp S := by
  have h1 : ‖(if a then z else (0:ℂ))‖ ≤ ‖z‖ := by split <;> simp
  have h2 : ‖b * Δ * (u.val : ℂ)‖ ≤ ‖b*Δ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg u.property.1]
    exact mul_le_of_le_one_right (norm_nonneg _) u.property.2
  rw [Complex.norm_exp, Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ((add_le_add h1 h2).trans hs))

theorem term_bound (hb : ‖b‖ ≤ R) (hs : ‖z‖ + ‖b*Δ‖ ≤ S) (x : Bits d) (p : Sample d) :
    ‖term D X b z Δ x p‖ ≤ ‖entry D X b z Δ x p‖ * (Real.exp S * exterior R p.1) := by
  unfold term
  split
  · rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (last_bound hs _ _) (exterior_bound hb _)
      (norm_nonneg _) (Real.exp_pos S).le) (norm_nonneg _)
  · rw [norm_zero]
    unfold exterior
    positivity

def factor (d : ℕ) (R S : ℝ) (X : Physical d) :=
  (2 * Real.exp (S+2*R))^d * ‖X‖ * Real.exp S

theorem absolute_bound (hb : ‖b‖ ≤ R) (hs : ‖z‖ + ‖b*Δ‖ ≤ S) (p : Triple × Triple) :
    (∑ x, ∫⁻ B, ‖term D X b z Δ x (p,B)‖ₑ ∂interiorLaw d) ≤
      ENNReal.ofReal (factor d R S X * exterior R p) := by
  let a := (2 * Real.exp (S+2*R))^d * ‖X‖
  let c := Real.exp S * exterior R p
  have ha : 0 ≤ a := by unfold a; positivity
  have hi : (∑ x, ∫⁻ B, ENNReal.ofReal ‖entry D X b z Δ x (p,B)‖ ∂interiorLaw d) ≤
      ENNReal.ofReal a :=
    UnrestrictedRecord.inserted_product_bound X hb hs (Nat.sub_le d 1)
      (fun x B => D.output x (p,B)) (fun x B => D.interaction x (p,B))
  rw [show factor d R S X * exterior R p = a * c by exact mul_assoc _ _ _,
    ENNReal.ofReal_mul ha]
  refine le_trans ?_ (mul_le_mul_left hi (ENNReal.ofReal c))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun B => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (term_bound D X hb hs x (p,B))

theorem term_integrable (b z Δ : ℂ) (x : Bits d) (p : Triple × Triple) :
    Integrable (fun B => term D X b z Δ x (p,B)) (interiorLaw d) := by
  refine ⟨((term_measurable D X b z Δ x).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have h := (absolute_bound D X (b := b) (z := z) (Δ := Δ) le_rfl le_rfl p).trans_lt
    ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun x =>
    ∫⁻ B, ‖term D X b z Δ x (p,B)‖ₑ ∂interiorLaw d)
    (fun _ _ => zero_le) (Finset.mem_univ x)) h

theorem kernel_bound (hb : ‖b‖ ≤ R) (hs : ‖z‖ + ‖b*Δ‖ ≤ S) (p : Triple × Triple) :
    ‖kernel D X b z Δ p‖ ≤ factor d R S X * exterior R p := by
  have h : ‖kernel D X b z Δ p‖ₑ ≤ ENNReal.ofReal (factor d R S X * exterior R p) :=
    (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ =>
      eNorm_integral_le_lintegral_eNorm (fun B => term D X b z Δ x (p,B))).trans
        (absolute_bound D X hb hs p))
  have hn : 0 ≤ factor d R S X * exterior R p := by unfold factor exterior; positivity
  rw [← ofReal_norm] at h
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hn] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

theorem kernel_L2 (b z Δ : ℂ) :
    MemLp (kernel D X b z Δ) 2 (siteLaw.prod siteLaw) := by
  refine ((exterior_L2 ‖b‖).const_mul (factor d ‖b‖ (‖z‖ + ‖b*Δ‖) X)).mono'
    (kernel_measurable D X b z Δ).aestronglyMeasurable (.of_forall fun p => ?_)
  exact kernel_bound D X le_rfl le_rfl p

def operator (b z Δ : ℂ) : H →L[ℂ] H :=
  HilbertSchmidt.integralKernelL (kernel_L2 D X b z Δ)

theorem operator_ae (b z Δ : ℂ) (F : H) :
    ⇑(operator D X b z Δ F) =ᵐ[siteLaw]
      fun s => ∫ t, kernel D X b z Δ (s,t) * F t ∂siteLaw := by
  rw [operator, HilbertSchmidt.integralKernelL_apply]
  exact (HilbertSchmidt.memLp_integralKernel (kernel_L2 D X b z Δ) (Lp.memLp F)).coeFn_toLp

theorem operator_compact (b z Δ : ℂ) : IsCompactOperator (operator D X b z Δ) :=
  HilbertSchmidt.isCompactOperator_integralKernelL (kernel_L2 D X b z Δ)

def bound (R S : ℝ) : ℝ := max 1 (max (2 * Real.exp (S+2*R))
  (Real.exp S * (eLpNorm (exterior R) 2 (siteLaw.prod siteLaw)).toReal))

theorem one_le_bound (R S : ℝ) : 1 ≤ bound R S := le_max_left ..

/-- Uniform in the length of the insertion and in the complex parameters
satisfying the two norm bounds. No positivity of X is required. -/
theorem norm_operator_le (hb : ‖b‖ ≤ R) (hs : ‖z‖ + ‖b*Δ‖ ≤ S) :
    ‖operator D X b z Δ‖ ≤ (bound R S)^(d+1) * ‖X‖ := by
  have hc : 0 ≤ factor d R S X := by unfold factor; positivity
  have hm := (exterior_L2 R).const_smul (factor d R S X)
  have he : eLpNorm (kernel D X b z Δ) 2 (siteLaw.prod siteLaw) ≤
      eLpNorm (factor d R S X • exterior R) 2 (siteLaw.prod siteLaw) :=
    eLpNorm_mono_real (kernel_measurable D X b z Δ).aestronglyMeasurable
      (fun p => kernel_bound D X hb hs p)
  refine (HilbertSchmidt.norm_integralKernelL_le (kernel_L2 D X b z Δ)).trans
    ((ENNReal.toReal_mono hm.eLpNorm_ne_top he).trans ?_)
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc, factor, pow_succ]
  have h1 : 2 * Real.exp (S+2*R) ≤ bound R S := (le_max_left ..).trans (le_max_right ..)
  have h2 : Real.exp S * (eLpNorm (exterior R) 2 (siteLaw.prod siteLaw)).toReal ≤
      bound R S := (le_max_right ..).trans (le_max_right ..)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 d) h2 (by positivity)
      (pow_nonneg (zero_le_one.trans (one_le_bound R S)) d)) (norm_nonneg X))
  ring

#print axioms term_integrable
#print axioms operator_ae
#print axioms operator_compact
#print axioms norm_operator_le

end XXZ.AnnalsGibbs.Original.Insertion
