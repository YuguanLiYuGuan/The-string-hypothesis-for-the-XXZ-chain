import XXZ.ArithmeticProduct
import XXZ.ArithmeticDiagonal
open MeasureTheory Filter Polynomial
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace XXZ.Arithmetic

/-! Atoms of weak limits. A repeated root contributes its full squared mass
to the diagonal of the product measure. No squarefree hypothesis is used. -/

variable {P : ℕ → ℤ[X]} {μ : ProbabilityMeasure ℂ}

theorem RootLimit.pair_bounded (d : RootLimit P μ) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ n, ∀ z ∈ (polyC (P n)).roots, ∀ w ∈ (polyC (P n)).roots, ‖z-w‖ ≤ C) ∧
      ∀ᵐ p ∂pairMeasure μ, sep p ≤ C := by
  obtain ⟨R,hR,hr⟩ := d.radiusBound
  refine ⟨4*R+1, by linarith, ?_, ?_⟩
  · intro n z hz w hw
    have a := hr n z hz
    have b := hr n w hw
    rw [norm_div, Complex.norm_ofNat] at a b
    linarith [norm_sub_le z w]
  · have h := d.ae_le (fun z => ‖z‖) continuous_norm hr
    unfold pairMeasure
    refine (Measure.ae_prod_iff_ae_ae (isClosed_le continuous_sep continuous_const).measurableSet).2 ?_
    filter_upwards [h] with z hz
    filter_upwards [h] with w hw
    change ‖2*z-2*w‖ ≤ 4*R+1
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    linarith

/-- A logarithmic cutoff forces all limiting diagonal mass to be accounted
for by the diagonal masses before passage to the limit. -/
theorem RootLimit.diagonal_le (d : RootLimit P μ) {T : ℝ}
    (hT : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (pairMeasure (rootLaw (P n) (d.positive n))).real diagonal ≤ T + ε) :
    (pairMeasure μ).real diagonal ≤ T := by
  by_contra! hlt
  obtain ⟨C,hC,hb,hu⟩ := d.pair_bounded
  let D := (pairMeasure μ).real diagonal
  have hd : 0 < D - T := sub_pos.mpr hlt
  let K := (Real.log C + 1) / (D - T)
  have hc := Real.log_nonneg hC
  have hk : 0 < K := div_pos (by linarith) hd
  have hke : K * (D - T) = Real.log C + 1 := div_mul_cancel₀ _ hd.ne'
  let a := Real.exp (-K)
  have ha : 0 < a := Real.exp_pos _
  have ha' : a < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hk)
  have hla : Real.log a = -K := Real.log_exp _
  have lb := d.pair_trunc hT ha ha' hC hb hu
  let F := cutLog sep continuous_sep ha (ha'.le.trans hC)
  let G := diagonal.indicator (fun _ => Real.log a)
  have heq : (∫ p, F p ∂pairMeasure μ) =
      ∫ p, Real.log (max a (sep p)) ∂pairMeasure μ :=
    integral_congr_ae (hu.mono fun _ hz => cutLog_eq hz)
  rw [← heq] at lb
  have hi : Integrable G (pairMeasure μ) :=
    (integrable_const _).indicator closed_diagonal.measurableSet
  have le : F ≤ᵐ[pairMeasure μ] (fun p => Real.log C + G p) := by
    filter_upwards [hu] with p hp
    dsimp only [F,G]
    rw [cutLog_eq hp]
    by_cases h : p ∈ diagonal
    · rw [Set.indicator_of_mem h]
      have hh : sep p = 0 := by simp [sep, show p.1 = p.2 from h]
      rw [hh, max_eq_left ha.le]
      linarith
    · rw [Set.indicator_of_notMem h, add_zero]
      exact Real.log_le_log (lt_of_lt_of_le ha (le_max_left ..)) (max_le (ha'.le.trans hC) hp)
  have b := lb.trans (integral_mono_ae (F.integrable _) ((integrable_const _).add hi) le)
  simp only [Pi.add_apply] at b
  rw [integral_add (integrable_const (Real.log C)) hi, integral_const,
      integral_indicator_const _ closed_diagonal.measurableSet, probReal_univ,
      one_smul, smul_eq_mul, hla] at b
  change _ ≤ _ + D * _ at b
  linarith

theorem RootLimit.no_atom (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (x : ℂ) (hx : ¬integralNonreal (2*x)) : (μ : Measure ℂ) {x} = 0 := by
  let D := (pairMeasure μ).real diagonal
  let a := (pairMeasure μ).real {(x,x)}
  have le : D ≤ D - a := by
    apply d.diagonal_le
    intro ε he
    obtain ⟨S,hS,hs,hh⟩ := d.heavy hr (half_pos he)
    have hd : Disjoint (diag S) {(x,x)} := by
      rw [Set.disjoint_singleton_right]
      exact fun h => hx (hs _ h.2)
    have hsub : diag S ∪ {(x,x)} ⊆ diagonal := by
      rintro y (h|h)
      · exact h.1
      · cases Set.mem_singleton_iff.mp h
        rfl
    have hu := measureReal_mono (μ := pairMeasure μ) hsub
    rw [measureReal_union hd (measurableSet_singleton _)] at hu
    have eq : diag Set.univ = diagonal := by ext p; simp [diag,diagonal]
    filter_upwards [hh, d.closed_bound (diag_closed hS.isClosed) (half_pos he)] with n hn hb
    change (pairMeasure (rootLaw (P n) (d.positive n))).real (diag Set.univ) ≤
      (pairMeasure (rootLaw (P n) (d.positive n))).real (diag S) + ε/2 at hn
    rw [eq] at hn
    dsimp [D,a]
    linarith
  have ha : a = 0 := le_antisymm (by linarith) measureReal_nonneg
  have hz : (pairMeasure μ) {(x,x)} = 0 := (measureReal_eq_zero_iff).mp ha
  rw [pairMeasure, ← Set.singleton_prod_singleton, Measure.prod_prod, mul_eq_zero] at hz
  exact hz.elim id id

theorem RootLimit.no_real_atom (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (x : ℂ) (hx : x.im = 0) : (μ : Measure ℂ) {x} = 0 := by
  apply d.no_atom hr x
  rintro ⟨f,_,_,h,he⟩
  exact (he _ h) (by simp [hx])

end XXZ.Arithmetic

