import AnnalsGibbs.ClaudeTBAAxKer

/-!
Comparison for the half-infinite tables of Section 4.1: a solution f of f = K f + g with sublinear
growth of the row norms equals g + Σ_j B_{·j} * g_j.  The version for L^∞ is used for the
potentials, the one for L¹ for the densities.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Axis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-! ### Essential suprema -/

def esup (μ : Measure X) (F : X → ℝ) : ℝ := (eLpNormEssSup F μ).toReal

theorem esup_nonneg (F : X → ℝ) : 0 ≤ esup μ F := ENNReal.toReal_nonneg

theorem ae_le_esup {F : X → ℝ} {C : ℝ} (h : ∀ᵐ x ∂μ, |F x| ≤ C) : ∀ᵐ x ∂μ, |F x| ≤ esup μ F := by
  have hfin : eLpNormEssSup F μ ≠ ⊤ :=
    ((eLpNormEssSup_le_of_ae_bound (f := F) (C := C) h).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [ae_le_eLpNormEssSup (f := F) (μ := μ)] with x hx
  have h1 := ENNReal.toReal_mono hfin hx
  have h2 : |F x| ≤ (eLpNormEssSup F μ).toReal := by simpa using h1
  exact h2

theorem esup_le {F : X → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ x ∂μ, |F x| ≤ C) : esup μ F ≤ C :=
  ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound (f := F) h)

/-! ### Sums of integrable functions -/

theorem int_tsum {F : ℕ → X → ℝ} (hi : ∀ j, Integrable (F j) μ) (hs : Summable fun j => ∫ x, |F j x| ∂μ)
    {S : X → ℝ} (hS : ∀ᵐ x ∂μ, HasSum (fun j => F j x) (S x)) :
    Integrable S μ ∧ ∫ x, |S x| ∂μ ≤ ∑' j, ∫ x, |F j x| ∂μ := by
  have hm : AEStronglyMeasurable S μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun n x => ∑ j ∈ Finset.range n, F j x)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hi j).1)
      (hS.mono fun x hx => hx.tendsto_sum_nat)
  have h0 : ∀ j, 0 ≤ ∫ x, |F j x| ∂μ := fun j => integral_nonneg fun x => abs_nonneg _
  have hF : ∀ j, AEMeasurable (fun x => ENNReal.ofReal |F j x|) μ := fun j =>
    (hi j).1.norm.aemeasurable.ennreal_ofReal
  have h1 : ∫⁻ x, ENNReal.ofReal |S x| ∂μ ≤ ENNReal.ofReal (∑' j, ∫ x, |F j x| ∂μ) := by
    rw [ENNReal.ofReal_tsum_of_nonneg h0 hs]
    have e : ∀ j, ENNReal.ofReal (∫ x, |F j x| ∂μ) = ∫⁻ x, ENNReal.ofReal |F j x| ∂μ := fun j =>
      ofReal_integral_eq_lintegral_ofReal (hi j).abs (Eventually.of_forall fun x => abs_nonneg _)
    simp only [e]
    rw [← lintegral_tsum hF]
    refine lintegral_mono_ae ?_
    -- almost everywhere the series converges absolutely
    have h2 : ∀ᵐ x ∂μ, ∑' j, ENNReal.ofReal |F j x| < ⊤ := by
      refine ae_lt_top' (AEMeasurable.tsum hF) ?_
      rw [lintegral_tsum hF]
      simp only [← e]
      rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs]
      exact ENNReal.ofReal_ne_top
    filter_upwards [hS, h2] with x hx hx2
    have h3 : Summable fun j => |F j x| := by
      have := ENNReal.summable_toReal hx2.ne
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using this
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => abs_nonneg _) h3]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hx.tsum_eq]
    have h4 := norm_tsum_le_tsum_norm (f := fun j => F j x) (by simpa only [Real.norm_eq_abs] using h3)
    simpa only [Real.norm_eq_abs] using h4
  have hS' : Integrable S μ := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hS', ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hS'.abs (Eventually.of_forall fun x => abs_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg h0)).1 h1

/-! ### Linearity of K -/

variable (M : Model X μ)

theorem Kf_congr_ae {f f' : ℕ → X → ℝ} (h : ∀ j, 1 ≤ j → f j =ᵐ[μ] f' j) {i : ℕ} (hi : 1 ≤ i) (x : X) :
    Kf M f i x = Kf M f' i x := by
  unfold Kf
  rw [conv_congr_ae (h (i+1) (by omega))]
  by_cases h1 : i = 1
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1, conv_congr_ae (h (i-1) (by omega))]

theorem Kf_add {f f' : ℕ → X → ℝ} (h : ∀ j, 1 ≤ j → LX μ (f j)) (h' : ∀ j, 1 ≤ j → LX μ (f' j)) {i : ℕ}
    (hi : 1 ≤ i) (x : X) : Kf M (fun j y => f j y + f' j y) i x = Kf M f i x + Kf M f' i x := by
  unfold Kf
  rw [conv_add (ker_s M) (h (i+1) (by omega)) (h' (i+1) (by omega))]
  by_cases h1 : i = 1
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]; ring
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1,
      conv_add (ker_s M) (h (i-1) (by omega)) (h' (i-1) (by omega))]; ring

theorem Kf_smul (f : ℕ → X → ℝ) (c : ℝ) (i : ℕ) (x : X) :
    Kf M (fun j y => c * f j y) i x = c * Kf M f i x := by
  unfold Kf
  have e : ∀ j, conv μ M.S.s (fun y => c * f j y) x = c * conv μ M.S.s (f j) x := fun j =>
    conv_smul _ _ c x
  rw [e, e]
  by_cases h1 : i = 1
  · rw [ite_eq_left h1, ite_eq_left h1, zero_add, zero_add]
  · rw [ite_eq_right h1, ite_eq_right h1, mul_add]

theorem Kf_zero (i : ℕ) (x : X) : Kf M (fun _ _ => 0) i x = 0 := by
  unfold Kf; rw [conv_zero]; simp

/-- K a = a - e₁ s. -/
theorem Kf_a {i : ℕ} (hi : 1 ≤ i) (x : X) : Kf M M.a i x = M.a i x - src M.S.s i x := by
  have hc : ∀ f, conv μ M.S.s f x = M.S.cv f x := fun f => (M.S.cv_eq_convolution f x).symm
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  unfold Kf src
  rw [hc, hc]
  cases n with
  | zero => rw [ite_eq_left rfl, ite_eq_left rfl, M.first]; ring
  | succ n =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), M.step]
    change M.S.cv (M.a (n+1)) x + M.S.cv (M.a (n+3)) x = _
    ring

/-- K (c·j) = c·i. -/
theorem Kf_linear (c : ℝ) {i : ℕ} (hi : 1 ≤ i) (x : X) : Kf M (fun j _ => c * j) i x = c * i := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  unfold Kf
  rw [conv_const, conv_const, M.S.half]
  cases n with
  | zero => rw [ite_eq_left rfl]; push_cast; ring
  | succ n => rw [ite_eq_right (by omega)]; push_cast; ring

/-! ### Uniqueness -/

/-- A seminorm that s * · contracts by one half. -/
theorem zero_of_K {D : ℕ → ℝ} (h0 : D 0 = 0) (hp : ∀ n, 0 ≤ D n)
    (hc : ∀ n, 2 * D (n+1) ≤ D n + D (n+2)) {φ : ℕ → ℝ} (hφ : Tendsto (fun j : ℕ => φ j / j) atTop (𝓝 0))
    (hb : ∀ n, 1 ≤ n → D n ≤ φ n) (n : ℕ) : D n = 0 := by
  refine le_antisymm (nonpos_of_sublinear h0.le hc (fun ε hε N => ?_) n) (hp n)
  obtain ⟨m, hm1, hm2⟩ := ((hφ.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (max N 1))).exists
  have hm3 : 1 ≤ m := (le_max_right _ _).trans hm2
  refine ⟨m, (le_max_left _ _).trans hm2, (hb m hm3).trans ?_⟩
  have hm4 : (0:ℝ) < m := by exact_mod_cast hm3
  rw [div_lt_iff₀ hm4] at hm1
  exact hm1.le

/-- δ = K δ and sup-norms o(i) give δ = 0. -/
theorem zero_sup {δ : ℕ → X → ℝ} (hm : ∀ j, 1 ≤ j → AEStronglyMeasurable (δ j) μ) {φ : ℕ → ℝ}
    (hφ : Tendsto (fun j : ℕ => φ j / j) atTop (𝓝 0)) (hb : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, |δ j x| ≤ φ j)
    (h0 : ∀ j, 1 ≤ j → 0 ≤ φ j)
    (h : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, δ j x = Kf M δ j x) {i : ℕ} (hi : 1 ≤ i) : δ i =ᵐ[μ] fun _ => 0 := by
  have key := zero_of_K (D := fun n => if n = 0 then 0 else esup μ (δ n)) (ite_eq_left rfl)
    (fun n => by split_ifs; exacts [le_rfl, esup_nonneg _]) (fun n => ?_) hφ (fun n hn => ?_) i
  · have hi0 : i ≠ 0 := by omega
    simp only [ite_eq_right hi0] at key
    filter_upwards [ae_le_esup (hb i hi)] with x hx
    rw [key] at hx
    exact abs_nonpos_iff.1 hx
  · simp only [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (Nat.succ_ne_zero (n+1))]
    have hD : 0 ≤ (if n = 0 then 0 else esup μ (δ n)) := by split_ifs; exacts [le_rfl, esup_nonneg _]
    have h1 : esup μ (δ (n+1)) ≤ ((if n = 0 then 0 else esup μ (δ n)) + esup μ (δ (n+2))) / 2 := by
      refine esup_le (by linarith [esup_nonneg (μ := μ) (δ (n+2))]) ?_
      filter_upwards [h (n+1) (by omega)] with x hx
      rw [hx]
      unfold Kf
      have h2 := conv_sup (ker_s M) (hm (n+2) (by omega)) (ae_le_esup (hb (n+2) (by omega))) x
      rw [M.S.half] at h2
      by_cases h3 : n = 0
      · subst h3
        rw [ite_eq_left rfl, ite_eq_left rfl, zero_add]
        linarith
      · rw [ite_eq_right (by omega), ite_eq_right h3]
        have h4 := conv_sup (ker_s M) (hm n (by omega)) (ae_le_esup (hb n (by omega))) x
        rw [M.S.half] at h4
        refine (abs_add_le _ _).trans ?_
        change |conv μ M.S.s (δ n) x| + |conv μ M.S.s (δ (n+2)) x| ≤ _
        linarith
    linarith
  · simp only [ite_eq_right (show n ≠ 0 by omega)]
    exact esup_le (h0 n hn) (hb n hn)

/-- δ = K δ and bounded L¹ norms give δ = 0. -/
theorem zero_L1 {δ : ℕ → X → ℝ} (hm : ∀ j, 1 ≤ j → Integrable (δ j) μ) {C : ℝ}
    (hb : ∀ j, 1 ≤ j → ∫ x, |δ j x| ∂μ ≤ C)
    (h : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, δ j x = Kf M δ j x) {i : ℕ} (hi : 1 ≤ i) : δ i =ᵐ[μ] fun _ => 0 := by
  have p0 : ∀ n, 0 ≤ ∫ x, |δ n x| ∂μ := fun n => integral_nonneg fun x => abs_nonneg _
  have hφ : Tendsto (fun j : ℕ => (fun _ : ℕ => C) j / (j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have key := zero_of_K (D := fun n => if n = 0 then 0 else ∫ x, |δ n x| ∂μ) (ite_eq_left rfl)
    (fun n => by split_ifs; exacts [le_rfl, p0 n]) (fun n => ?_) hφ (fun n hn => ?_) i
  · have hi0 : i ≠ 0 := by omega
    simp only [ite_eq_right hi0] at key
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) (hm i hi).abs).1 key
    filter_upwards [h1] with x hx
    exact abs_eq_zero.1 hx
  · simp only [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (Nat.succ_ne_zero (n+1))]
    have i2 := conv_int (ker_s M) (hm (n+2) (by omega))
    have h2 := conv_L1 (ker_s M) (hm (n+2) (by omega))
    rw [M.S.half] at h2
    have e : ∫ x, |δ (n+1) x| ∂μ = ∫ x, |Kf M δ (n+1) x| ∂μ :=
      integral_congr_ae ((h (n+1) (by omega)).mono fun x hx => by simp only; rw [hx])
    rw [e]
    unfold Kf
    by_cases h3 : n = 0
    · subst h3
      simp only [zero_add, ite_true]
      linarith
    · have i1 := conv_int (ker_s M) (hm n (by omega))
      have h4 := conv_L1 (ker_s M) (hm n (by omega))
      rw [M.S.half] at h4
      have h5 : n + 1 ≠ 1 := by omega
      simp only [ite_eq_right h5, ite_eq_right h3]
      change 2 * ∫ x, |conv μ M.S.s (δ n) x + conv μ M.S.s (δ (n+2)) x| ∂μ ≤ _
      have h6 : ∫ x, |conv μ M.S.s (δ n) x + conv μ M.S.s (δ (n+2)) x| ∂μ ≤
          ∫ x, (|conv μ M.S.s (δ n) x| + |conv μ M.S.s (δ (n+2)) x|) ∂μ :=
        integral_mono (i1.add i2).abs (i1.abs.add i2.abs) fun x => abs_add_le _ _
      rw [integral_add i1.abs i2.abs] at h6
      linarith
  · simp only [ite_eq_right (show n ≠ 0 by omega)]
    exact hb n hn

#print axioms int_tsum
#print axioms zero_sup
#print axioms zero_L1
end XXZ.AnnalsGibbs.TBA.Axis
end
