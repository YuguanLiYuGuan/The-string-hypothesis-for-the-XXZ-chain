import AnnalsGibbs.ClaudeTBATargetC
import AnnalsGibbs.ClaudeTBAPotC
import AnnalsGibbs.ClaudeTBAPotL
import AnnalsGibbs.ClaudeTBAMomEx

/-!
The potential of the string measure (1.6) for Δ ≥ 1 is continuous, and (5.3) holds at every point (13b_precision.tex:92-103).

For the solution of (4.2)-(4.4) the particle densities satisfy ρ_j ≤ C ∫ρ_j with C independent of j, because the occupation
1 - q_j varies by a bounded factor over the rapidities and T_j ≤ 2 sup s ∫T_j.  As Σ_j j∫ρ_j ≤ 1/2, integrals over the string
measure are at most a constant times the largest integral over a horizontal line.  The potential with the truncated kernel is
continuous, and the error of the truncation is small uniformly in the point.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Axis
open scoped LogQuad

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-! ### String measures with bounded densities -/

/-- If ρ_j ≤ r_j, then ∫ f dm ≤ (Σ_j j r_j) A for the string measure m and every f with ∫ f(x,v) dx ≤ A at all heights v ∈ tℤ. -/
theorem strM_lint {t : ℝ} {ρ : ℕ → X → ℝ} {r : ℕ → ℝ} (h0 : ∀ j, 0 ≤ r j) (hr : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, ρ j x ≤ r j)
    (hs : Summable fun j : ℕ => (j:ℝ) * r j) (f : X × ℝ → ℝ≥0∞) {A : ℝ≥0∞}
    (hA : ∀ m : ℤ, ∫⁻ x, f (x, m * t) ∂μ ≤ A) :
    ∫⁻ p, f p ∂(strM μ t ρ) ≤ ENNReal.ofReal (∑' j : ℕ, (j:ℝ) * r j) * A := by
  unfold strM
  rw [lintegral_sum_measure, ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (Nat.cast_nonneg j) (h0 j)) hs,
    ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun j => ?_
  unfold rowM
  rw [lintegral_finsetSum_measure]
  have h1 : ∀ k ∈ Finset.Icc 1 j, ∫⁻ p, f p ∂((μ.withDensity fun x => ENNReal.ofReal (ρ j x)).map
      fun x => (x, (2*(k:ℝ) - j - 1) * t)) ≤ ENNReal.ofReal (r j) * A := by
    intro k hk
    have hj : 1 ≤ j := by rw [Finset.mem_Icc] at hk; omega
    refine (lintegral_map_le f (meas_lift _).aemeasurable).trans ?_
    have h2 : (μ.withDensity fun x => ENNReal.ofReal (ρ j x)) ≤ ENNReal.ofReal (r j) • μ := by
      rw [← withDensity_const]
      exact withDensity_mono ((hr j hj).mono fun x hx => ENNReal.ofReal_le_ofReal hx)
    refine (lintegral_mono' h2 le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    gcongr
    have h3 := hA (2*(k:ℤ) - j - 1)
    push_cast at h3
    exact h3
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, ENNReal.ofReal_mul (Nat.cast_nonneg j),
    ENNReal.ofReal_natCast, mul_assoc]

/-- No rapidity carries mass. -/
theorem strM_ne [MeasurableSingletonClass X] [NullSingletonClass μ] {t : ℝ} {ρ : ℕ → X → ℝ} {r : ℕ → ℝ} (h0 : ∀ j, 0 ≤ r j)
    (hr : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, ρ j x ≤ r j) (hs : Summable fun j : ℕ => (j:ℝ) * r j) (x₀ : X) :
    ∀ᵐ p ∂(strM μ t ρ), p.1 ≠ x₀ := by
  have hm : MeasurableSet {p : X × ℝ | p.1 = x₀} := measurable_fst (measurableSet_singleton x₀)
  have h := strM_lint (μ := μ) (t := t) h0 hr hs (indicator {p : X × ℝ | p.1 = x₀} 1) (A := 0) (fun m => ?_)
  · rw [mul_zero, lintegral_indicator_one hm] at h
    rw [ae_iff]
    refine le_antisymm (le_trans (le_of_eq ?_) h) zero_le
    congr 1; ext p; simp
  · have e : (fun x : X => indicator {p : X × ℝ | p.1 = x₀} (1 : X × ℝ → ℝ≥0∞) (x, m * t)) = indicator {x₀} 1 := by
      funext x
      by_cases hx : x = x₀ <;> simp [hx]
    rw [e, lintegral_indicator_one (measurableSet_singleton x₀), measure_singleton]

/-- The heights of the string measure lie in tℤ. -/
theorem strM_lattice {t : ℝ} {ρ : ℕ → X → ℝ} {r : ℕ → ℝ} (h0 : ∀ j, 0 ≤ r j) (hr : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, ρ j x ≤ r j)
    (hs : Summable fun j : ℕ => (j:ℝ) * r j) : ∀ᵐ p ∂(strM μ t ρ), ∃ k : ℤ, p.2 = k * t := by
  set S : Set (X × ℝ) := {p | ∃ k : ℤ, p.2 = k * t} with hS
  have hm : MeasurableSet S := by
    have e : S = ⋃ k : ℤ, Prod.snd ⁻¹' {(k:ℝ) * t} := by ext p; simp [hS]
    rw [e]
    exact MeasurableSet.iUnion fun k => measurable_snd (measurableSet_singleton _)
  have h := strM_lint (μ := μ) (t := t) h0 hr hs (indicator Sᶜ 1) (A := 0) (fun m => ?_)
  · rw [mul_zero, lintegral_indicator_one hm.compl] at h
    exact ae_iff.2 (le_antisymm h zero_le)
  · have e : (fun x : X => indicator Sᶜ (1 : X × ℝ → ℝ≥0∞) (x, m * t)) = fun _ => 0 := by
      funext x
      have hx : ((x, (m:ℝ) * t) : X × ℝ) ∈ S := ⟨m, rfl⟩
      exact indicator_of_notMem (notMem_compl_iff.2 hx) _
    rw [e, lintegral_zero]

/-- ρ_j ≤ C ∫ρ_j at every rapidity, with C independent of j, for the solution of (4.2)-(4.4). -/
theorem rho_harnack {M : Model X μ} {z b : ℝ} {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) :
    ∃ C, 0 ≤ C ∧ ∀ j, 1 ≤ j → ∀ x, T j x - holes l T j x ≤ C * ∫ y, (T j y - holes l T j y) ∂μ := by
  obtain ⟨D, hD⟩ := hl.bdd
  obtain ⟨N, hN0, hN⟩ := M.s_bm.exists_nonneg
  have hN' : ∀ x, M.S.s x ≤ N := fun x => (le_abs_self _).trans (hN x)
  have C := M.equilibrium_comp z b
  refine ⟨2 * N * Real.exp (2*D), by positivity, fun j hj x => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have eT : T (n+1) = M.T z b (n+1) := funext fun x => (M.solution_eq hl hT (by omega) x).2
  have iT : Integrable (T (n+1)) μ := by rw [eT]; exact C.T_int n
  have T0 : ∀ y, 0 ≤ T (n+1) y := fun y => by rw [eT]; exact C.T_nonneg n y
  have iρ : Integrable (fun y => T (n+1) y - holes l T (n+1) y) μ := by
    refine iT.sub ?_
    rw [holes_eq hl hT]; exact C.int n
  have hTb : T (n+1) x ≤ 2 * N * ∫ y, T (n+1) y ∂μ := by
    have c := fun i y => Comp.cv_le_mass hN' (C.int i) (C.nonneg i) y
    rw [eT, C.T_mass]
    cases n with
    | zero =>
      have c1 := c 1 x
      rw [C.first, ms_succ]
      have e0 : ms μ (M.H z b) 0 = 1 := by simp [ms]
      rw [e0]
      linarith [hN' x]
    | succ n =>
      have c1 := c n x
      have c2 := c (n+2) x
      rw [C.step, ms_succ, ms_succ]
      linarith
  -- the occupation 1 - q
  set p : ℝ → ℝ := fun v => 1 / (1 + Real.exp v) with hp
  have hρ : ∀ y, T (n+1) y - holes l T (n+1) y = p (l (n+1) y) * T (n+1) y := by
    intro y
    unfold holes fill
    simp only [hp]
    have := Real.exp_pos (l (n+1) y)
    field_simp
    ring
  have p0 : ∀ v, 0 < p v := fun v => by simp only [hp]; positivity
  have hpp : ∀ y, p (l (n+1) x) ≤ Real.exp (2*D) * p (l (n+1) y) := by
    intro y
    have h1 := abs_le.1 (hD (n+1) (by omega) x)
    have h2 := abs_le.1 (hD (n+1) (by omega) y)
    have h3 : l (n+1) y ≤ l (n+1) x + 2*D := by linarith [h1.1, h2.2]
    have D0 : 0 ≤ D := (abs_nonneg _).trans (hD (n+1) (by omega) x)
    have h4 : Real.exp (l (n+1) y) ≤ Real.exp (2*D) * Real.exp (l (n+1) x) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h5 : 1 ≤ Real.exp (2*D) := Real.one_le_exp (by linarith)
    simp only [hp]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have key : p (l (n+1) x) * ∫ y, T (n+1) y ∂μ ≤ Real.exp (2*D) * ∫ y, (T (n+1) y - holes l T (n+1) y) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (iT.const_mul _) (iρ.const_mul _) fun y => ?_
    change p (l (n+1) x) * T (n+1) y ≤ Real.exp (2*D) * (T (n+1) y - holes l T (n+1) y)
    rw [hρ y, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpp y) (T0 y)
  rw [hρ x]
  calc p (l (n+1) x) * T (n+1) x ≤ p (l (n+1) x) * (2 * N * ∫ y, T (n+1) y ∂μ) :=
        mul_le_mul_of_nonneg_left hTb (p0 _).le
    _ = 2 * N * (p (l (n+1) x) * ∫ y, T (n+1) y ∂μ) := by ring
    _ ≤ 2 * N * (Real.exp (2*D) * ∫ y, (T (n+1) y - holes l T (n+1) y) ∂μ) := by gcongr
    _ = _ := by ring

/-! ### Uniform approximation of a potential -/

/-- If the kernels k_n define continuous potentials on U and ∫|k(q,y) - k_n(q,y)| dm(y) ≤ η_n → 0 for all q in U, then the
potential with the kernel k is continuous on U, and k(q,·) is integrable. -/
theorem cont_approx {Q Y : Type*} [TopologicalSpace Q] [MeasurableSpace Y] {m : Measure Y} {k : Q → Y → ℝ}
    {kr : ℕ → Q → Y → ℝ} {U : Set Q} {η : ℕ → ℝ≥0∞} (hη : Tendsto η atTop (𝓝 0)) (hk : ∀ q, Measurable (k q))
    (hi : ∀ n, ∀ q ∈ U, Integrable (kr n q) m) (hc : ∀ n, ContinuousOn (fun q => ∫ y, kr n q y ∂m) U)
    (he : ∀ n, ∀ q ∈ U, ∫⁻ y, ENNReal.ofReal |k q y - kr n q y| ∂m ≤ η n) :
    ContinuousOn (fun q => ∫ y, k q y ∂m) U ∧ ∀ q ∈ U, Integrable (k q) m := by
  have hd : ∀ n, η n < ⊤ → ∀ q ∈ U, Integrable (fun y => k q y - kr n q y) m := fun n hn q hq =>
    ⟨(hk q).aestronglyMeasurable.sub (hi n q hq).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_norm]
      exact (he n q hq).trans_lt hn⟩
  have hI : ∀ q ∈ U, Integrable (k q) m := by
    intro q hq
    obtain ⟨n, hn⟩ := (hη.eventually_lt_const ENNReal.zero_lt_top).exists
    exact ((hd n hn q hq).add (hi n q hq)).congr (Eventually.of_forall fun y => sub_add_cancel _ _)
  refine ⟨continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_, hI⟩
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨n, hn, hn'⟩ := ((hη.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).and
    (hη.eventually_lt_const ENNReal.zero_lt_top)).exists
  refine ⟨_, hc n, fun q hq => hu ?_⟩
  rw [Real.dist_eq, ← integral_sub (hI q hq) (hi n q hq)]
  rw [← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_integral_le_lintegral_norm _) ?_
  have h1 : ∫⁻ y, ENNReal.ofReal ‖k q y - kr n q y‖ ∂m < ENNReal.ofReal ε := (he n q hq).trans_lt hn
  exact (ENNReal.lt_ofReal_iff_toReal_lt (h1.trans ENNReal.ofReal_lt_top).ne).1 h1

end General

/-! ### The line -/
section Line
open Lim
variable {ρ : ℕ → ℝ → ℝ} {r : ℕ → ℝ}

/-- The point x + iv of the sphere. -/
def ptL (x v : ℝ) : OnePoint ℂ := (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)

theorem ptL_meas : Measurable fun p : ℝ × ℝ => ptL p.1 p.2 :=
  (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1:ℂ) + p.2 * Complex.I)).measurable

theorem wL_cont : Continuous wL := by unfold wL; fun_prop

/-- The potential of the string measure as an integral over ℝ × ℝ. -/
theorem VL_target (ρ : ℕ → ℝ → ℝ) (x u : ℝ) :
    VL (target volume 1 ρ ptL) x u = ∫ p, LogQuad.ker (wL (x, u)) (wL p) ∂(strM volume 1 ρ) := by
  have h1 : Measurable fun p : OnePoint ℂ => kL0 (x, u) p := kL0_meas.comp measurable_prodMk_left
  rw [← strM_map 1 ρ ptL_meas]
  change ∫ p, kL0 (x, u) p ∂((strM volume 1 ρ).map fun p => ptL p.1 p.2) = _
  rw [integral_map ptL_meas.aemeasurable h1.aestronglyMeasurable]
  rfl

theorem kerR_continuous {ε : ℝ} (hε : 0 < ε) (w' : ℂ) : Continuous fun w : ℂ => kerR ε w w' := by
  unfold kerR
  have h1 : 0 < (1 + ‖w'‖)^2 := by positivity
  have h2 : ∀ w : ℂ, 0 < ‖w - w'‖^2 + ε^2 := fun w => by positivity
  exact (((by fun_prop : Continuous fun w : ℂ => ‖w - w'‖^2 + ε^2).div_const _).log
    fun w => (div_pos (h2 w) h1).ne').div_const 2

theorem line_cont (h0 : ∀ j, 0 ≤ r j) (hr : ∀ j, 1 ≤ j → ∀ᵐ x : ℝ, ρ j x ≤ r j)
    (hs : Summable fun j : ℕ => (j:ℝ) * r j) [IsFiniteMeasure (strM volume 1 ρ)] :
    Continuous (fun q : ℝ × ℝ => VL (target volume 1 ρ ptL) q.1 q.2) ∧
      ∀ q, Integrable (fun p => LogQuad.ker (wL q) (wL p)) (strM volume 1 ρ) := by
  set m := strM (volume : Measure ℝ) 1 ρ with hm
  set c := ENNReal.ofReal (∑' j : ℕ, (j:ℝ) * r j) with hc
  have key : ∀ R : ℝ, ContinuousOn (fun q : ℝ × ℝ => ∫ p, LogQuad.ker (wL q) (wL p) ∂m) (Ioo (-R) R ×ˢ Ioo (-R) R) ∧
      ∀ q ∈ Ioo (-R) R ×ˢ Ioo (-R) R, Integrable (fun p => LogQuad.ker (wL q) (wL p)) m := by
    intro R
    have hb : ∀ n, ∀ q ∈ Ioo (-R) R ×ˢ Ioo (-R) R, ∀ p : ℝ × ℝ,
        ‖kerR (eps n) (wL q) (wL p)‖ ≤ |Real.log ((1 + 2*R)/eps n + 1)| := fun n q hq p =>
      (kerR_bound (eps_pos n) (eps_le n) (wL_norm (Ioo_subset_Icc_self hq.1) (Ioo_subset_Icc_self hq.2)) _).trans (le_abs_self _)
    have hmr : ∀ n (q : ℝ × ℝ), Measurable fun p : ℝ × ℝ => kerR (eps n) (wL q) (wL p) := fun n q =>
      comp2 (f := kerR (eps n)) (kerR_meas (eps n)) (a := fun _ : ℝ × ℝ => wL q) (b := wL) measurable_const wL_meas
    refine cont_approx (kr := fun n q p => kerR (eps n) (wL q) (wL p))
      (η := fun n => ENNReal.ofReal (2 * √(eps n)) * (c * (∫⁻ s, sqi s) + m univ)) ?_ ?_ ?_ ?_ ?_
    · have h1 : Tendsto (fun n => ENNReal.ofReal (2 * √(eps n))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun n => 2 * √(eps n)) atTop (𝓝 0) := by
          have := ((Real.continuous_sqrt.tendsto 0).comp eps_lim).const_mul 2
          simpa using this
        simpa using ENNReal.tendsto_ofReal h2
      have h3 := ENNReal.Tendsto.mul_const (b := c * (∫⁻ s, sqi s) + m univ) h1
        (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top lintegral_sqi, measure_ne_top _ _⟩))
      rwa [zero_mul] at h3
    · exact fun q => comp2 (f := LogQuad.ker) LogQuad.measurable_ker (a := fun _ : ℝ × ℝ => wL q) (b := wL)
        measurable_const wL_meas
    · exact fun n q hq => (integrable_const _).mono' (hmr n q).aestronglyMeasurable (Eventually.of_forall (hb n q hq))
    · exact fun n => continuousOn_of_dominated (fun q _ => (hmr n q).aestronglyMeasurable)
        (fun q hq => Eventually.of_forall (hb n q hq)) (integrable_const _)
        (Eventually.of_forall fun p => ((kerR_continuous (eps_pos n) _).comp wL_cont).continuousOn)
    · intro n q _
      have h1 : ∀ᵐ p ∂m, ENNReal.ofReal |LogQuad.ker (wL q) (wL p) - kerR (eps n) (wL q) (wL p)| ≤
          ENNReal.ofReal (2 * √(eps n)) * (sqi (q.1 - p.1) + 1) := by
        filter_upwards [strM_ne (t := 1) h0 hr hs q.1] with p hp
        have h2 := ker_sub_kerR (eps_pos n).le (w := wL q) (w' := wL p) (by rw [wL_re, wL_re]; exact hp.symm)
        rw [wL_re, wL_re] at h2
        exact (ENNReal.ofReal_le_ofReal h2).trans (err_le_sqi (eps_pos n).le (sub_ne_zero.2 hp.symm))
      refine (lintegral_mono_ae h1).trans ?_
      have hsm : Measurable fun p : ℝ × ℝ => sqi (q.1 - p.1) := meas_sqi.comp (measurable_const.sub measurable_fst)
      rw [lintegral_const_mul _ (hsm.add_const 1), lintegral_add_right _ measurable_const, lintegral_const, one_mul]
      gcongr
      refine strM_lint h0 hr hs (fun p : ℝ × ℝ => sqi (q.1 - p.1)) fun k => ?_
      exact (lintegral_sub_left_eq_self sqi q.1).le
  have hU : ∀ q : ℝ × ℝ, q ∈ Ioo (-(|q.1| + |q.2| + 1)) (|q.1| + |q.2| + 1) ×ˢ
      Ioo (-(|q.1| + |q.2| + 1)) (|q.1| + |q.2| + 1) := by
    intro q
    have a1 := abs_nonneg q.1
    have a2 := abs_nonneg q.2
    exact ⟨abs_lt.1 (by linarith), abs_lt.1 (by linarith)⟩
  refine ⟨?_, fun q => (key _).2 q (hU q)⟩
  have e : (fun q : ℝ × ℝ => VL (target volume 1 ρ ptL) q.1 q.2) = fun q => ∫ p, LogQuad.ker (wL q) (wL p) ∂m :=
    funext fun q => VL_target ρ q.1 q.2
  rw [e]
  exact continuous_iff_continuousAt.2 fun q => (key _).1.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hU q))

/-- The differences of the potential at two heights, at every rapidity. -/
theorem line_W (h0 : ∀ j, 0 ≤ r j) (hr : ∀ j, 1 ≤ j → ∀ᵐ x : ℝ, ρ j x ≤ r j)
    (hs : Summable fun j : ℕ => (j:ℝ) * r j) [IsFiniteMeasure (strM volume 1 ρ)] (x u₁ u₂ : ℝ) :
    VL (target volume 1 ρ ptL) x u₁ - VL (target volume 1 ρ ptL) x u₂ = lineHeights.W (strM volume 1 ρ) u₁ u₂ x := by
  have h := (line_cont h0 hr hs).2
  rw [VL_target, VL_target, ← integral_sub (h (x, u₁)) (h (x, u₂))]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have h1 := ker_sub x u₁ u₂ (wL p)
  have h2 : ((wL p).re, (wL p).im) = p := by simp [wL]
  rw [h2] at h1
  exact h1

end Line

/-! ### The circle -/
section Circle
open Lim
variable {t : ℝ} {ρ : ℕ → Circ → ℝ} {r : ℕ → ℝ}

theorem VC_target (t : ℝ) (ρ : ℕ → Circ → ℝ) (x : Circ) (u : ℝ) :
    VC (target volume t ρ fun x v => (Sum.inl (x, v) : Cyl)) x u = ∫ p, kerCyl x u (Sum.inl p) ∂(strM volume t ρ) := by
  rw [← strM_map t ρ (pt := fun x v => (Sum.inl (x, v) : Cyl)) measurable_inl]
  exact inl_emb.integral_map _

theorem circ_cont (h0 : ∀ j, 0 ≤ r j) (hr : ∀ j, 1 ≤ j → ∀ᵐ x : Circ, ρ j x ≤ r j)
    (hs : Summable fun j : ℕ => (j:ℝ) * r j) [IsFiniteMeasure (strM volume t ρ)] :
    Continuous (fun q : Circ × ℝ => VC (target volume t ρ fun x v => (Sum.inl (x, v) : Cyl)) q.1 q.2) ∧
      ∀ q : Circ × ℝ, Integrable (fun p => kerCyl q.1 q.2 (Sum.inl p)) (strM volume t ρ) := by
  set m := strM (volume : Measure Circ) t ρ with hm
  set c := ENNReal.ofReal (∑' j : ℕ, (j:ℝ) * r j) with hc
  have hne : ∀ q : Circ × ℝ, ∀ᵐ p ∂m, kerCyl q.1 q.2 (Sum.inl p) = kC0 q (Sum.inl p) := by
    intro q
    filter_upwards [strM_ne (t := t) h0 hr hs q.1] with p hp
    exact kerCyl_eq fun h => hp (by rw [Sum.inl.inj h])
  have mz : Measurable fun p : Circ × ℝ => (Sum.inl p : Cyl) := measurable_inl
  have key : ∀ R : ℝ, ContinuousOn (fun q : Circ × ℝ => ∫ p, kC0 q (Sum.inl p) ∂m) (univ ×ˢ Ioo (-R) R) ∧
      ∀ q ∈ univ ×ˢ Ioo (-R) R, Integrable (fun p => kC0 q (Sum.inl p)) m := by
    intro R
    have hb : ∀ n, ∀ q ∈ (univ : Set Circ) ×ˢ Ioo (-R) R, ∀ p : Circ × ℝ, ‖kCr n q (Sum.inl p)‖ ≤
        |Real.log ((1 + Real.exp R)/eps n + 1)| + |R| / 2 + Real.log 2 := by
      intro n q hq p
      have h1 : |kerR (eps n) (zC q.1 q.2) (zC p.1 p.2)| ≤ |Real.log ((1 + Real.exp R)/eps n + 1)| := by
        refine (kerR_bound (eps_pos n) (eps_le n) ?_ _).trans (le_abs_self _)
        rw [zC_norm]
        exact Real.exp_le_exp.2 (by linarith [hq.2.1])
      have h2 : |q.2 / 2| ≤ |R| / 2 := by
        rw [abs_div, abs_two]
        have : |q.2| ≤ |R| := (abs_lt.2 hq.2).le.trans (le_abs_self R)
        linarith
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) (tauS_abs _))
    have hm0 : ∀ q : Circ × ℝ, Measurable fun p : Circ × ℝ => kC0 q (Sum.inl p) := fun q =>
      (kC_meas LogQuad.measurable_ker).comp (measurable_const.prodMk mz)
    have hmr : ∀ n (q : Circ × ℝ), Measurable fun p : Circ × ℝ => kCr n q (Sum.inl p) := fun n q =>
      (kC_meas (kerR_meas (eps n))).comp (measurable_const.prodMk mz)
    refine cont_approx (kr := fun n q p => kCr n q (Sum.inl p))
      (η := fun n => ENNReal.ofReal (2 * √(eps n * (π * Real.exp R))) * (c * ∫⁻ y, sqC y)) ?_ hm0 ?_ ?_ ?_
    · have h1 : Tendsto (fun n => ENNReal.ofReal (2 * √(eps n * (π * Real.exp R)))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun n => 2 * √(eps n * (π * Real.exp R))) atTop (𝓝 0) := by
          have h3 : Tendsto (fun n => eps n * (π * Real.exp R)) atTop (𝓝 0) := by simpa using eps_lim.mul_const (π * Real.exp R)
          have := ((Real.continuous_sqrt.tendsto 0).comp h3).const_mul 2
          simpa using this
        simpa using ENNReal.tendsto_ofReal h2
      have h3 := ENNReal.Tendsto.mul_const (b := c * ∫⁻ y, sqC y) h1
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top lintegral_sqC))
      rwa [zero_mul] at h3
    · exact fun n q hq => (integrable_const _).mono' (hmr n q).aestronglyMeasurable (Eventually.of_forall (hb n q hq))
    · refine fun n => continuousOn_of_dominated (fun q _ => (hmr n q).aestronglyMeasurable)
        (fun q hq => Eventually.of_forall (hb n q hq)) (integrable_const _)
        (Eventually.of_forall fun p => Continuous.continuousOn ?_)
      change Continuous fun q : Circ × ℝ => kerR (eps n) (zC q.1 q.2) (zC p.1 p.2) + q.2 / 2 + tauS (zeta (Sum.inl p))
      exact (((kerR_continuous (eps_pos n) _).comp zC_cont).add (by fun_prop)).add continuous_const
    · intro n q hq
      have h1 : ∀ᵐ p ∂m, ENNReal.ofReal |kC0 q (Sum.inl p) - kCr n q (Sum.inl p)| ≤
          ENNReal.ofReal (2 * √(eps n * (π * Real.exp R))) * sqC (q.1 - p.1) := by
        filter_upwards [strM_ne (t := t) h0 hr hs q.1] with p hp
        have h2 := kC_err1 (R := R) (n := n) (x := q.1) (x' := p.1) (u := q.2) (Ioo_subset_Icc_self hq.2) hp.symm
          (zC_far' q.1 p.1 q.2 p.2)
        have e : kC0 q (Sum.inl p) - kCr n q (Sum.inl p) =
            LogQuad.ker (zC q.1 q.2) (zC p.1 p.2) - kerR (eps n) (zC q.1 q.2) (zC p.1 p.2) := by
          change (LogQuad.ker (zC q.1 q.2) (zC p.1 p.2) + q.2 / 2 + tauS (zeta (Sum.inl p))) -
            (kerR (eps n) (zC q.1 q.2) (zC p.1 p.2) + q.2 / 2 + tauS (zeta (Sum.inl p))) = _
          ring
        rw [e]; exact h2
      refine (lintegral_mono_ae h1).trans ?_
      have hsm : Measurable fun p : Circ × ℝ => sqC (q.1 - p.1) := meas_sqC.comp (measurable_const.sub measurable_fst)
      rw [lintegral_const_mul _ hsm]
      gcongr
      refine strM_lint h0 hr hs (fun p : Circ × ℝ => sqC (q.1 - p.1)) fun k => ?_
      exact (lintegral_sub_left_eq_self sqC q.1).le
  have hU : ∀ q : Circ × ℝ, q ∈ (univ : Set Circ) ×ˢ Ioo (-(|q.2| + 1)) (|q.2| + 1) := fun q =>
    ⟨mem_univ _, abs_lt.1 (by linarith)⟩
  refine ⟨?_, fun q => ((key _).2 q (hU q)).congr ((hne q).mono fun p hp => hp.symm)⟩
  have e : (fun q : Circ × ℝ => VC (target volume t ρ fun x v => (Sum.inl (x, v) : Cyl)) q.1 q.2) =
      fun q => ∫ p, kC0 q (Sum.inl p) ∂m :=
    funext fun q => (VC_target t ρ q.1 q.2).trans (integral_congr_ae (hne q))
  rw [e]
  exact continuous_iff_continuousAt.2 fun q => (key _).1.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds (hU q))

theorem circ_W {Δ : ℝ} (hΔ : 1 < Δ) (h0 : ∀ j, 0 ≤ r j) (hr : ∀ j, 1 ≤ j → ∀ᵐ x : Circ, ρ j x ≤ r j)
    (hs : Summable fun j : ℕ => (j:ℝ) * r j) [IsFiniteMeasure (strM volume t ρ)] (x : Circ) (u₁ u₂ : ℝ) :
    VC (target volume t ρ fun x v => (Sum.inl (x, v) : Cyl)) x u₁ -
        VC (target volume t ρ fun x v => (Sum.inl (x, v) : Cyl)) x u₂ =
      (circHeights Δ hΔ).W (strM volume t ρ) u₁ u₂ x := by
  have h := (circ_cont (t := t) h0 hr hs).2
  rw [VC_target, VC_target, ← integral_sub (h (x, u₁)) (h (x, u₂))]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change (UCirc (x - p.1) (u₁ - p.2) - (|p.2| / 2 - Real.log 2)) -
    (UCirc (x - p.1) (u₂ - p.2) - (|p.2| / 2 - Real.log 2)) =
    UCirc (x - p.1) |u₁ - p.2| - UCirc (x - p.1) |u₂ - p.2|
  rw [UCirc_abs, UCirc_abs]; ring

end Circle

#print axioms strM_lattice
#print axioms rho_harnack
#print axioms cont_approx
#print axioms line_cont
#print axioms line_W
#print axioms circ_cont
#print axioms circ_W
end XXZ.AnnalsGibbs.TBA.Axis
end
