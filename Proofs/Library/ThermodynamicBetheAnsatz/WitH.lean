import AnnalsGibbs.ClaudeTBAWitS
import AnnalsGibbs.ClaudeTBAHot

/-!
An example for the hypotheses on the roots in the statement about almost all vectors of a joint eigenbasis,
`Chain.almost_all_vectors` (01_introduction.tex:68-95).

Let x_1, x_2, … be points of the sphere whose empirical measures converge weakly to the normalized string measure at b = z = 0,
Δ = 1.  Give the vector i, with M_i down spins, the points x_1, …, x_m with m = min(M_i, L-M_i), and for open ends in addition
-x_1, …, -x_m.  Under the uniform law m/L → 1/2 in probability, so the roots satisfy (1.6) in probability.  By Theorem A(ii) they
are covered by strings, and the members of the strings can be moved to their ideal positions (`Asg.CoveredBy.snap`).
This holds for every choice of the bases.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Chain
open Seg Axis Lim Asg Raw
open scoped LogQuad

/-! ### Reflection of the string measure -/

/-- An even density gives a measure that is invariant under x ↦ -x. -/
theorem even_density {g : ℝ → ℝ≥0∞} (he : ∀ x, g (-x) = g x) :
    ((volume : Measure ℝ).withDensity g).map (fun x => -x) = volume.withDensity g := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs, ← lintegral_neg_eq_self]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ s
  · rw [indicator_of_mem h, indicator_of_mem (by change - -x ∈ s; rwa [neg_neg]), he]
  · rw [indicator_of_notMem h, indicator_of_notMem (by change ¬ - -x ∈ s; rwa [neg_neg])]

/-- The reflection w ↦ -w of the sphere. -/
def negS : OnePoint ℂ → OnePoint ℂ := OnePoint.map fun w => -w

theorem negS_cont : Continuous negS := (Homeomorph.neg ℂ).onePointCongr.continuous

/-- The string measure with even densities is invariant under w ↦ -w. -/
theorem target_neg_line {ρ : ℕ → ℝ → ℝ} (he : ∀ j, 1 ≤ j → ∀ x, ρ j (-x) = ρ j x) :
    (target volume 1 ρ (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ))).map negS =
      target volume 1 ρ (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) := by
  have hpt : Measurable (fun p : ℝ × ℝ => (((p.1 : ℂ) + p.2 * Complex.I : ℂ) : OnePoint ℂ)) :=
    OnePoint.continuous_coe.measurable.comp (by fun_prop)
  have h1 : Measurable fun p : ℝ × ℝ => (p.1, -p.2) := by fun_prop
  have h2 : Measurable fun p : ℝ × ℝ => (-p.1, p.2) := by fun_prop
  have h3 : (strM volume 1 ρ).map (fun p : ℝ × ℝ => (-p.1, p.2)) = strM volume 1 ρ := by
    unfold strM
    rw [Measure.map_sum h2.aemeasurable]
    congr 1
    funext j
    unfold rowM
    rw [Measure.map_finset_sum h2.aemeasurable]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hj : 1 ≤ j := by rw [Finset.mem_Icc] at hk; omega
    conv_rhs => rw [← even_density (g := fun x => ENNReal.ofReal (ρ j x)) fun x => by rw [he j hj]]
    rw [Measure.map_map h2 (meas_lift _), Measure.map_map (meas_lift _) measurable_neg]
    rfl
  rw [← strM_map 1 ρ (pt := fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) hpt, Measure.map_map negS_cont.measurable hpt]
  conv_rhs => rw [← h3, ← strM_symm, Measure.map_map h2 h1, Measure.map_map hpt (h2.comp h1)]
  congr 1
  funext p
  change (((-((p.1 : ℂ) + p.2 * Complex.I)) : ℂ) : OnePoint ℂ) =
    ((((-p.1 : ℝ) : ℂ) + ((-p.2 : ℝ) : ℂ) * Complex.I : ℂ) : OnePoint ℂ)
  congr 1
  push_cast
  ring

/-! ### Lists with reflected points -/

section Lists
variable {E : Type*} (x : ℕ → E) (J : E → E)

/-- The points x_0, …, x_{m-1}, followed by their images under J. -/
def dbl (m a : ℕ) : E := if a < m then x a else J (x (a - m))

theorem sum_dbl (F : E → ℝ) (m : ℕ) : ∑ a ∈ Finset.range m, F (dbl x J m a) = ∑ a ∈ Finset.range m, F (x a) :=
  Finset.sum_congr rfl fun a ha => by unfold dbl; rw [ite_eq_left (Finset.mem_range.1 ha)]

theorem sum_dbl_two (F : E → ℝ) (m : ℕ) : ∑ a ∈ Finset.range (2*m), F (dbl x J m a) =
    ∑ a ∈ Finset.range m, F (x a) + ∑ a ∈ Finset.range m, F (J (x a)) := by
  rw [two_mul, Finset.sum_range_add, sum_dbl]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold dbl
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The exchange of the two halves of a list of length 2m. -/
def swapHalf (m : ℕ) : Equiv.Perm (Fin (2*m)) :=
  Function.Involutive.toPerm
    (fun a => if h : (a:ℕ) < m then ⟨a + m, by omega⟩ else ⟨a - m, by omega⟩) fun a => by
      by_cases h : (a:ℕ) < m
      · simp only [h, dite_eq_left]
        rw [dite_eq_right (by simp)]
        ext; simp
      · simp only [h, dite_eq_right, not_false_eq_true]
        have h2 := a.2
        rw [dite_eq_left (by omega)]
        ext; simp; omega

theorem swapHalf_val (m : ℕ) (a : Fin (2*m)) : ((swapHalf m a : Fin (2*m)) : ℕ) = if (a:ℕ) < m then (a:ℕ) + m else a - m := by
  change ((if h : (a:ℕ) < m then (⟨a + m, by omega⟩ : Fin (2*m)) else ⟨a - m, by omega⟩ : Fin (2*m)) : ℕ) = _
  split <;> rfl

theorem dbl_swap (hJ : ∀ p, J (J p) = p) (m : ℕ) (a : Fin (2*m)) : dbl x J m (swapHalf m a) = J (dbl x J m a) := by
  have h2 := a.2
  unfold dbl
  rw [swapHalf_val]
  by_cases h : (a:ℕ) < m
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega), Nat.add_sub_cancel]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega), hJ]

end Lists

/-! ### Weak convergence under the uniform law -/

theorem half_lim {U : ℕ → ℝ} {c : ℝ} (hU : Tendsto U atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℕ in atTop, ∀ m : ℕ, |(m:ℝ)/L - 1/2| < δ → |(m:ℝ)/L * U m - 1/2 * c| < ε := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hU (ε/2) (by positivity)
  have hc : 0 < |c| + ε := by positivity
  refine ⟨min (1/4) (ε / (4 * (|c| + ε))), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4*K+1)] with L hL m hm
  have hL0 : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have h1 := (abs_lt.1 (hm.trans_le (min_le_left _ _))).1
  have h2 : (1:ℝ)/4 * L < m := by rw [← lt_div_iff₀ hL0]; linarith
  have h3 : K ≤ m := by
    have h4 : ((4*K+1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
    push_cast at h4
    have h5 : (K:ℝ) < m := by linarith
    exact_mod_cast h5.le
  have h4 := hK m h3
  rw [Real.dist_eq] at h4
  have h5 : |U m| ≤ |c| + ε := by
    have := abs_add_le c (U m - c)
    rw [add_sub_cancel] at this
    linarith
  have h6 : |(m:ℝ)/L - 1/2| * |U m| ≤ ε / 4 := by
    calc |(m:ℝ)/L - 1/2| * |U m| ≤ (ε / (4 * (|c| + ε))) * (|c| + ε) :=
          mul_le_mul (hm.le.trans (min_le_right _ _)) h5 (abs_nonneg _) (by positivity)
      _ = ε / 4 := by field_simp
  calc |(m:ℝ)/L * U m - 1/2 * c| = |((m:ℝ)/L - 1/2) * U m + 1/2 * (U m - c)| := by congr 1; ring
    _ ≤ |((m:ℝ)/L - 1/2) * U m| + |1/2 * (U m - c)| := abs_add_le _ _
    _ < ε := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      linarith

section Uniform
variable {E : Type*} [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The points given to the vector i: x_1, …, x_m with m = min(M_i, L-M_i), and for open ends also their images under J. -/
def vecList (e : Ends) (x : ℕ → E) (J : E → E) {A : ∀ L, Matrix (Conf L) (Conf L) ℂ} (B : ∀ L, EigBasis (A L)) (L : ℕ)
    (i : Conf L) (a : Fin (e.r * min ((B L).M i) (L - (B L).M i))) : E := dbl x J (min ((B L).M i) (L - (B L).M i)) a

/-- Under the uniform law their measures converge weakly in probability to half of the limiting distribution of the points. -/
theorem vecList_weak {A : ∀ L, Matrix (Conf L) (Conf L) ℂ} (B : ∀ L, EigBasis (A L)) (e : Ends) {J : E → E} (hJ : Continuous J)
    {π₀ : Measure E} (hπ : π₀.map J = π₀) {x : ℕ → E}
    (hx : ∀ f : C(E, ℝ), Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (x i)) atTop (𝓝 (∫ y, f y ∂π₀)))
    (f : C(E, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => (B L).law 0 0 {i | ε ≤ |∫ p, f p ∂(rootM (e.r * L) (vecList e x J B L i)) - 1/2 * ∫ y, f y ∂π₀|})
      atTop (𝓝 0) := by
  let fJ : C(E, ℝ) := ⟨fun p => f (J p), f.continuous.comp hJ⟩
  have h1 : ∫ y, fJ y ∂π₀ = ∫ y, f y ∂π₀ := by
    conv_rhs => rw [← hπ]
    exact (integral_map hJ.measurable.aemeasurable f.continuous.aestronglyMeasurable).symm
  have h2 := hx fJ
  rw [h1] at h2
  obtain ⟨U, hU, hV⟩ : ∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 (∫ y, f y ∂π₀)) ∧ ∀ L i,
      ∫ p, f p ∂(rootM (e.r * L) (vecList e x J B L i)) =
        ((min ((B L).M i) (L - (B L).M i) : ℕ) : ℝ) / L * U (min ((B L).M i) (L - (B L).M i)) := by
    cases e with
    | per tw h0 =>
      refine ⟨_, hx f, fun L i => ?_⟩
      rw [integral_rootM _ _ f.continuous.measurable]
      unfold vecList
      set m := min ((B L).M i) (L - (B L).M i) with hm
      have e1 : ∑ a : Fin ((Ends.per tw h0).r * m), f (dbl x J m a) = ∑ a ∈ Finset.range m, f (x a) := by
        rw [Fin.sum_univ_eq_sum_range (fun a => f (dbl x J m a)), show (Ends.per tw h0).r * m = m from one_mul m, sum_dbl]
      rw [e1, show (Ends.per tw h0).r * L = L from one_mul L]
      rcases Nat.eq_zero_or_pos m with h3 | h3
      · simp [h3]
      · have h4 : (m : ℝ) ≠ 0 := by exact_mod_cast h3.ne'
        field_simp
    | op gm gp =>
      have h3 := ((hx f).add h2).div_const 2
      rw [add_self_div_two] at h3
      refine ⟨_, h3, fun L i => ?_⟩
      rw [integral_rootM _ _ f.continuous.measurable]
      unfold vecList
      set m := min ((B L).M i) (L - (B L).M i) with hm
      have e1 : ∑ a : Fin ((Ends.op gm gp).r * m), f (dbl x J m a) =
          ∑ a ∈ Finset.range m, f (x a) + ∑ a ∈ Finset.range m, f (J (x a)) := by
        rw [Fin.sum_univ_eq_sum_range (fun a => f (dbl x J m a)), show (Ends.op gm gp).r * m = 2 * m from rfl, sum_dbl_two]
      rw [e1, show (Ends.op gm gp).r * L = 2 * L from rfl]
      change _ = (m:ℝ) / L * (((m:ℝ)⁻¹ * ∑ a ∈ Finset.range m, f (x a) + (m:ℝ)⁻¹ * ∑ a ∈ Finset.range m, f (J (x a))) / 2)
      rcases Nat.eq_zero_or_pos m with h3 | h3
      · simp [h3]
      · have h4 : (m : ℝ) ≠ 0 := by exact_mod_cast h3.ne'
        push_cast
        field_simp
  obtain ⟨δ, hδ, h3⟩ := half_lim hU hε
  obtain ⟨c, hc, h4⟩ := hot_concentration B 0 hδ
  have h5 : Tendsto (fun L : ℕ => 2 * Real.exp (-(c * L))) atTop (𝓝 0) := by
    have h6 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul 2
    simpa using h6
  refine (ENNReal.tendsto_toReal_iff (fun L => measure_ne_top _ _) ENNReal.zero_ne_top).1 ?_
  rw [ENNReal.toReal_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ h5
  filter_upwards [h3, h4, eventually_gt_atTop 0] with L h6 h7 hL
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  refine (measureReal_mono fun i hi => ?_).trans h7
  change ε ≤ _ at hi
  change δ ≤ |((B L).M i : ℝ) / L - (1 + Real.tanh (0/2)) / 2|
  by_contra h8
  rw [not_le, zero_div, Real.tanh_zero, add_zero] at h8
  refine absurd hi (not_le.2 ?_)
  rw [hV]
  refine h6 _ ?_
  have hM := M_le (B L) i
  have h9 : ((min ((B L).M i) (L - (B L).M i) : ℕ) : ℝ) / L - 1/2 = -|((B L).M i : ℝ) / L - 1/2| := by
    rw [Nat.cast_min, Nat.cast_sub hM, ← min_div_div_right hL'.le, sub_div, div_self hL'.ne']
    rcases le_total ((B L).M i / (L:ℝ)) (1/2) with h | h
    · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
  rw [h9, abs_neg, abs_abs]
  exact h8

end Uniform

/-! ### The example -/

/-- **The hypotheses of `almost_all_vectors` on the roots hold together.**  For every choice of joint eigenbases and every kind of
ends there are lists of r min(M_i, L-M_i) lifted roots and strings at Δ = 1, b = z = 0, that satisfy the conclusions of
Theorem A(ii) and of Theorem 6.1 for h_L = √L + (log 2)/2 under the uniform law; at most the fraction (r-1)/r of the lifts lies
over the exterior of the half line. -/
theorem almost_all_vectors_inst {A : ∀ L, Matrix (Conf L) (Conf L) ℂ} (B : ∀ L, EigBasis (A L)) (e : Ends) {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 0 0 l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) :
    ∃ (w : ∀ L (i : Conf L), Fin (e.r * min ((B L).M i) (L - (B L).M i)) → Option (ℝ × ℝ))
      (S : ∀ L (i : Conf L), Strings (fun j : ℕ => j) ℝ (e.r * min ((B L).M i) (L - (B L).M i))),
      (∀ L i, e.r * hits (w L i) ((closure (halfR e))ᶜ ×ˢ univ) ≤ (e.r - 1) * (e.r * min ((B L).M i) (L - (B L).M i))) ∧
      CoveredBy (fun L => (B L).law 0 0) e.r volume (fun j : ℕ => j) (axisH 1) (fun j x => T j x - holes l T j x) (halfR e) w S ∧
      Tendsto (fun L => (B L).law 0 0 {i | ¬ (S L i).Near (axisH 1) (halfR e) (w L i) (Real.exp (-√L) / √2)}) atTop (𝓝 0) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hl' : NonlinearTBA volume lineModel.S.s lineModel.g 0 0 l := by rw [hs]; exact hl
  have hT' : LinearTBA volume lineModel.S.s (fun j x => fill (l j x)) T := by rw [hs]; exact hT
  have C : Competitor volume lineModel.S.s (holes l T) T := equilibrium_competitor lineModel hl' hT'
  have hpt : Measurable (fun p : ℝ × ℝ => (((p.1 : ℂ) + p.2 * Complex.I : ℂ) : OnePoint ℂ)) :=
    OnePoint.continuous_coe.measurable.comp (by fun_prop)
  have hfin := target_finite C 1 (pt := fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) hpt
  have hν := (target_mass (M := lineModel) C 1 (pt := fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) hpt).1
  rw [(lineModel.zeroField hl' hT').density] at hν
  have he : ∀ j, 1 ≤ j → ∀ x, T j (-x) - holes l T j (-x) = T j x - holes l T j x := by
    intro j hj x
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [(lineModel.zero_field hl' hT' hj _).2.2, (lineModel.zero_field hl' hT' hj _).2.2, lineModel.rho_even]
  have hinv := target_neg_line (ρ := fun j x => T j x - holes l T j x) he
  set m₀ := target volume 1 (fun j x => T j x - holes l T j x) (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) with hm₀
  have h2 : m₀ univ = ENNReal.ofReal (1/2) := by
    rw [← hν, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h3 : ENNReal.ofReal (1/2) ≠ 0 := by simp
  have : IsProbabilityMeasure ((m₀ univ)⁻¹ • m₀) := by
    constructor
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (by rw [h2]; exact h3) (measure_ne_top _ _)]
  obtain ⟨x, hx⟩ := exists_points ((m₀ univ)⁻¹ • m₀)
  have hinv' : ((m₀ univ)⁻¹ • m₀).map negS = (m₀ univ)⁻¹ • m₀ := by
    rw [Measure.map_smul _ negS_cont.measurable.aemeasurable, hinv]
  have hh : ∀ f : C(OnePoint ℂ, ℝ), 1/2 * ∫ y, f y ∂((m₀ univ)⁻¹ • m₀) = ∫ y, f y ∂m₀ := fun f => by
    rw [integral_smul_measure, h2, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    ring
  obtain ⟨S, hS⟩ := (assigned_R e 1 (Dn.of_competitor (M := lineModel) C) (P := fun L => (B L).law 0 0)
    (r := vecList e x negS B) fun f ε hε => by
      have h4 := vecList_weak B e negS_cont hinv' hx f hε
      rw [hh] at h4
      exact h4).strings
  obtain ⟨u, -, h4, h5, h6⟩ := hS.snap (pos := posR) (sec := sphR) (u := vecList e x negS B) fun q => by simp [posR, sphR]
  refine ⟨fun L i a => posR (u L i a), fun L i => S L i, fun L i => ?_, h5, h6 _ fun L => by positivity⟩
  rw [h4]
  refine exterior_R e ?_
  cases e with
  | per tw h0 => trivial
  | op gm gp =>
    refine ⟨swapHalf _, fun a => ?_⟩
    have h7 : ∀ p : OnePoint ℂ, posR (negS p) = (posR p).map fun q => (-q.1, -q.2) := by
      intro p
      induction p using OnePoint.rec with
      | infty => rfl
      | coe w => rfl
    have h8 : ∀ p, negS (negS p) = p := by
      intro p
      induction p using OnePoint.rec with
      | infty => rfl
      | coe w => change (((- -w) : ℂ) : OnePoint ℂ) = w; rw [neg_neg]
    rw [← h7]
    exact congrArg posR (dbl_swap x negS h8 _ a)

#print axioms almost_all_vectors_inst
end XXZ.AnnalsGibbs.TBA.Chain
end
