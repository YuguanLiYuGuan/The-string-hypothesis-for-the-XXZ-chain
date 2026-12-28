import AnnalsGibbs.ClaudeTBAAsgA

/-!
The two examples of Section 1.3 (01_introduction.tex).

For Δ ≥ 1 and b = z = 0 the solution of (4.2)–(4.4) is e^{l_j} = j(j+2).  Hence H_j/ρ_j = j(j+2), ∫ρ_j = 1/(j(j+1)(j+2)), and
the strings of length j contain the fraction 2j∫ρ_j = 2/(j+1) - 2/(j+2) of the roots.  These fractions add up to one.  By
Theorem A(ii) the fraction of the physical roots in the selected strings of length j tends to this number in probability.

At Δ = 1/2 Definition 1.1 gives three types.  Their angles are 0, {-π/3, π/3} and π modulo 2π.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real BoundedContinuousFunction ENNReal

namespace XXZ.AnnalsGibbs.TBA

/-! ### The densities at b = z = 0 -/

/-- 2/((n+2)(n+3)), n ≥ 0, adds up to one. -/
theorem hasSum_fractions : HasSum (fun n : ℕ => 2 / (((n:ℝ)+2) * (n+3))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by positivity]
  have h1 : ∀ N : ℕ, ∑ n ∈ Finset.range N, 2 / (((n:ℝ)+2) * (n+3)) = 1 - 2 / ((N:ℝ)+2) := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
  simp only [h1]
  have h2 : Tendsto (fun N : ℕ => 2 / ((N:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  simpa using h2.const_sub 1

/-- The statements of the first example for a solution (l,T) at b = z = 0. -/
structure ZeroField {X : Type*} [MeasurableSpace X] (μ : Measure X) (l T : ℕ → X → ℝ) : Prop where
  /-- H_j/ρ_j = j(j+2) at every rapidity -/
  ratio : ∀ j : ℕ, 1 ≤ j → ∀ x, 0 < T j x - holes l T j x ∧ holes l T j x / (T j x - holes l T j x) = j * (j+2)
  /-- ∫ρ_j = 1/(j(j+1)(j+2)) -/
  mass : ∀ j : ℕ, 1 ≤ j → ∫ x, (T j x - holes l T j x) ∂μ = 1 / (j * (j+1) * (j+2))
  /-- the fraction 2j∫ρ_j of the roots -/
  fraction : ∀ j : ℕ, 1 ≤ j → 2 * j * ∫ x, (T j x - holes l T j x) ∂μ = 2 / ((j+1) * (j+2)) ∧
    (2 / ((j+1) * (j+2)) : ℝ) = 2 / (j+1) - 2 / (j+2)
  /-- the fractions of all lengths add up to one -/
  total : HasSum (fun j : ℕ => 2 * ((j+1 : ℕ) : ℝ) * ∫ x, (T (j+1) x - holes l T (j+1) x) ∂μ) 1
  /-- there are 1/2 roots per site -/
  density : densityTBA μ (holes l T) T = 1/2

/-- The first three fractions. -/
theorem ZeroField.first {X : Type*} [MeasurableSpace X] {μ : Measure X} {l T : ℕ → X → ℝ} (h : ZeroField μ l T) :
    2 * ((1:ℕ):ℝ) * ∫ x, (T 1 x - holes l T 1 x) ∂μ = 1/3 ∧ 2 * ((2:ℕ):ℝ) * ∫ x, (T 2 x - holes l T 2 x) ∂μ = 1/6 ∧
      2 * ((3:ℕ):ℝ) * ∫ x, (T 3 x - holes l T 3 x) ∂μ = 1/10 := by
  refine ⟨(h.fraction 1 le_rfl).1.trans ?_, (h.fraction 2 (by norm_num)).1.trans ?_, (h.fraction 3 (by norm_num)).1.trans ?_⟩ <;>
    norm_num

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- At b = z = 0: e^{l_j} = j(j+2), H_j = B_j of (4.6) and ρ_j = B_j/(j(j+2)). -/
theorem Model.zero_field (M : Model X μ) {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g 0 0 l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    Real.exp (l j x) = j * (j+2) ∧ holes l T j x = M.B j x ∧ T j x - holes l T j x = M.B j x / (j * (j+2)) := by
  obtain ⟨e1, e2⟩ := M.solution_eq hl hT hj x
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have h1 : Real.exp (l j x) = j * (j+2) := by
    rw [e1, M.l_ref j hj x, lref, chi_zero_field, chi_zero_field, Real.exp_log (by positivity)]
    push_cast; ring
  have h2 : holes l T j x = M.B j x := by
    rw [M.B_eq_H j hj x, holes, e1, e2]; rfl
  refine ⟨h1, h2, ?_⟩
  rw [← h2, holes, fill, h1]
  have : (0:ℝ) < j * (j+2) := by positivity
  field_simp
  ring

theorem Model.zeroField (M : Model X μ) {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g 0 0 l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) : ZeroField μ l T := by
  have hm : ∀ j : ℕ, 1 ≤ j → ∫ x, (T j x - holes l T j x) ∂μ = 1 / (j * (j+1) * (j+2)) := fun j hj => by
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    simp only [(M.zero_field hl hT hj _).2.2]
    rw [integral_div, M.B_mass n]
    push_cast
    field_simp
    ring
  have hf : ∀ j : ℕ, 1 ≤ j → 2 * j * ∫ x, (T j x - holes l T j x) ∂μ = 2 / ((j+1) * (j+2)) := fun j hj => by
    have hj' : (0:ℝ) < j := by exact_mod_cast hj
    rw [hm j hj]
    field_simp
  have ht : HasSum (fun j : ℕ => 2 * ((j+1 : ℕ) : ℝ) * ∫ x, (T (j+1) x - holes l T (j+1) x) ∂μ) 1 := by
    rw [show (fun j : ℕ => 2 * ((j+1 : ℕ) : ℝ) * ∫ x, (T (j+1) x - holes l T (j+1) x) ∂μ) =
      fun n : ℕ => 2 / (((n:ℝ)+2) * (n+3)) from funext fun j => by rw [hf (j+1) (by omega)]; push_cast; ring_nf]
    exact hasSum_fractions
  refine ⟨fun j hj x => ?_, hm, fun j hj => ⟨hf j hj, by field_simp; ring⟩, ht, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    obtain ⟨-, h2, h3⟩ := M.zero_field hl hT hj x
    have hp := M.B_pos n x
    rw [h3, h2]
    refine ⟨by positivity, ?_⟩
    field_simp
  · unfold densityTBA
    have h1 := ht.div_const 2
    rw [← h1.tsum_eq]
    refine tsum_congr fun j => ?_
    push_cast
    ring

end General

/-- **The first example at Δ = 1**, with H_j(x) = 2j(j+2)/(π(x²+j²)(x²+(j+2)²)). -/
theorem example_isotropic {l T : ℕ → ℝ → ℝ} (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 0 0 l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) :
    ZeroField volume l T ∧ ∀ j : ℕ, 1 ≤ j → ∀ x,
      holes l T j x = 2 * j * (j+2) / (π * (x^2 + (j:ℝ)^2) * (x^2 + ((j:ℝ)+2)^2)) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  exact ⟨lineModel.zeroField hl hT, fun j hj x => (lineModel.zero_field hl hT hj x).2.1.trans (line_B hj x)⟩

/-- **The first example for Δ > 1**: H_j = ((j+2)a_j - j a_{j+2})/(2(j+1)) and the same fractions. -/
theorem example_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) 0 0 l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) :
    ZeroField volume l T ∧ ∀ j : ℕ, 1 ≤ j → ∀ x, holes l T j x =
      ((j+2) * aCirc (j * Real.arcosh Δ) x - j * aCirc ((j+2 : ℕ) * Real.arcosh Δ) x) / (2 * (j+1)) :=
  ⟨(circleModel Δ hΔ).zeroField hl hT, fun _ hj x => ((circleModel Δ hΔ).zero_field hl hT hj x).2.1⟩

/-! ### The fraction of the roots in strings of a given type -/

namespace Asg
section Fraction
variable {X Z ι : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace Z]
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {n : ∀ L, Ω L → ℕ}
  {lam : Measure X} {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G : Set X}

/-- The number of strings of type i. -/
def Strings.num {n : ℕ} (S : Strings len X n) (i : ι) : ℕ := {s | S.t s = i}.ncard

theorem Strings.sum_one {n : ℕ} (S : Strings len X n) (i : ι) : S.sum i (fun _ => 1) = S.num i := by
  classical
  unfold Strings.sum Strings.num
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
  congr 2
  ext s
  simp

/-- If A_L → a and B_L → c > 0 in probability then A_L/B_L → a/c in probability. -/
theorem prob_div {A B : ∀ L, Ω L → ℝ} {a c : ℝ} (hc : c ≠ 0)
    (hA : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |A L ω - a|}) atTop (𝓝 0))
    (hB : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |B L ω - c|}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |A L ω / B L ω - a / c|}) atTop (𝓝 0) := by
  have h1 : ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) (a, c) := continuousAt_fst.div continuousAt_snd hc
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 ε hε
  have h3 : ∀ L, P L {ω | ε ≤ |A L ω / B L ω - a / c|} ≤ P L {ω | δ ≤ |A L ω - a|} + P L {ω | δ ≤ |B L ω - c|} := fun L => by
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h
    have h4 := h2 (x := (A L ω, B L ω)) (by rw [Prod.dist_eq, max_lt_iff]; exact h)
    exact absurd hω (not_le.2 h4)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using (hA δ hδ).add (hB δ hδ))
    (fun _ => zero_le) h3

/-- By Theorem A(ii) the fraction of the physical roots that belong to the strings of type i tends in probability to
len_i · r∫_G ρ_i/ν.  Here n/r is the number of physical roots and n/(rL) → ν. -/
theorem CoveredBy.fraction {r : ℕ} (hr : 0 < r) {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {S : ∀ L ω, Strings len X (n L ω)}
    (h : CoveredBy P r lam len hgt ρ G w S) {ν : ℝ} (hν0 : 0 < ν)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (r * L : ℕ) - ν|}) atTop (𝓝 0)) {i : ι}
    (hi : 1 ≤ len i) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |(len i : ℝ) * (S L ω).num i / ((n L ω : ℝ) / r) -
      len i * (r * ∫ x in G, ρ i x ∂lam) / ν|}) atTop (𝓝 0) := by
  have h1 : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |((S L ω).num i : ℝ) / L - r * ∫ x in G, ρ i x ∂lam|}) atTop (𝓝 0) :=
    fun ε hε => by
      have := h.cen i hi (BoundedContinuousFunction.const X 1) ε hε
      simpa only [BoundedContinuousFunction.const_apply, one_mul, ← Strings.sum_one] using this
  have hl : (0:ℝ) < len i := by exact_mod_cast hi
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h2 := prob_div hν0.ne' h1 hν (ε := ε / len i) (by positivity)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have e : ∀ x y c : ℝ, (len i : ℝ) * x / (y / r) - len i * c / ν = len i * (x / L / (y / (r * L : ℕ)) - c / ν) := fun x y c => by
    push_cast
    rcases eq_or_ne y 0 with h0 | h0
    · rw [h0]; simp only [zero_div, div_zero, zero_sub]; ring
    · field_simp
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [e, abs_mul, abs_of_pos hl, div_le_iff₀' hl]

end Fraction
end Asg

/-! ### The fractions for the open and the periodic chain -/

/-- An even function has the same integral over both halves of the circle. -/
theorem circ_half {f : Circ → ℝ} (hf : Continuous f) (he : ∀ x, f (-x) = f x) :
    2 * ∫ x in Ioo 0 π, f (x : Circ) = ∫ x, f x := by
  have hp := Real.pi_pos
  have hc : Continuous fun x : ℝ => f (x : Circ) := hf.comp (AddCircle.continuous_mk' _)
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => f (x : Circ)) volume a b := fun a b => hc.intervalIntegrable a b
  have h1 : ∫ x, f x = ∫ x in (-π)..π, f (x : Circ) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← AddCircle.integral_preimage (2 * π) (-π) f,
      show -π + 2 * π = π by ring]
  have h2 : ∫ x in (-π)..0, f (x : Circ) = ∫ x in (0:ℝ)..π, f (x : Circ) := by
    have h3 := intervalIntegral.integral_comp_neg (a := 0) (b := π) fun x : ℝ => f (x : Circ)
    rw [neg_zero] at h3
    rw [← h3]
    refine intervalIntegral.integral_congr fun x _ => ?_
    change f ((-x : ℝ) : Circ) = f (x : Circ)
    rw [AddCircle.coe_neg, he]
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi 0 _), h2,
    intervalIntegral.integral_of_le hp.le, integral_Ioc_eq_integral_Ioo]
  ring

theorem Model.rho_even {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (M : Model X μ) (n : ℕ) (x : X) :
    M.B (n+1) (-x) = M.B (n+1) x := by
  unfold Model.B
  rw [M.a_even (n+1), M.a_even (n+1+2)]

namespace Asg
open Raw Axis Lim Seg
open scoped LogQuad
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)]

/-- **The fraction of the roots in strings of length j at Δ = 1 and infinite temperature.**  At b = z = 0 and under the
hypotheses of Theorem A(ii), the selected strings of length j contain the fraction 2/((j+1)(j+2)) of the physical roots in the
limit, in probability, for periodic and for open ends; one third for j = 1, one sixth for j = 2. -/
theorem fraction_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum (holes (l 0 0) (T 0 0)) I) (e : Ends) (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)] {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - 1/2|}) atTop (𝓝 0))
    (h315 : LimitAB lineHeights P I id volume (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1) :
    ∃ S : ∀ L ω, Strings (fun j : ℕ => j) ℝ (n L ω),
      CoveredBy P e.r volume (fun j : ℕ => j) (axisH 1) (fun j x => T 0 0 j x - holes (l 0 0) (T 0 0) j x) (halfR e)
        (fun L ω i => posR (r L ω i)) S ∧
      ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
        |(j:ℝ) * (S L ω).num j / ((n L ω : ℝ) / e.r) - 2 / ((j+1) * (j+2))|}) atTop (𝓝 0) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  obtain ⟨hZ, -⟩ := example_isotropic (hl 0 0) (hT 0 0)
  have hd := (field_isotropic hl hT).deriv_z 0 le_rfl 0
  rw [hZ.density] at hd
  obtain ⟨S, hS⟩ := (thmAii_isotropic hl hT le_rfl hd hI e P r hr hν h315).strings
  refine ⟨S, hS, fun j hj ε hε => ?_⟩
  have h1 := hS.fraction (by cases e <;> norm_num [Ends.r]) (ν := 1/2) (by norm_num) hν hj hε
  have hl' := hl 0 0; have hT' := hT 0 0
  rw [← hs] at hl' hT'
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have h2 : (e.r : ℝ) * ∫ x in halfR e, (T 0 0 (m+1) x - holes (l 0 0) (T 0 0) (m+1) x) =
      ∫ x, (T 0 0 (m+1) x - holes (l 0 0) (T 0 0) (m+1) x) := by
    cases e with
    | per tw h0 => simp only [Ends.r, halfR, Nat.cast_one, one_mul, setIntegral_univ]
    | op gm gp =>
      have h3 := integral_comp_abs (f := fun x => T 0 0 (m+1) x - holes (l 0 0) (T 0 0) (m+1) x)
      simp only [Ends.r, halfR, Nat.cast_ofNat]
      rw [← h3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have he : ∀ x, T 0 0 (m+1) (-x) - holes (l 0 0) (T 0 0) (m+1) (-x) = T 0 0 (m+1) x - holes (l 0 0) (T 0 0) (m+1) x :=
        fun x => by rw [(lineModel.zero_field hl' hT' hj _).2.2, (lineModel.zero_field hl' hT' hj _).2.2, lineModel.rho_even]
      rcases abs_choice x with h | h <;> simp only [h, he]
  have h4 := (hZ.fraction (m+1) hj).1
  have h5 : ((m+1 : ℕ) : ℝ) * (e.r * ∫ x in halfR e, (T 0 0 (m+1) x - holes (l 0 0) (T 0 0) (m+1) x)) / (1/2) =
      2 / ((((m+1 : ℕ) : ℝ) + 1) * (((m+1 : ℕ) : ℝ) + 2)) := by rw [h2, ← h4]; ring
  rw [← h5]
  exact h1

/-- **The fraction of the roots in strings of length j for Δ > 1 and infinite temperature**, as `fraction_isotropic`. -/
theorem fraction_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum (holes (l 0 0) (T 0 0)) I) (e : Ends) (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)] {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - 1/2|}) atTop (𝓝 0))
    (h315 : LimitAB (circHeights Δ hΔ) P I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π)))
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)) :
    ∃ S : ∀ L ω, Strings (fun j : ℕ => j) Circ (n L ω),
      CoveredBy P e.r volume (fun j : ℕ => j) (axisH (Real.arcosh Δ)) (fun j x => T 0 0 j x - holes (l 0 0) (T 0 0) j x) (halfC e)
        (fun L ω i => posC (r L ω i)) S ∧
      ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
        |(j:ℝ) * (S L ω).num j / ((n L ω : ℝ) / e.r) - 2 / ((j+1) * (j+2))|}) atTop (𝓝 0) := by
  obtain ⟨hZ, -⟩ := example_easyAxis hΔ (hl 0 0) (hT 0 0)
  have hd := (field_easyAxis hΔ hl hT).deriv_z 0 le_rfl 0
  rw [hZ.density] at hd
  obtain ⟨S, hS⟩ := (thmAii_easyAxis hΔ hl hT le_rfl hd hI e P r hr hν h315).strings
  refine ⟨S, hS, fun j hj ε hε => ?_⟩
  have h1 := hS.fraction (by cases e <;> norm_num [Ends.r]) (ν := 1/2) (by norm_num) hν hj hε
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have e0 : (fun x => T 0 0 (m+1) x - holes (l 0 0) (T 0 0) (m+1) x) =
      fun x => (circleModel Δ hΔ).B (m+1) x / (((m+1 : ℕ):ℝ) * (((m+1 : ℕ):ℝ)+2)) :=
    funext fun x => ((circleModel Δ hΔ).zero_field (hl 0 0) (hT 0 0) hj x).2.2
  have h2 : (e.r : ℝ) * ∫ x in halfC e, (T 0 0 (m+1) x - holes (l 0 0) (T 0 0) (m+1) x) =
      ∫ x, (T 0 0 (m+1) x - holes (l 0 0) (T 0 0) (m+1) x) := by
    cases e with
    | per tw h0 => simp only [Ends.r, halfC, Nat.cast_one, one_mul, setIntegral_univ]
    | op gm gp =>
      have h3 := circ_half (f := fun x => T 0 0 (m+1) x - holes (l 0 0) (T 0 0) (m+1) x)
        (by rw [e0]; exact ((circleModel Δ hΔ).B_cont m).div_const _)
        (fun x => by rw [congrFun e0 (-x), congrFun e0 x, (circleModel Δ hΔ).rho_even])
      rw [← h3, halfC_integral gm gp fun x => T 0 0 (m+1) x - holes (l 0 0) (T 0 0) (m+1) x]
      simp only [Ends.r, Nat.cast_ofNat]
  have h4 := (hZ.fraction (m+1) hj).1
  have h5 : ((m+1 : ℕ) : ℝ) * (e.r * ∫ x in halfC e, (T 0 0 (m+1) x - holes (l 0 0) (T 0 0) (m+1) x)) / (1/2) =
      2 / ((((m+1 : ℕ) : ℝ) + 1) * (((m+1 : ℕ) : ℝ) + 2)) := by rw [h2, ← h4]; ring
  rw [← h5]
  exact h1

end Asg

/-! ### Δ = 1/2 -/

namespace Plane
open Species

theorem isLen_third : IsLen (1/3) ((2:ℕ):ℕ∞) where
  pos := by norm_num
  le_half := by norm_num
  d_pos j h1 h2 := by
    have h3 : j < 2 := by exact_mod_cast h2
    obtain rfl : j = 1 := by omega
    change (0:ℝ) < (1 - 1/3) - 1/3
    norm_num
  last J hJ := by
    obtain rfl : J = 2 := by exact_mod_cast hJ.symm
    refine ⟨by norm_num, ?_⟩
    have h : ¬ (row (1/3) 1).d < (row (1/3) 1).c := by
      change ¬ ((1 - 1/3 : ℝ) - 1/3 < 1/3); norm_num
    change ((row (1/3) 1).next).d = 0
    rw [Step.next_not _ h]
    change ((1 - 1/3 : ℝ) - 1/3) - 1/3 = 0
    norm_num

theorem row_third : row (1/3) 2 = ⟨2, (1 - 1/3) - 1/3, 1, 1, 1/3⟩ := by
  have h : ¬ (row (1/3) 1).d < (row (1/3) 1).c := by
    change ¬ ((1 - 1/3 : ℝ) - 1/3 < 1/3); norm_num
  change (row (1/3) 1).next = _
  rw [Step.next_not _ h]
  rfl

/-- **The second example.**  At Δ = 1/2 = cos(π/3) there are three types.  They have the lengths 1, 2, 1 and the angles
0, {-π/3, π/3} and -π ≡ π modulo 2π. -/
theorem example_third : Real.cos (π * (1/3)) = 1/2 ∧ len (1/3) = ((2:ℕ):ℕ∞) ∧
    (∀ i : Sp ((2:ℕ):ℕ∞), i.1 = U 1 ∨ i.1 = U 2 ∨ i.1 = V 2) ∧
    ((U 1).len (1/3) = 1 ∧ angle (1/3) (U 1) 1 = 0) ∧
    ((U 2).len (1/3) = 2 ∧ angle (1/3) (U 2) 1 = -(π/3) ∧ angle (1/3) (U 2) 2 = π/3) ∧
    ((V 2).len (1/3) = 1 ∧ ((angle (1/3) (V 2) 1 : ℝ) : Circ) = (π : ℝ)) := by
  have hU2 : (U 2).len (1/3) = 2 ∧ (U 2).wid (1/3) = 1/3 ∧ (U 2).sg (1/3) = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · change (row (1/3) 2).u = 2; rw [row_third]
    · change (row (1/3) 2).A = 1/3; rw [row_third]; norm_num
    · change (row (1/3) 2).σ = 1; rw [row_third]
  have hV2 : (V 2).len (1/3) = 1 ∧ (V 2).wid (1/3) = 1/3 ∧ (V 2).sg (1/3) = -1 := by
    refine ⟨?_, ?_, ?_⟩
    · change (row (1/3) 2).v = 1; rw [row_third]
    · change (row (1/3) 2).c = 1/3; rw [row_third]
    · change -(row (1/3) 2).σ = -1; rw [row_third]
  have hU1 : (U 1).wid (1/3) = 2/3 ∧ (U 1).sg (1/3) = 1 := ⟨by change (1 - 1/3 : ℝ) = 2/3; norm_num, rfl⟩
  refine ⟨by rw [show π * (1/3) = π/3 by ring, Real.cos_pi_div_three], isLen_third.eq_len.symm, ?_, ⟨rfl, ?_⟩,
    ⟨hU2.1, ?_, ?_⟩, hV2.1, ?_⟩
  · rintro ⟨i, hi⟩
    cases i with
    | U i =>
      have h1 : i ≤ 2 := by exact_mod_cast hi.2
      have h2 : 1 ≤ i := hi.1
      interval_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | V i =>
      obtain rfl : i = 2 := by exact_mod_cast hi.2
      exact Or.inr (Or.inr rfl)
  · unfold angle; rw [hU1.1, hU1.2]; push_cast; ring
  · unfold angle; rw [hU2.2.1, hU2.2.2]; push_cast; ring
  · unfold angle; rw [hU2.2.1, hU2.2.2]; push_cast; ring
  · have h : angle (1/3) (V 2) 1 = π - 2 * π := by
      unfold angle; rw [hV2.2.1, hV2.2.2]; push_cast; ring
    rw [h, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]

end Plane

end XXZ.AnnalsGibbs.TBA
end
