import AnnalsGibbs.ClaudeTBAWitA
import AnnalsGibbs.ClaudeTBAMomEx
import AnnalsGibbs.ClaudeTBALemma41
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.HasLawExists

/-!
The hypotheses of Theorem A(i) for Δ ≥ 1 (`thmA_isotropic`, `thmA_easyAxis`) hold together.

Every probability measure on a compact metrizable space is the weak limit of empirical measures of a sequence of points, by the
strong law of large numbers for a dense sequence of continuous functions.  With the conjugate points added, this gives for each
solution of (4.2)–(4.4) lists of n_L ≤ ν rL points, invariant under conjugation, with n_L/(rL) → ν, whose measures converge weakly
to the string measure.  By the converse of (1.6), `limitAB_isotropic` and `limitAB_easyAxis`, their fused sums satisfy (3.15).
The sample spaces have one point.

Main results: `exists_points`, `exists_lists`, `roots_exist_isotropic`, `roots_exist_easyAxis`, `thmA_isotropic_inst`,
`thmA_easyAxis_inst`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open Seg Axis
open scoped LogQuad

/-! ### Points with a given limiting distribution -/
section Points
variable {E : Type*} [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace.SeparableSpace C(E, ℝ)]

/-- Every probability measure on a compact space E with separable C(E,ℝ) is the weak limit of the empirical measures of a sequence
of points. -/
theorem exists_points (π₀ : Measure E) [IsProbabilityMeasure π₀] :
    ∃ x : ℕ → E, ∀ f : C(E, ℝ), Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (x i)) atTop (𝓝 (∫ y, f y ∂π₀)) := by
  obtain ⟨Ω, _, P, X, hX, hlaw, hind, _⟩ := ProbabilityTheory.exists_iid ℕ π₀
  let g : ℕ → C(E, ℝ) := TopologicalSpace.denseSeq C(E, ℝ)
  have hg : DenseRange g := TopologicalSpace.denseRange_denseSeq C(E, ℝ)
  have h1 : ∀ m : ℕ, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, g m (X i ω)) atTop (𝓝 (∫ y, g m y ∂π₀)) := by
    intro m
    have hgm : Measurable (g m) := (g m).continuous.measurable
    have hb : Integrable (g m) π₀ := (BoundedContinuousFunction.mkOfCompact (g m)).integrable π₀
    have h2 := ProbabilityTheory.strong_law_ae_real (μ := P) (fun i ω => g m (X i ω))
      ((hlaw 0).integrable_comp hb) (fun i j hij => (hind.indepFun hij).comp hgm hgm)
      (fun i => ProbabilityTheory.IdentDistrib.comp
        ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [(hlaw i).map_eq, (hlaw 0).map_eq]⟩ hgm)
    have h3 : ∫ ω, g m (X 0 ω) ∂P = ∫ y, g m y ∂π₀ := (hlaw 0).integral_comp hgm.aestronglyMeasurable
    filter_upwards [h2] with ω hω
    rw [h3] at hω
    exact hω.congr fun n => by rw [div_eq_inv_mul]
  obtain ⟨ω, hω⟩ := (ae_all_iff.2 h1).exists
  refine ⟨fun i => X i ω, fun f => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := hg.exists_dist_lt f (show 0 < ε/3 by positivity)
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 (hω m) (ε/3) (by positivity)
  have hd : ∀ y, |f y - g m y| ≤ ε/3 := fun y => by
    rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist y).trans hm.le
  refine ⟨n₀, fun n hn => ?_⟩
  have a1 : |(n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i ω) - (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, g m (X i ω)| ≤ ε/3 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
    have h2 : |∑ i ∈ Finset.range n, (f (X i ω) - g m (X i ω))| ≤ n * (ε/3) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hd _).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp; positivity
    · have : (0:ℝ) < n := by exact_mod_cast hn0
      calc (n:ℝ)⁻¹ * _ ≤ (n:ℝ)⁻¹ * (n * (ε/3)) := by gcongr
        _ = ε/3 := by field_simp
  have a2 : |∫ y, f y ∂π₀ - ∫ y, g m y ∂π₀| ≤ ε/3 := by
    have i1 : Integrable f π₀ := (BoundedContinuousFunction.mkOfCompact f).integrable π₀
    have i2 : Integrable (g m) π₀ := (BoundedContinuousFunction.mkOfCompact (g m)).integrable π₀
    rw [← integral_sub i1 i2]
    have h2 : ∀ᵐ y ∂π₀, ‖f y - g m y‖ ≤ ε/3 := Eventually.of_forall fun y => hd y
    have h3 := norm_integral_le_of_norm_le_const h2
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h3
  have a3 := hn₀ n hn
  rw [Real.dist_eq] at a3 ⊢
  rw [abs_le] at a1 a2
  rw [abs_lt] at a3 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- Finite lists of points, invariant under a continuous involution J, whose measures N_L⁻¹ Σ_i δ_{r_i} converge weakly to a given
J-invariant finite measure. -/
theorem exists_lists {J : E → E} (hJ : Continuous J) (hJJ : ∀ p, J (J p) = p) (m₀ : Measure E) [IsFiniteMeasure m₀]
    (hm : m₀.map J = m₀) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    ∃ (n : ℕ → ℕ) (r : ∀ L, Fin (n L) → E), (∀ L, (n L : ℝ) ≤ m₀.real univ * N L) ∧
      (∀ L, ∃ σ : Equiv.Perm (Fin (n L)), ∀ i, r L (σ i) = J (r L i)) ∧
      Tendsto (fun L => (n L : ℝ) / N L) atTop (𝓝 (m₀.real univ)) ∧
      ∀ f : C(E, ℝ), Tendsto (fun L => ∫ p, f p ∂(rootM (N L) (r L))) atTop (𝓝 (∫ p, f p ∂m₀)) := by
  rcases eq_or_ne m₀ 0 with rfl | h0
  · refine ⟨fun _ => 0, fun _ i => i.elim0, fun L => by simp, fun L => ⟨Equiv.refl _, fun i => i.elim0⟩, by simp, fun f => ?_⟩
    refine tendsto_const_nhds.congr fun L => ?_
    rw [integral_rootM _ _ f.continuous.measurable]
    simp
  set ν := m₀.real univ with hν
  have hν0 : 0 < ν := by
    rw [hν, measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 h0) (measure_ne_top _ _)
  haveI : NeZero m₀ := ⟨h0⟩
  obtain ⟨x, hx⟩ := exists_points ((m₀ univ)⁻¹ • m₀)
  have hint : ∀ f : C(E, ℝ), ∫ y, f y ∂((m₀ univ)⁻¹ • m₀) = ν⁻¹ * ∫ y, f y ∂m₀ := fun f => by
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rfl
  let k : ℕ → ℕ := fun L => ⌊ν / 2 * N L⌋₊
  have hNr : Tendsto (fun L => (N L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hk1 : Tendsto (fun L => (k L : ℝ) / N L) atTop (𝓝 (ν/2)) :=
    (tendsto_nat_floor_mul_div_atTop (by positivity : (0:ℝ) ≤ ν/2)).comp hNr
  have hk2 : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp (hNr.const_mul_atTop (by positivity))
  refine ⟨fun L => k L + k L, fun L => Fin.append (fun i : Fin (k L) => x i) (fun i : Fin (k L) => J (x i)), fun L => ?_,
    fun L => ?_, ?_, fun f => ?_⟩
  · have h1 : (k L : ℝ) ≤ ν / 2 * N L := Nat.floor_le (by positivity)
    push_cast
    linarith
  · refine ⟨finAddFlip, fun i => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · beta_reduce
      rw [finAddFlip_apply_castAdd, Fin.append_right, Fin.append_left]
    · beta_reduce
      rw [finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right, hJJ]
  · have h1 := hk1.add hk1
    rw [add_halves] at h1
    refine h1.congr fun L => ?_
    push_cast
    rw [add_div]
  · let fJ : C(E, ℝ) := ⟨fun p => f (J p), f.continuous.comp hJ⟩
    have h1 : ∫ y, fJ y ∂m₀ = ∫ y, f y ∂m₀ := by
      conv_rhs => rw [← hm]
      exact (integral_map hJ.measurable.aemeasurable f.continuous.aestronglyMeasurable).symm
    have h2 := hk1.mul (((hx f).comp hk2).add ((hx fJ).comp hk2))
    rw [hint, hint, h1, show ν/2 * (ν⁻¹ * ∫ y, f y ∂m₀ + ν⁻¹ * ∫ y, f y ∂m₀) = ∫ y, f y ∂m₀ by field_simp; ring] at h2
    refine h2.congr fun L => ?_
    rw [integral_rootM _ _ f.continuous.measurable, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Function.comp]
    rw [Fin.sum_univ_eq_sum_range (fun i => f (x i)) (k L), Fin.sum_univ_eq_sum_range (fun i => f (J (x i))) (k L)]
    change (k L : ℝ) / N L * ((k L : ℝ)⁻¹ * ∑ i ∈ Finset.range (k L), f (x i) +
      (k L : ℝ)⁻¹ * ∑ i ∈ Finset.range (k L), f (J (x i))) = _
    rcases Nat.eq_zero_or_pos (k L) with h3 | h3
    · simp [h3]
    · have h4 : (k L : ℝ) ≠ 0 := by exact_mod_cast h3.ne'
      field_simp

end Points

/-- Convergence of a sequence of numbers as convergence in probability on one-point spaces. -/
theorem dirac_tendsto {u : ℕ → ℝ} {ν : ℝ} (h : Tendsto u atTop (𝓝 ν)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => (Measure.dirac () : Measure Unit) {_ω | ε ≤ |u L - ν|}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Metric.tendsto_nhds.1 h) ε hε] with L hL
  rw [Real.dist_eq] at hL
  have : {_ω : Unit | ε ≤ |u L - ν|} = ∅ := by ext; simpa using hL
  rw [this, measure_empty]

/-! ### Δ = 1 -/

theorem conj_conj (p : OnePoint ℂ) : OnePoint.map (starRingEnd ℂ) (OnePoint.map (starRingEnd ℂ) p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe w => change (((starRingEnd ℂ) ((starRingEnd ℂ) w) : ℂ) : OnePoint ℂ) = w; rw [Complex.conj_conj]

/-- The string measure on the sphere is invariant under conjugation. -/
theorem target_conj_line (ρ : ℕ → ℝ → ℝ) :
    (target volume 1 ρ (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ))).map (OnePoint.map (starRingEnd ℂ)) =
      target volume 1 ρ (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) := by
  have hpt : Measurable (fun p : ℝ × ℝ => (((p.1 : ℂ) + p.2 * Complex.I : ℂ) : OnePoint ℂ)) :=
    OnePoint.continuous_coe.measurable.comp (by fun_prop)
  have hneg : Measurable fun p : ℝ × ℝ => (p.1, -p.2) := by fun_prop
  rw [← strM_map 1 ρ (pt := fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) hpt, Measure.map_map conj_cont.measurable hpt]
  conv_rhs => rw [← strM_symm, Measure.map_map hpt hneg]
  congr 1
  funext p
  change (((starRingEnd ℂ) ((p.1 : ℂ) + p.2 * Complex.I) : ℂ) : OnePoint ℂ) =
    (((p.1 : ℂ) + ((-p.2 : ℝ) : ℂ) * Complex.I : ℂ) : OnePoint ℂ)
  congr 1
  simp

/-- **Roots with (3.15) at Δ = 1.**  For every solution l, T of (4.2)–(4.4) and every kind of ends there are lists r_L of
n_L ≤ ν rL points of the sphere, invariant under conjugation, with n_L/(rL) → ν = Σ_j j∫ρ_j, whose fused sums satisfy (3.15). -/
theorem roots_exist_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum (holes l T) I) (e : Ends) :
    ∃ (n : ℕ → ℕ) (r : ∀ L, Fin (n L) → OnePoint ℂ),
      (∀ L, (n L : ℝ) ≤ densityTBA volume (holes l T) T * (e.r * L : ℕ)) ∧
      (∀ L, ∃ σ : Equiv.Perm (Fin (n L)), ∀ i, r L (σ i) = OnePoint.map (starRingEnd ℂ) (r L i)) ∧
      Tendsto (fun L => (n L : ℝ) / (e.r * L : ℕ)) atTop (𝓝 (densityTBA volume (holes l T) T)) ∧
      LimitAB (Ω := fun _ => Unit) lineHeights (fun _ => Measure.dirac ()) I id volume (fun L => ((e.r * L : ℕ) : ℝ)) fun L _ =>
        fused (e.h id (fun _ => 1) Complex.I L) (Qline (r L)) 1 := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have C : Competitor volume lineModel.S.s (holes l T) T :=
    equilibrium_competitor lineModel (by rw [hs]; exact hl) (by rw [hs]; exact hT)
  have hpt : Measurable (fun p : ℝ × ℝ => (((p.1 : ℂ) + p.2 * Complex.I : ℂ) : OnePoint ℂ)) :=
    OnePoint.continuous_coe.measurable.comp (by fun_prop)
  haveI hfin := target_finite C 1 (pt := fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) hpt
  have hν := (target_mass (M := lineModel) C 1 (pt := fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) hpt).1
  obtain ⟨n, r, h1, h2, h3, h4⟩ :=
    exists_lists conj_cont conj_conj _ (target_conj_line fun j x => T j x - holes l T j x) e.tendsto_rL
  rw [hν] at h3
  refine ⟨n, r, fun L => by rw [← hν]; exact h1 L, h2, h3, ?_⟩
  have h5 := limitAB_isotropic hl hT hI (Ω := fun _ => Unit) (fun _ => Measure.dirac ()) e.tendsto_rL (n := fun L _ => n L)
    (fun L _ => r L) (c := fun _ => e.c₀ id (fun _ => 1) Complex.I)
    (fun _ l => e.c₀_meas Complex.I differentiable_id (differentiable_const _) l)
    (fun k => edge_ae e.tendsto_rL (e.c₀_ae differentiable_id (differentiable_const _) rfl one_ne_zero ⟨1, one_ne_zero⟩) k)
    fun f ε hε => dirac_tendsto (h4 f) hε
  have e1 : ∀ L, e.h id (fun _ => 1) Complex.I L =
      fun (l : ℕ) w => e.c₀ id (fun _ => 1) Complex.I l w * ((w + 2 * l * Complex.I) / 2) ^ (e.r * L) := by
    intro L
    funext l w
    rw [e.h_eq]
    congr 2
    change w/2 + l * Complex.I = _
    ring
  simp only [e1]
  exact h5

/-- **All hypotheses of `thmA_isotropic` hold together.**  For every b, every 0 < ν ≤ 1/2 and every kind of ends there are
functions, a field z ≤ 0 and roots, with one-point sample spaces, that satisfy the hypotheses of Theorem A(i) at Δ = 1. -/
theorem thmA_isotropic_inst (b : ℝ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) (e : Ends) :
    ∃ (l T : ℝ → ℝ → ℕ → ℝ → ℝ) (z : ℝ) (I : ℕ → ℝ → ℝ → ℝ) (n : ℕ → ℕ) (r : ∀ L, Fin (n L) → OnePoint ℂ),
      (∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b)) ∧
      (∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b)) ∧ z ≤ 0 ∧
      HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z ∧
      lineHeights.Momentum (holes (l z b) (T z b)) I ∧ (∀ L, (n L : ℝ) ≤ ν * (e.r * L : ℕ)) ∧
      (∀ L, ∃ σ : Equiv.Perm (Fin (n L)), ∀ i, r L (σ i) = OnePoint.map (starRingEnd ℂ) (r L i)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun L => (Measure.dirac () : Measure Unit) {_ω | ε ≤ |(n L : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0)) ∧
      LimitAB (Ω := fun _ => Unit) lineHeights (fun _ => Measure.dirac ()) I id volume (fun L => ((e.r * L : ℕ) : ℝ)) fun L _ =>
        fused (e.h id (fun _ => 1) Complex.I L) (Qline (r L)) 1 := by
  choose l T h using fun z => lemma_4_1_isotropic z
  have hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b) := fun z b => by
    obtain ⟨u, v, h2, -⟩ := h z
    exact (h2 b).1
  have hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b) := by
    intro z b
    obtain ⟨u, v, -, h2, -⟩ := h z
    exact (h2 b).1
  have F := field_isotropic hl hT
  obtain ⟨z, ⟨hz, hd⟩, -⟩ := F.field b ν h0 h1
  have hν : densityTBA volume (holes (l z b) (T z b)) (T z b) = ν := by
    have := (F.deriv_z z hz b).unique hd
    linarith
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hI := lineHeights.IM_momentum (holes_data lineModel (by rw [hs]; exact hl z b) (by rw [hs]; exact hT z b)).1
  obtain ⟨n, r, a1, a2, a3, a4⟩ := roots_exist_isotropic (hl z b) (hT z b) hI e
  rw [hν] at a1 a3
  exact ⟨l, T, z, _, n, r, hl, hT, hz, hd, hI, a1, a2, fun ε hε => dirac_tendsto a3 hε, a4⟩

/-! ### Δ > 1 -/

theorem conjCyl_conjCyl (c : Cyl) : conjCyl (conjCyl c) = c := by
  rcases c with ⟨x, v⟩ | b
  · change (Sum.inl (x, - -v) : Cyl) = _; rw [neg_neg]
  · change (Sum.inr (!!b) : Cyl) = _; rw [Bool.not_not]

theorem invS_invS (p : OnePoint ℂ) : invS (invS p) = p := by
  conv_lhs => rw [← zeta_zinv p]
  rw [← zeta_conj, ← zeta_conj, conjCyl_conjCyl, zeta_zinv]

/-- A representative, with real part in (0, 2π], of the point of the cylinder with its ends whose coordinate e^{iw} is p. -/
def lft (p : OnePoint ℂ) : ℂ ⊕ Bool := Sum.map (fun q : Circ × ℝ => (secC q.1 : ℂ) + q.2 * Complex.I) id (zinv p)

theorem cyl_lft (p : OnePoint ℂ) : cyl (lft p) = zinv p := by
  unfold lft
  rcases zinv p with ⟨x, v⟩ | b
  · change (Sum.inl (((((secC x : ℂ) + v * Complex.I).re : ℝ) : Circ), ((secC x : ℂ) + v * Complex.I).im) : Cyl) = _
    simp [secC_coe]
  · rfl

/-- The string measure on the cylinder is invariant under conjugation. -/
theorem target_conj_circ (t : ℝ) (ρ : ℕ → Circ → ℝ) :
    (target volume t ρ (fun x v => (Sum.inl (x, v) : Cyl))).map conjCyl =
      target volume t ρ (fun x v => (Sum.inl (x, v) : Cyl)) := by
  have hpt : Measurable (fun p : Circ × ℝ => (Sum.inl (p.1, p.2) : Cyl)) := measurable_inl
  have hneg : Measurable fun p : Circ × ℝ => (p.1, -p.2) := measurable_fst.prodMk measurable_snd.neg
  rw [← strM_map t ρ (pt := fun x v => (Sum.inl (x, v) : Cyl)) hpt, Measure.map_map meas_conjCyl hpt]
  conv_rhs => rw [← strM_symm, Measure.map_map hpt hneg]
  rfl

/-- **Roots with (3.15) for Δ > 1.**  For every solution l, T of (4.2)–(4.4) and every kind of ends there are lists r_L of
n_L ≤ ν rL points of the cylinder with its two ends, invariant under conjugation, with n_L/(rL) → ν = Σ_j j∫ρ_j, whose fused sums
satisfy (3.15). -/
theorem roots_exist_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum (holes l T) I) (e : Ends) :
    ∃ (n : ℕ → ℕ) (r : ∀ L, Fin (n L) → ℂ ⊕ Bool),
      (∀ L, (n L : ℝ) ≤ densityTBA volume (holes l T) T * (e.r * L : ℕ)) ∧
      (∀ L, ∃ σ : Equiv.Perm (Fin (n L)), ∀ i, cyl (r L (σ i)) = conjCyl (cyl (r L i))) ∧
      Tendsto (fun L => (n L : ℝ) / (e.r * L : ℕ)) atTop (𝓝 (densityTBA volume (holes l T) T)) ∧
      LimitAB (Ω := fun _ => Unit) (circHeights Δ hΔ) (fun _ => Measure.dirac ()) I (fun x : ℝ => (x : Circ))
        (volume.restrict (Ioc (0:ℝ) (2*π))) (fun L => ((e.r * L : ℕ) : ℝ)) fun L _ =>
          fused (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L)) (Real.arcosh Δ) := by
  have C : Competitor volume (circleModel Δ hΔ).S.s (holes l T) T := equilibrium_competitor (circleModel Δ hΔ) hl hT
  have hpt : Measurable (fun p : Circ × ℝ => (Sum.inl (p.1, p.2) : Cyl)) := measurable_inl
  haveI hfin := target_finite C (Real.arcosh Δ) (pt := fun x v => (Sum.inl (x, v) : Cyl)) hpt
  have hν := (target_mass (M := circleModel Δ hΔ) C (Real.arcosh Δ) (pt := fun x v => (Sum.inl (x, v) : Cyl)) hpt).1
  set m₀ : Measure Cyl :=
    target volume (Real.arcosh Δ) (fun j x => T j x - holes l T j x) (fun x v => (Sum.inl (x, v) : Cyl)) with hm₀
  have hinv : (m₀.map zeta).map invS = m₀.map zeta := by
    rw [Measure.map_map invS_cont.measurable zeta_meas]
    conv_rhs => rw [hm₀, ← target_conj_circ, ← hm₀, Measure.map_map zeta_meas meas_conjCyl]
    congr 1
    exact (funext fun c => zeta_conj c).symm
  obtain ⟨n, p, h1, h2, h3, h4⟩ := exists_lists invS_cont invS_invS (m₀.map zeta) hinv e.tendsto_rL
  have hν' : (m₀.map zeta).real univ = densityTBA volume (holes l T) T := by
    rw [measureReal_def, Measure.map_apply zeta_meas MeasurableSet.univ, preimage_univ, ← measureReal_def, hν]
  rw [hν'] at h3
  refine ⟨n, fun L i => lft (p L i), fun L => by rw [← hν']; exact h1 L, fun L => ?_, h3, ?_⟩
  · obtain ⟨σ, hσ⟩ := h2 L
    refine ⟨σ, fun i => ?_⟩
    rw [cyl_lft, cyl_lft, hσ]
    conv_lhs => rw [← zeta_zinv (p L i), ← zeta_conj, zinv_zeta]
  have h5 : ∀ (f : C(OnePoint ℂ, ℝ)) (ε : ℝ), 0 < ε → Tendsto (fun L => (Measure.dirac () : Measure Unit)
      {_ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cyl ∘ fun i => lft (p L i))) - ∫ q, f (zeta q) ∂m₀|}) atTop (𝓝 0) := by
    intro f ε hε
    refine dirac_tendsto ?_ hε
    have h6 := h4 f
    rw [integral_map zeta_meas.aemeasurable f.continuous.aestronglyMeasurable] at h6
    refine h6.congr fun L => ?_
    rw [integral_rootM _ _ f.continuous.measurable,
      integral_rootM _ _ (f := fun q => f (zeta q)) (f.continuous.measurable.comp zeta_meas)]
    simp only [Function.comp, cyl_lft, zeta_zinv]
  have hc0 : Complex.cos 0 ≠ 0 := by rw [Complex.cos_zero]; exact one_ne_zero
  have hs1 : ∃ v, Complex.sin v ≠ 0 := ⟨((π/2 : ℝ) : ℂ), by rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; simp⟩
  have h6 := limitAB_easyAxis hΔ hl hT hI (Ω := fun _ => Unit) (fun _ => Measure.dirac ()) e.tendsto_rL (n := fun L _ => n L)
    (fun L _ i => lft (p L i)) (c := fun _ => e.c₀ Complex.sin Complex.cos (Real.arcosh Δ * Complex.I))
    (fun _ l => e.c₀_meas _ Complex.differentiable_sin Complex.differentiable_cos l)
    (fun k => edge_ae e.tendsto_rL (e.c₀_ae Complex.differentiable_sin Complex.differentiable_cos Complex.sin_zero hc0 hs1) k) h5
  have e1 : ∀ L, e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L = fun (l : ℕ) w =>
      e.c₀ Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) l w *
        Complex.sin ((w + 2 * l * Real.arcosh Δ * Complex.I) / 2) ^ (e.r * L) := by
    intro L
    funext l w
    rw [e.h_eq]
    congr 3
    ring
  simp only [e1]
  exact h6

/-- **All hypotheses of `thmA_easyAxis` hold together**, for every b, every 0 < ν ≤ 1/2 and every kind of ends. -/
theorem thmA_easyAxis_inst {Δ : ℝ} (hΔ : 1 < Δ) (b : ℝ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) (e : Ends) :
    ∃ (l T : ℝ → ℝ → ℕ → Circ → ℝ) (z : ℝ) (I : ℕ → Circ → ℝ → ℝ) (n : ℕ → ℕ) (r : ∀ L, Fin (n L) → ℂ ⊕ Bool),
      (∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b)) ∧
      (∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b)) ∧ z ≤ 0 ∧
      HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
        (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z ∧
      (circHeights Δ hΔ).Momentum (holes (l z b) (T z b)) I ∧ (∀ L, (n L : ℝ) ≤ ν * (e.r * L : ℕ)) ∧
      (∀ L, ∃ σ : Equiv.Perm (Fin (n L)), ∀ i, cyl (r L (σ i)) = conjCyl (cyl (r L i))) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun L => (Measure.dirac () : Measure Unit) {_ω | ε ≤ |(n L : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0)) ∧
      LimitAB (Ω := fun _ => Unit) (circHeights Δ hΔ) (fun _ => Measure.dirac ()) I (fun x : ℝ => (x : Circ))
        (volume.restrict (Ioc (0:ℝ) (2*π))) (fun L => ((e.r * L : ℕ) : ℝ)) fun L _ =>
          fused (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L)) (Real.arcosh Δ) := by
  choose l T h using fun z => lemma_4_1_easyAxis hΔ z
  have hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b) := fun z b => by
    obtain ⟨u, v, h2, -⟩ := h z
    exact (h2 b).1
  have hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b) := fun z b => by
    obtain ⟨u, v, -, h2, -⟩ := h z
    exact (h2 b).1
  have F := field_easyAxis hΔ hl hT
  obtain ⟨z, ⟨hz, hd⟩, -⟩ := F.field b ν h0 h1
  have hν : densityTBA volume (holes (l z b) (T z b)) (T z b) = ν := by
    have := (F.deriv_z z hz b).unique hd
    linarith
  have hI := (circHeights Δ hΔ).IM_momentum (holes_data (circleModel Δ hΔ) (hl z b) (hT z b)).1
  obtain ⟨n, r, a1, a2, a3, a4⟩ := roots_exist_easyAxis hΔ (hl z b) (hT z b) hI e
  rw [hν] at a1 a3
  exact ⟨l, T, z, _, n, r, hl, hT, hz, hd, hI, a1, a2, fun ε hε => dirac_tendsto a3 hε, a4⟩

#print axioms exists_points
#print axioms exists_lists
#print axioms roots_exist_isotropic
#print axioms roots_exist_easyAxis
#print axioms thmA_isotropic_inst
#print axioms thmA_easyAxis_inst

end XXZ.AnnalsGibbs.TBA.Lim
