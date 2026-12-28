import AnnalsGibbs.ClaudeTBAMainH

/-!
The passage between the statements of `ClaudeTBAMainH` and those of the library: weak convergence on the sphere and test functions
on ℂ/pℤ, the limit (3.15) for one and for all starting edges, and the choice of strings.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal NNReal

namespace XXZ.AnnalsGibbs.TBA.Main
namespace Regime
variable {R : Regime}

/-! ### Test functions on ℂ/pℤ -/

/-- ∫F dμ_L = (rL)⁻¹ Σ_i F(w_i), the sum over the finite roots. -/
theorem integral_rootMeasure (N : ℕ) {m : ℕ} (r : Fin m → ℂ ⊕ R.E) (F : ℂ → ℝ) :
    ∫ x, F x ∂(R.rootMeasure N r) = (N : ℝ)⁻¹ * ∑ i, Sum.elim F (fun _ => 0) (r i) := by
  unfold rootMeasure
  rw [integral_smul_nnreal_measure, integral_finsetSum_measure fun i _ => ?_]
  · rw [NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_natCast]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases r i with x | a
    · exact integral_dirac F x
    · exact integral_zero_measure F
  · rcases r i with x | a
    · exact integrable_dirac (by simp)
    · exact integrable_zero_measure

theorem periodic_mul {F : ℂ → ℝ} (hF : ∀ x, F (x + R.p) = F x) (k : ℤ) (x : ℂ) : F (x + k * R.p) = F x :=
  Function.Periodic.int_mul (f := F) (c := R.p) hF k x

section Weak
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
  {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]

/-- Weak convergence in probability on a compact space S that contains ℂ/pℤ as an open set, to a measure on ℂ/pℤ, gives (1.6) for
all bounded continuous functions on ℂ/pℤ, and the fraction of the roots outside ℂ/pℤ tends to zero. -/
theorem rootsConverge_of {ψ : ℂ → S} (hc : Continuous ψ) (ho : IsOpenMap ψ) (hf : ∀ x y, ψ x = ψ y → ∃ k : ℤ, y = x + k * R.p)
    {ξ : ℂ ⊕ R.E → S} (h1 : ∀ x, ξ (.inl x) = ψ x) (h2 : ∀ a x, ξ (.inr a) ≠ ψ x) {μ : Measure ℂ} [IsFiniteMeasure μ]
    (h : ∀ (f : C(S, ℝ)) (ε : ℝ), 0 < ε → Tendsto (fun n => P n {ω | ε ≤
      |((e.r * (n+2) : ℕ) : ℝ)⁻¹ * ∑ i, f (ξ (w n ω i)) - ∫ x, f (ψ x) ∂μ|}) atTop (𝓝 0)) : R.RootsConverge P e w μ := by
  classical
  have hm : ∀ g : C(S, ℝ), AEStronglyMeasurable (fun x => 1 - g (ψ x)) μ := fun g =>
    (continuous_const.sub (g.continuous.comp hc)).aestronglyMeasurable
  -- a cutoff function
  have cut : ∀ δ : ℝ, 0 < δ → ∃ g : C(S, ℝ), tsupport g ⊆ range ψ ∧ (∀ s, 0 ≤ g s ∧ g s ≤ 1) ∧ ∫ x, (1 - g (ψ x)) ∂μ ≤ δ := by
    intro δ hδ
    obtain ⟨K, -, hK, h3⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt (μ := μ) (measure_ne_top _ _)
      (ε := ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ).ne'
    obtain ⟨g, g1, -, g2, g3⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen (hK.image hc) ho.isOpen_range
      (image_subset_range ψ K)
    refine ⟨g, g2, fun s => ⟨(g3 s).1, (g3 s).2⟩, ?_⟩
    have h4 : ∫ x, (1 - g (ψ x)) ∂μ ≤ ∫ x, (univ \ K).indicator (fun _ => (1:ℝ)) x ∂μ := by
      refine integral_mono (Integrable.of_bound (hm g) 1 (ae_of_all _ fun x => ?_))
        ((integrable_const (1:ℝ)).indicator (MeasurableSet.univ.diff hK.measurableSet)) fun x => ?_
      · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(g3 (ψ x)).1, (g3 (ψ x)).2]
      · by_cases hx : x ∈ K
        · rw [indicator_of_notMem (by simp [hx]), g1 (mem_image_of_mem ψ hx)]; simp
        · rw [indicator_of_mem (by simp [hx])]; linarith [(g3 (ψ x)).1]
    refine h4.trans ?_
    refine (integral_indicator_one (MeasurableSet.univ.diff hK.measurableSet)).le.trans ?_
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h3.le).trans (ENNReal.toReal_ofReal hδ.le).le
  have hN : ∀ n : ℕ, (0:ℝ) ≤ ((e.r * (n+2) : ℕ) : ℝ)⁻¹ := fun n => by positivity
  -- the average of 1 - g
  have small : ∀ δ : ℝ, 0 < δ → ∀ g : C(S, ℝ), ∫ x, (1 - g (ψ x)) ∂μ ≤ δ →
      Tendsto (fun n => P n {ω | 2 * δ ≤ ((e.r * (n+2) : ℕ) : ℝ)⁻¹ * ∑ i, (1 - g (ξ (w n ω i)))}) atTop (𝓝 0) := by
    intro δ hδ g hg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (1 - g) δ hδ) (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    rw [mem_ofPred_eq] at hω ⊢
    refine le_trans ?_ (le_abs_self _)
    change δ ≤ _ * ∑ i, (1 - g (ξ (w n ω i))) - ∫ x, (1 - g (ψ x)) ∂μ
    linarith
  constructor
  · intro F hF ⟨C, hC⟩ hp ε hε
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    set δ : ℝ := ε / (6 * (C + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδC : C * (3 * δ) ≤ ε / 2 := by
      have h5 : (C + 1) * (3 * δ) = ε / 2 := by rw [hδ]; field_simp; ring
      nlinarith
    obtain ⟨g, g1, g2, g3⟩ := cut δ hδ0
    -- the function on S
    let G : S → ℝ := fun s => if h : ∃ x, ψ x = s then F h.choose else 0
    have hG : ∀ x, G (ψ x) = F x := fun x => by
      have h5 : ∃ y, ψ y = ψ x := ⟨x, rfl⟩
      change (if h : ∃ y, ψ y = ψ x then F h.choose else 0) = _
      rw [dite_eq_left h5]
      obtain ⟨k, hk⟩ := hf _ _ h5.choose_spec
      conv_rhs => rw [hk]
      exact (periodic_mul hp k _).symm
    have hG0 : ∀ a, G (ξ (.inr a)) = 0 := fun a => dite_eq_right fun ⟨x, hx⟩ => h2 a x hx.symm
    have hGC : ∀ s, |G s| ≤ C := fun s => by
      by_cases h5 : ∃ x, ψ x = s
      · obtain ⟨x, rfl⟩ := h5; rw [hG]; exact hC x
      · rw [show G s = 0 from dite_eq_right h5, abs_zero]; exact hC0
    have hcont : Continuous fun s => G s * g s := by
      rw [continuous_iff_continuousAt]
      intro s
      by_cases h5 : s ∈ range ψ
      · obtain ⟨x, rfl⟩ := h5
        refine ContinuousAt.mul ?_ g.continuous.continuousAt
        change Tendsto G (𝓝 (ψ x)) (𝓝 (G (ψ x)))
        refine Tendsto.mono_left ?_ (ho.nhds_le x)
        rw [tendsto_map'_iff, hG]
        exact (hF.tendsto x).congr fun y => (hG y).symm
      · have h6 : (fun s => G s * g s) =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds fun h7 => h5 (g1 h7)] with s' hs'
          rw [image_eq_zero_of_notMem_tsupport hs', mul_zero]
        exact continuousAt_const.congr h6.symm
    let f : C(S, ℝ) := ⟨fun s => G s * g s, hcont⟩
    have lim := (h f (ε/2) (by positivity)).add (small δ hδ0 g g3)
    rw [add_zero] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) fun n =>
      (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra h5
    rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_le, not_le] at h5
    obtain ⟨h5, h6⟩ := h5
    rw [mem_ofPred_eq, integral_rootMeasure] at hω
    have e1 : ∀ i, Sum.elim F (fun _ => 0) (w n ω i) = G (ξ (w n ω i)) := fun i => by
      rcases w n ω i with x | a
      · rw [h1, hG]; rfl
      · rw [hG0]; rfl
    simp only [e1] at hω
    have b1 : |((e.r * (n+2) : ℕ) : ℝ)⁻¹ * ∑ i, G (ξ (w n ω i)) - ((e.r * (n+2) : ℕ) : ℝ)⁻¹ * ∑ i, f (ξ (w n ω i))| ≤
        C * (((e.r * (n+2) : ℕ) : ℝ)⁻¹ * ∑ i, (1 - g (ξ (w n ω i)))) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (hN n), mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hN n)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      change |G _ - G _ * g _| ≤ _
      rw [show ∀ a b : ℝ, a - a * b = a * (1 - b) from fun a b => by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.2 (g2 _).2)]
      exact mul_le_mul_of_nonneg_right (hGC _) (sub_nonneg.2 (g2 _).2)
    have hgi : Integrable (fun x => 1 - g (ψ x)) μ := Integrable.of_bound (hm g) 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(g2 (ψ x)).1, (g2 (ψ x)).2])
    have b2 : |∫ x, f (ψ x) ∂μ - ∫ x, F x ∂μ| ≤ C * δ := by
      have hfi : Integrable (fun x => f (ψ x)) μ := Integrable.of_bound (f.continuous.comp hc).aestronglyMeasurable C
        (ae_of_all _ fun x => by
          change ‖G _ * g _‖ ≤ C
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (g2 _).1]
          exact (mul_le_mul (hGC _) (g2 _).2 (g2 _).1 hC0).trans (mul_one C).le)
      have hFi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)
      rw [← integral_sub hfi hFi, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hgi.const_mul C) (ae_of_all _ fun x => ?_)).trans ?_
      · change ‖G _ * g _ - F x‖ ≤ _
        rw [hG, show F x * g (ψ x) - F x = -(F x * (1 - g (ψ x))) by ring, norm_neg, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sub_nonneg.2 (g2 _).2)]
        exact mul_le_mul_of_nonneg_right (hC x) (sub_nonneg.2 (g2 _).2)
      · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left g3 hC0
    have b3 : C * (((e.r * (n+2) : ℕ) : ℝ)⁻¹ * ∑ i, (1 - g (ξ (w n ω i)))) ≤ C * (2 * δ) := mul_le_mul_of_nonneg_left h6.le hC0
    rw [abs_le] at b1 b2
    rw [abs_lt] at h5
    rcases le_abs.1 hω with h7 | h7 <;> nlinarith [b1.1, b1.2, b2.1, b2.2, h5.1, h5.2]
  · intro ε hε
    obtain ⟨g, g1, g2, g3⟩ := cut (ε/2) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (small (ε/2) (by positivity) g g3) (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    rw [mem_ofPred_eq] at hω ⊢
    refine le_trans (by linarith) (hω.trans ?_)
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hN n)
    rw [Set.ncard_eq_toFinset_card', ← nsmul_one, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      sub_nonneg.2 (g2 _).2)
    obtain ⟨a, ha⟩ := Set.mem_toFinset.1 hi
    have h8 : g (ξ (.inr a)) = 0 := image_eq_zero_of_notMem_tsupport fun h7 => by
      obtain ⟨x, hx⟩ := g1 h7
      exact h2 a x hx.symm
    rw [ha, h8, sub_zero]

end Weak

/-! ### The limit (3.15) for all starting edges -/

/-- The ends at the length L in the notation of the library. -/
def _root_.XXZ.AnnalsGibbs.TBA.Main.Bdry.toEnds : Bdry → ℕ → Lim.Ends
  | .periodic φ, L => .per (Complex.exp (-(φ L * Complex.I))) (Complex.exp_ne_zero _)
  | .opened gm gp rev, L => .op (turn (rev L) gm) (turn (rev L) gp)

theorem _root_.XXZ.AnnalsGibbs.TBA.Main.Bdry.toEnds_r (e : Bdry) (L : ℕ) : (e.toEnds L).r = e.r := by cases e <;> rfl

theorem _root_.XXZ.AnnalsGibbs.TBA.Main.Bdry.r_pos (e : Bdry) : 0 < e.r := by cases e <;> simp [Bdry.r]

/-- The edge factors (2.7) are those of the library. -/
theorem h_eq (e : Bdry) (L j : ℕ) (w : ℂ) : R.h L j w e = (e.toEnds L).h R.s R.c (R.t * Complex.I) L j w := by cases e <;> rfl

/-- The finite sums (2.8) are those of the library. -/
theorem fused_eq (e : Bdry) (L : ℕ) (Q : ℂ → ℂ) (i j : ℕ) (w : ℂ) :
    Lim.fused ((e.toEnds L).h R.s R.c (R.t * Complex.I) L) Q R.t i j w = R.F e L Q i j w := by
  unfold Lim.fused Seg.Fu Seg.Yr F
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  beta_reduce
  rw [h_eq, show (2 * ((l+1 : ℕ) : ℝ) - 1) = 2 * l + 1 by push_cast; ring]

/-- The factor 𝔱^{-i} or r_i between F_{i,i+D}(w) and F_{0,D}(w + 2iη). -/
def fac (R : Regime) (L i : ℕ) (w : ℂ) : Bdry → ℂ
  | .periodic φ => (Complex.exp (-(φ L * Complex.I)) ^ i)⁻¹
  | .opened gm gp rev => ∏ l ∈ Finset.range i, R.B (turn (rev L) gm) (turn (rev L) gp) (w/2 + l * (R.t * Complex.I)) /
      R.B (turn (rev L) gm) (turn (rev L) gp) (-(w/2 + l * (R.t * Complex.I)))

/-- Boundary terms that do not depend on the length: the twist angle 0, or the fields g_± or -g_±. -/
def _root_.XXZ.AnnalsGibbs.TBA.Main.Bdry.ref (b : Bool) : Bdry → Bdry
  | .periodic _ => .periodic fun _ => 0
  | .opened gm gp _ => .opened gm gp fun _ => b

theorem _root_.XXZ.AnnalsGibbs.TBA.Main.Bdry.ref_r (b : Bool) (e : Bdry) : (e.ref b).r = e.r := by cases e <;> rfl

theorem norm_twist (φ : ℝ) (i : ℕ) : ‖(Complex.exp (-(φ * Complex.I)) ^ i)⁻¹‖ = 1 := by
  rw [norm_inv, norm_pow, Complex.norm_exp]
  simp

theorem fac_ref (e : Bdry) (L : ℕ) : ∃ b, ∀ i w, ‖R.fac L i w e‖ = ‖R.fac 0 i w (e.ref b)‖ := by
  cases e with
  | periodic φ => exact ⟨false, fun i w => (norm_twist _ i).trans (norm_twist _ i).symm⟩
  | opened gm gp rev => exact ⟨rev L, fun i w => rfl⟩

theorem h_shift (e : Bdry) (L i j : ℕ) (w : ℂ) :
    R.h L (i+j) w e = R.fac L i w e * R.h L j (w + 2 * i * (R.t * Complex.I)) e := by
  have e1 : ∀ l : ℕ, w/2 + ((i + l : ℕ) : ℂ) * (R.t * Complex.I) = (w + 2 * i * (R.t * Complex.I))/2 + l * (R.t * Complex.I) :=
    fun l => by push_cast; ring
  cases e with
  | periodic φ => simp only [h, hTwist, fac, e1, pow_add, mul_inv]; ring
  | opened gm gp rev => simp only [h, hField, fac, Finset.prod_range_add, e1]; ring

theorem F_shift (e : Bdry) (L : ℕ) (Q : ℂ → ℂ) (i D : ℕ) (w : ℂ) :
    R.F e L Q i (i+D) w = R.fac L i w e * R.F e L Q 0 D (w + 2 * i * (R.t * Complex.I)) := by
  have e1 : ∀ (l : ℕ) (c : ℝ), w + ((2 * ((i + l : ℕ) : ℝ) + c) * R.t : ℝ) * Complex.I =
      w + 2 * i * (R.t * Complex.I) + ((2 * (l:ℝ) + c) * R.t : ℝ) * Complex.I := fun l c => by push_cast; ring
  have e2 : ∀ l : ℕ, w + ((2 * ((i + l : ℕ) : ℝ) - 1) * R.t : ℝ) * Complex.I =
      w + 2 * i * (R.t * Complex.I) + ((2 * (l:ℝ) - 1) * R.t : ℝ) * Complex.I := fun l => by
    have := e1 l (-1); simpa only [← sub_eq_add_neg] using this
  unfold F
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.sub_zero]
  simp only [h_shift, e1, e2, zero_add]
  have e3 := e2 0
  rw [add_zero] at e3
  rw [e3]
  simp only [mul_div_assoc, ← Finset.mul_sum]
  ring

/-- A factor that does not depend on the length does not change the limits in measure. -/
theorem fac_small {ρ : ℝ × ℝ → ℂ} (hm : Measurable ρ) (h0 : ∀ᵐ q, ρ q ≠ 0) {K : Set (ℝ × ℝ)} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => volume {q ∈ K | ρ q = 0 ∨ ε ≤ |Real.log ‖ρ q‖ / N n|}) atTop (𝓝 0) := by
  have hf : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have h1 : TendstoInMeasure (volume.restrict K) (fun (n : ℕ) q => Real.log ‖ρ q‖ / N n) atTop fun _ => (0:ℝ) :=
    tendstoInMeasure_of_tendsto_ae (fun n => ((Real.measurable_log.comp hm.norm).div_const _).aestronglyMeasurable)
      (ae_of_all _ fun q => tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN))
  have h2 := tendstoInMeasure_iff_norm.1 h1 ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun n => ?_
  have h3 : volume {q | ρ q = 0} = 0 := by simpa [ae_iff] using h0
  refine (measure_mono (t := {q | ρ q = 0} ∪ ({q | ε ≤ ‖Real.log ‖ρ q‖ / N n - 0‖} ∩ K)) ?_).trans
    ((measure_union_le _ _).trans ?_)
  · rintro q ⟨hq, h4 | h4⟩
    · exact .inl h4
    · exact .inr ⟨by rw [mem_ofPred_eq, sub_zero]; exact h4, hq⟩
  · rw [h3, zero_add, Measure.restrict_apply' hK.measurableSet]

section Limit
open Axis Lim
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, DiscreteMeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {e : Bdry} {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E}
  {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [LocallyCompactSpace X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {M : Model X μ} {Γ : Chars X μ}

/-- (3.15) for the sums F_{0D}, D ≥ 1, implies the same limits for all F_{ij}, i < j. -/
theorem limitAB_of (H : Heights M Γ) (ht : H.t = R.t) {pr : ℝ → X}
    (hU : ∀ x u : ℝ, H.U (pr x) u = Real.log ‖R.s ((x + u * Complex.I) / 2)‖) {mX : Measure ℝ}
    (hm : ∀ A : Set (ℝ × ℝ), (mX.prod volume) A ≤ volume A) (hs : Differentiable ℂ R.s) (hc : Differentiable ℂ R.c)
    (hs0 : R.s 0 = 0) (hc0 : R.c 0 ≠ 0) (hs1 : ∃ v, R.s v ≠ 0) {I : ℕ → X → ℝ → ℝ}
    (h : ∀ D, 1 ≤ D → R.Limit315A P e w D 0 R.t fun x y => I D (pr x) y) :
    LimitAB H (fun L => P (L-2)) I pr mX (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused ((e.toEnds L).h R.s R.c (R.t * Complex.I) L) (R.Q (w (L-2) ω)) R.t := by
  intro i j hij K hK hK2 ε hε
  obtain ⟨D, rfl⟩ : ∃ D, j = i + D := ⟨j - i, by omega⟩
  have hD : 1 ≤ D := by omega
  refine (tendsto_add_atTop_iff_nat 2).1 ?_
  rw [ht] at hK2
  -- the factor
  let ρ : ℕ → ℝ × ℝ → ℂ := fun n q => R.fac (n+2) i (wL (q.1, q.2 + -((i + (i + D : ℕ)) * R.t))) e
  let ρ' : Bool → ℝ × ℝ → ℂ := fun b q => R.fac 0 i (wL (q.1, q.2 + -((i + (i + D : ℕ)) * R.t))) (e.ref b)
  have hB : ∀ gm gp, Measurable (R.B gm gp) := fun gm gp => by
    have h1 := hs.continuous.measurable; have h2 := hc.continuous.measurable
    unfold B; fun_prop
  have hρm : ∀ b, Measurable (ρ' b) := fun b => by
    have h1 : Measurable fun w => R.fac 0 i w (e.ref b) := by
      cases e with
      | periodic φ => exact measurable_const
      | opened gm gp rev =>
        refine Finset.measurable_prod _ fun l _ => ((hB _ _).comp (by fun_prop)).div ((hB _ _).comp (by fun_prop))
    exact h1.comp (wL_meas.comp (by fun_prop))
  have hρ0 : ∀ b, ∀ᵐ q : ℝ × ℝ, ρ' b q ≠ 0 := fun b => by
    have h1 : ∀ᵐ q : ℝ × ℝ, R.fac 0 i (wL q) (e.ref b) ≠ 0 := by
      filter_upwards [((e.ref b).toEnds 0).c₀_ae (η := R.t * Complex.I) hs hc hs0 hc0 hs1 i] with q hq
      cases e with
      | periodic φ => exact hq
      | opened gm gp rev =>
        change cOpen R.s R.c (R.t * Complex.I) _ _ i (wL q) ≠ 0 at hq
        unfold cOpen at hq
        rw [div_eq_mul_inv] at hq
        exact left_ne_zero_of_mul (left_ne_zero_of_mul hq)
    exact ae_shift h1 _
  have hN : Tendsto (fun n : ℕ => e.r * (n+2)) atTop atTop :=
    (tendsto_id.const_mul_atTop' e.r_pos).comp (tendsto_add_atTop_nat 2)
  have small := fun b => fac_small (hρm b) (hρ0 b) hK (ε := ε/2) (by positivity) hN
  have lim := (h D hD K hK hK2 (ε/2) (by positivity)).add ((small false).add (small true))
  rw [add_zero, add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) fun n => ?_
  have h2 : ∀ c : ℝ≥0∞, ∫⁻ _, c ∂(P n) = c := fun c => by rw [lintegral_const, measure_univ, mul_one]
  have h3 : volume {q ∈ K | ρ n q = 0 ∨ ε/2 ≤ |Real.log ‖ρ n q‖ / (e.r * (n+2) : ℕ)|} ≤
      volume {q ∈ K | ρ' false q = 0 ∨ ε/2 ≤ |Real.log ‖ρ' false q‖ / (e.r * (n+2) : ℕ)|} +
        volume {q ∈ K | ρ' true q = 0 ∨ ε/2 ≤ |Real.log ‖ρ' true q‖ / (e.r * (n+2) : ℕ)|} := by
    obtain ⟨b, hb⟩ := fac_ref (R := R) e (n+2)
    have h4 : ∀ q, (ρ n q = 0 ↔ ρ' b q = 0) ∧ ‖ρ n q‖ = ‖ρ' b q‖ := fun q =>
      ⟨by rw [← norm_eq_zero, ← norm_eq_zero (a := ρ' b q)]; exact iff_of_eq (congrArg (· = (0:ℝ)) (hb i _)), hb i _⟩
    simp only [(h4 _).1, (h4 _).2]
    cases b
    · exact le_self_add
    · exact le_add_self
  refine le_trans ?_ (add_le_add le_rfl h3)
  rw [← h2 (volume {q ∈ K | ρ n q = 0 ∨ ε/2 ≤ |Real.log ‖ρ n q‖ / (e.r * (n+2) : ℕ)|}),
    ← lintegral_add_left Measurable.of_discrete]
  refine lintegral_mono fun ω => (hm _).trans ((measure_mono fun q hq => ?_).trans (measure_union_le _ _))
  obtain ⟨hqK, hq⟩ := hq
  by_contra h3
  rw [mem_union, not_or] at h3
  obtain ⟨h3, h4⟩ := h3
  simp only [mem_ofPred_eq, not_and, not_or, not_le] at h3 h4
  obtain ⟨h3, h5⟩ := h3 hqK
  obtain ⟨h4, h6⟩ := h4 hqK
  -- the shifted argument
  have e1 : wL (q.1, q.2 - ((i:ℝ) + ((i + D : ℕ) : ℝ)) * H.t) + 2 * i * (R.t * Complex.I) = R.arg D 0 q := by
    rw [ht]; unfold wL arg; push_cast; ring
  have e2 : R.F e (n+2) (R.Q (w n ω)) i (i+D) (wL (q.1, q.2 - ((i:ℝ) + ((i + D : ℕ) : ℝ)) * H.t)) =
      ρ n q * R.F e (n+2) (R.Q (w n ω)) 0 D (R.arg D 0 q) := by
    rw [F_shift, e1]; change R.fac _ i _ e * _ = R.fac _ i _ e * _; rw [ht, sub_eq_add_neg]
  have e3 : H.U (pr q.1) (q.2 + ((i:ℝ) - ((i + D : ℕ) : ℝ)) * H.t) = Real.log ‖R.s (R.arg D 0 q / 2)‖ := by
    rw [hU, ht]; unfold arg; congr 4; push_cast; ring
  refine hq ?_
  change fused ((e.toEnds (n+2)).h R.s R.c (R.t * Complex.I) (n+2)) (R.Q (w n ω)) R.t i (i+D) _ ≠ 0 ∧
    |Real.log ‖fused ((e.toEnds (n+2)).h R.s R.c (R.t * Complex.I) (n+2)) (R.Q (w n ω)) R.t i (i+D) _‖ /
      ((e.r * (n+2) : ℕ) : ℝ) - _| < ε
  rw [fused_eq, e2, e3, Nat.add_sub_cancel_left]
  refine ⟨mul_ne_zero h4 h3, ?_⟩
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 h4) (norm_ne_zero_iff.2 h3), add_div]
  rw [abs_lt] at h5 h6 ⊢
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]

end Limit

#print axioms rootsConverge_of
#print axioms limitAB_of
end Regime
end XXZ.AnnalsGibbs.TBA.Main
end
