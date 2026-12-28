import Bridge.Uncond
import StringsIX.TrIXResult
import StringsIX.BandIXResult

/-!
The expectations at the two ends of a long free chain, with constants that are uniform near a given anisotropy.

For Lemma 6.3 the function b ↦ Z_d(y, b) is extended to a complex disc about each real b (13c_distinct.tex:56-69).  The radius
and the bound come from the constants of the clustering estimates, which depend only on a bound for the norms of the links.  So
one disc and one bound serve for all anisotropies near a given one (`ends_near`).  The paper uses this local uniformity for the
passage from rational to irrational angles (13c_distinct.tex:124-125).
-/

noncomputable section
open Filter Set Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.ImpZ
open StringsIX.Resonance.Model Step61.Site.Fusion.Spin.Pass Gibbs Gibbs.Bond
open Product Centered Centered.Cluster
open StringsIX.TraceLimit
open Distinct.ColumnTrace.Charge.Grid.Impurity.SeriesEnd (Ends)
open scoped Matrix.Norms.L2Operator

variable {b z Δ ε d C : ℝ}

theorem pairBound_le {Δ Δ₀ : ℝ} (h : |Δ - Δ₀| ≤ 1) : pairBound 1 Δ ≤ pairBound 1 (|Δ₀| + 1) := by
  have h1 : |2*Δ| ≤ |2*(|Δ₀| + 1)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |Δ₀| + 1)]
    have := abs_sub_abs_le_abs_sub Δ Δ₀
    gcongr
    linarith
  unfold pairBound
  gcongr

/-- `Interval` with the same constants near a given anisotropy. -/
theorem links_near (b z Δ₀ : ℝ) :
    ∃ ε d C, 0 < d ∧ 2 ≤ C ∧ 0 < ε ∧ ∀ᶠ Δ in 𝓝 Δ₀, Interval b z Δ ε d C := by
  obtain ⟨C, γ, κ, μ, τ, hC, hg, hk, hu, ht, -, hloc⟩ := temperatures z Δ₀ b
  let δ := min (μ * Real.log 2) (γ * τ)
  let D := max 2 (κ * (1+C))
  have hd : 0 < δ := lt_min (mul_pos hu (Real.log_pos (by norm_num))) (mul_pos hg ht)
  have hD : 2 ≤ D := le_max_left ..
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, Δ₀), |p.1| * pairBound 1 p.2 < δ / 128 := by
    have h : Continuous (fun p : ℝ × ℝ => |p.1| * pairBound 1 p.2) := by unfold pairBound; fun_prop
    exact h.continuousAt.eventually (gt_mem_nhds (by simpa using (show 0 < δ/128 by positivity)))
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, Δ₀), pairBound (b+p.1) p.2 + 2*|z| < linkTemperature b z Δ₀ := by
    have h : Continuous (fun p : ℝ × ℝ => pairBound (b+p.1) p.2 + 2*|z|) := by unfold pairBound; fun_prop
    refine h.continuousAt.eventually (gt_mem_nhds ?_)
    change pairBound (b+0) Δ₀ + 2*|z| < linkTemperature b z Δ₀
    unfold linkTemperature
    rw [add_zero]
    linarith
  obtain ⟨η, hη, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h1.and h2)
  have he : 0 < min 1 η := lt_min zero_lt_one hη
  refine ⟨min 1 η, δ/128, D, by positivity, hD, he, ?_⟩
  filter_upwards [closedBall_mem_nhds Δ₀ hη] with Δ hΔ
  have hmem : ∀ v : ℝ, |v| ≤ η → (v, Δ) ∈ closedBall ((0:ℝ), Δ₀) η := fun v hv => by
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le (by rwa [Real.dist_eq, sub_zero]) hΔ
  refine ⟨by positivity, hD, he, min_le_left .., (h (hmem _ ?_)).1.le, fun u hu' => ?_⟩
  · rw [abs_of_pos he]; exact min_le_right ..
  have hu' : |u - b| ≤ η := by
    have : min 1 η ≤ η := min_le_right ..
    rw [abs_le]
    constructor <;> linarith [hu'.1, hu'.2]
  have h0 := (h (hmem _ hu')).2
  change pairBound (b+(u-b)) Δ + 2*|z| < linkTemperature b z Δ₀ at h0
  rw [show b+(u-b) = u by ring] at h0
  rw [show 128*(δ/128) = δ by ring]
  exact prefix_deletion (hloc _ (free_links (linkTemperature_pos b z Δ₀) h0.le)) hD (marginal_decay hC hg hk hu ht)

/-- `TraceLimit.zero_free` along a filter for a family of sequences. -/
theorem zero_free_along {X : Type*} {F : Filter X} {Z : X → ℕ → ℂ → ℂ} {t : X → ℂ} {p q x : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q < 1) (hx : 0 ≤ x) (hzero : ∀ a, Z a 0 (t a) = 1) (hz : ∀ n, Tendsto (fun a => Z a n (t a)) F (𝓝 1))
    (he : ∀ᶠ a in F, ∀ n : ℕ, ‖delta (Z a) (nextZ (Z a)) n (t a)‖ ≤ x*(q*p^2)^n) :
    ∀ᶠ a in F, ∀ n, p^n ≤ ‖Z a n (t a)‖ := by
  have ha : 0 ≤ (x/p)/(1-q) := div_nonneg (div_nonneg hx hp.le) (sub_nonneg.mpr hq'.le)
  obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul ((x/p)/(1-q))).eventually
    (gt_mem_nhds (show (x/p)/(1-q)*0 < 1-p by rw [mul_zero]; linarith))).exists
  have hfin : ∀ᶠ a in F, ∀ n ∈ Finset.range (m+1), p^n ≤ ‖Z a n (t a)‖ := by
    refine (eventually_all_finset (Finset.range (m+1))).mpr fun n _ => ?_
    by_cases hn : n = 0
    · subst hn
      exact Eventually.of_forall fun a => by rw [hzero, norm_one, pow_zero]
    have h1 := (hz n).norm
    rw [norm_one] at h1
    exact (h1.eventually (lt_mem_nhds (pow_lt_one₀ hp.le hp' hn))).mono fun _ h => le_of_lt h
  have hr : Tendsto (fun a => ‖ratios (Z a) (nextZ (Z a)) m (t a) - 1‖) F (𝓝 0) := by
    have h1 := (((hz (m+1)).div (hz m) one_ne_zero).sub_const 1).norm
    rw [div_one, sub_self, norm_zero] at h1
    exact h1
  filter_upwards [he, hfin, hr.eventually (gt_mem_nhds (sub_pos.mpr hm))] with a ht hf h₀ n
  by_cases hl : n ≤ m
  · exact hf n (Finset.mem_range.mpr (by omega))
  suffices ∀ n, m ≤ n → p^n ≤ ‖Z a n (t a)‖ ∧ ‖ratios (Z a) (nextZ (Z a)) n (t a) - 1‖ ≤ 1-p-(x/p)/(1-q)*q^n from
    (this n (by omega)).1
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact ⟨hf _ (Finset.mem_range.mpr (by omega)), h₀.le⟩
  | succ j _ ih =>
    have hn := next_lower hp ih.1 (ih.2.trans (sub_le_self _ (by positivity)))
    refine ⟨hn, ?_⟩
    have hqj := StringsIX.TraceLimit.ratio_bound hp ih.1 hn (ht j)
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hqj ih.2).trans ?_)
    have haux : (x/p)/(1-q)*(1-q) = x/p := div_mul_cancel₀ _ (sub_pos.mpr hq').ne'
    rw [pow_succ]
    linarith [congrArg (fun w => w*q^j) haux]

/-- The finite partition functions relative to the centre of the disc tend to 1 there, also when the anisotropy varies. -/
theorem part_tendsto (b z ε Δ₀ : ℝ) (n : ℕ) :
    Tendsto (fun p : ℝ × ℂ => part b z p.1 ε n p.2) (𝓝 (Δ₀, 0)) (𝓝 1) := by
  let _ : NormedAlgebra ℚ (Physical n) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hK : Tendsto (fun p : ℝ × ℂ => ((ε:ℂ)*p.2) • Energy.bonds p.1 n) (𝓝 (Δ₀, 0)) (𝓝 0) := by
    have h1 : Continuous fun p : ℝ × ℂ => |ε| * ‖p.2‖ * (pairBound 1 p.1 * n) := by unfold pairBound; fun_prop
    have h2 := h1.tendsto (Δ₀, 0)
    simp only [norm_zero, mul_zero, zero_mul] at h2
    refine squeeze_zero_norm (fun p => ?_) h2
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (bonds_norm _ _) (by positivity)
  have hE : Tendsto (fun p : ℝ × ℂ => ‖NormedSpace.exp (((ε:ℂ)*p.2) • Energy.bonds p.1 n) - 1‖) (𝓝 (Δ₀, 0)) (𝓝 0) := by
    have h1 := (((NormedSpace.exp_continuous (𝔸 := Physical n)).tendsto 0).comp hK).sub_const 1
    rw [NormedSpace.exp_zero, sub_self] at h1
    simpa using h1.norm
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) hE)
  have h1 : part b z p.1 ε n p.2 - 1 =
      (state (freeExponent b z p.1 n) * (NormedSpace.exp (((ε:ℂ)*p.2) • Energy.bonds p.1 n) - 1)).trace := by
    unfold part numerator mean
    rw [Pi.one_apply, mul_one, mul_sub, Matrix.trace_sub, mul_one, mean_one (free_self ..)]
  rw [h1]
  exact norm_state_trace (free_self ..) _

theorem zCost_le {Δ Δ₀ : ℝ} (hd : 0 < d) (hC : 2 ≤ C) (h : |Δ - Δ₀| ≤ 1) :
    zCost d C Δ ≤ (2 + 2 * C * pairBound 1 (|Δ₀| + 1) * Real.exp (128*d) / d) * Real.exp (2*d) := by
  have h1 : ‖Gibbs.Bond.Energy.localBond Δ 1‖ ≤ pairBound 1 (|Δ₀| + 1) :=
    (pair_norm 1 Δ 0 2 0 1).trans (pairBound_le h)
  unfold zCost StringsIX.TraceLimit.amplitude
  gcongr

theorem spread_le (h : Interval b z Δ ε d C) {x : ℝ} (hx : zCost d C Δ ≤ x) {t : ℂ} (ht : ‖t‖ ≤ 1/16) (n : ℕ) :
    ‖delta (part b z Δ ε) (nextZ (part b z Δ ε)) n t‖ ≤ x * (Real.exp (-4*d) * Real.exp (-d)^2)^n :=
  (h.next_fast.spread h.pos ht n).trans (mul_le_mul_of_nonneg_right hx (by positivity))

theorem part_lower {Δ₀ x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (h : ∀ᶠ Δ in 𝓝 Δ₀, Interval b z Δ ε d C ∧ zCost d C Δ ≤ x) :
    ∀ᶠ p : ℝ × ℂ in 𝓝 (Δ₀, 0), ∀ n, Real.exp (-d)^n ≤ ‖part b z p.1 ε n p.2‖ := by
  have h2 : ∀ᶠ p : ℝ × ℂ in 𝓝 (Δ₀, 0), Interval b z p.1 ε d C ∧ zCost d C p.1 ≤ x :=
    (continuous_fst.tendsto (Δ₀, (0:ℂ))).eventually h
  have h3 : ∀ᶠ p : ℝ × ℂ in 𝓝 (Δ₀, 0), ‖p.2‖ ≤ 1/16 :=
    ((continuous_snd.tendsto (Δ₀, (0:ℂ))).eventually (closedBall_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/16))).mono
      fun p hp => mem_closedBall_zero_iff.1 hp
  have h4 : ∀ᶠ p : ℝ × ℂ in 𝓝 (Δ₀, 0), ∀ n : ℕ, ‖delta (part b z p.1 ε) (nextZ (part b z p.1 ε)) n p.2‖ ≤
      x * (Real.exp (-4*d) * Real.exp (-d)^2)^n := by
    filter_upwards [h2, h3] with p hp hp' n
    exact spread_le hp.1 hp.2 hp' n
  exact zero_free_along (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith)) (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by linarith)) hx (fun p => part_zero b z p.1 ε p.2) (part_tendsto b z ε Δ₀) h4

theorem zCost_near (hd : 0 < d) (hC : 2 ≤ C) (Δ₀ : ℝ) : ∃ x, 0 ≤ x ∧ ∀ᶠ Δ in 𝓝 Δ₀, zCost d C Δ ≤ x := by
  have h0 := pairBound_nonneg 1 (|Δ₀| + 1)
  have hC0 : 0 ≤ C := by linarith
  refine ⟨(2 + 2 * C * pairBound 1 (|Δ₀| + 1) * Real.exp (128*d) / d) * Real.exp (2*d), ?_, ?_⟩
  · exact mul_nonneg (add_nonneg zero_le_two (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC0) h0)
      (Real.exp_pos _).le) hd.le)) (Real.exp_pos _).le
  · filter_upwards [closedBall_mem_nhds Δ₀ one_pos] with Δ h
    exact zCost_le hd hC h

theorem ball_of_prod {Δ₀ : ℝ} {P : ℝ → ℂ → Prop} (h : ∀ᶠ p : ℝ × ℂ in 𝓝 (Δ₀, 0), P p.1 p.2) :
    ∃ r, 0 < r ∧ r ≤ 1/16 ∧ ∀ᶠ Δ in 𝓝 Δ₀, ∀ t ∈ ball (0:ℂ) r, P Δ t := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨min r (1/16), lt_min hr (by norm_num), min_le_right .., ?_⟩
  filter_upwards [hU] with Δ hΔ t ht
  exact hUV (mk_mem_prod hΔ (hr' (ball_subset_ball (min_le_left ..) ht)))

/-- `Interval.lower` with one radius near a given anisotropy. -/
theorem lower_near {Δ₀ : ℝ} (hd : 0 < d) (hC : 2 ≤ C) (h : ∀ᶠ Δ in 𝓝 Δ₀, Interval b z Δ ε d C) :
    ∃ r, 0 < r ∧ r ≤ 1/16 ∧ ∀ᶠ Δ in 𝓝 Δ₀, Lower b z Δ ε d r := by
  obtain ⟨x, hx, h1⟩ := zCost_near hd hC Δ₀
  exact ball_of_prod (P := fun Δ t => ∀ n : ℕ, Real.exp (-d)^n ≤ ‖part b z Δ ε n t‖) (part_lower hd hx (h.and h1))

/-- **The end expectations are analytic in one disc of inverse temperatures for all anisotropies near Δ₀**, with common bounds. -/
theorem ends_near (b z Δ₀ : ℝ) :
    ∃ ρ K, 0 < ρ ∧ 0 ≤ K ∧ ∀ᶠ Δ in 𝓝 Δ₀, Ends b z Δ ρ K := by
  obtain ⟨ε, d, C, hd, hC, hε, he⟩ := links_near b z Δ₀
  obtain ⟨r, hr, hr', hl⟩ := lower_near hd hC he
  refine ⟨ε*r, _, mul_pos hε hr, mul_self_nonneg (StringsIX.TraceLimit.base d (StringsIX.TraceLimit.cost C d)), ?_⟩
  filter_upwards [he, hl] with Δ h1 h2 k P Q hp hq
  exact factor_disk (fun t => temperatures z Δ t) hp.side hq.side (h1.side hr' h2 hp) (h1.side hr' h2 hq)

#print axioms ends_near
end XXZ.AnnalsGibbs.TBA.Bridge.ImpZ
end
