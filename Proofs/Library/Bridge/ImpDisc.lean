import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
Holomorphic functions with bounds on discs, for the continuity of the functions (6.7) in the anisotropy.

`iteratedDeriv_continuousAt`: the derivatives in w at the centre of a disc are continuous in a parameter if the functions are
continuous jointly.  `along`: functions on the real axis that are near every point b restrictions of holomorphic functions on
one disc with one bound converge everywhere, with all derivatives, if all their derivatives at 0 converge.  This is the
analytic continuation in b used in 13c_distinct.tex:64-80 and 124-127.
-/

noncomputable section
open Filter Set Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.ImpZ

theorem iteratedDeriv_analytic {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (k : ℕ) : AnalyticAt ℂ (iteratedDeriv k f) c := by
  rw [iteratedDeriv_eq_iterate]; exact hf.iterated_deriv k

theorem iteratedDeriv_diffOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k f) U := fun z hz =>
  (iteratedDeriv_analytic (hf.analyticOnNhd hU z hz) k).differentiableAt.differentiableWithinAt

/-- Locally uniform convergence of holomorphic functions on an open set gives that of all derivatives. -/
theorem iteratedDeriv_tendsto {ι : Type*} {φ : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : TendstoLocallyUniformlyOn F f φ U) (hF : ∀ᶠ n in φ, DifferentiableOn ℂ (F n) U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (F n)) (iteratedDeriv k f) φ U := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih =>
    have h1 := ih.deriv (hF.mono fun n hn => iteratedDeriv_diffOn hU hn k) hU
    rw [iteratedDeriv_succ]
    refine h1.congr fun n z _ => ?_
    rw [iteratedDeriv_succ]; rfl

/-- If F(x, w) is continuous near {x₀} × {|w - c| ≤ r} and holomorphic in w, then the derivatives ∂_w^k F(x, c) are continuous
in x at x₀. -/
theorem iteratedDeriv_continuousAt {X : Type*} [TopologicalSpace X] {F : X → ℂ → ℂ} {x₀ : X} {c : ℂ} {r : ℝ} (hr : 0 < r)
    {V : Set X} (hV : V ∈ 𝓝 x₀) (hc : ContinuousOn (Function.uncurry F) (V ×ˢ closedBall c r))
    (hd : ∀ x ∈ V, DifferentiableOn ℂ (F x) (ball c r)) (k : ℕ) : ContinuousAt (fun x => iteratedDeriv k (F x) c) x₀ := by
  have h1 : TendstoLocallyUniformlyOn F (F x₀) (𝓝 x₀) (ball c r) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn fun u hu => ?_
    obtain ⟨v, hv, h⟩ := (isCompact_closedBall c r).mem_uniformity_of_prod hc (mem_of_mem_nhds hV) (symm_le_uniformity hu)
    rw [nhdsWithin_eq_nhds.2 hV] at hv
    filter_upwards [hv] with x hx w hw
    exact h x hx w (ball_subset_closedBall hw)
  exact (iteratedDeriv_tendsto isOpen_ball h1 (eventually_of_mem hV hd) k).tendsto_at (mem_ball_self hr)

/-- The derivatives along the real axis are the complex derivatives. -/
theorem restrict_at {f : ℂ → ℂ} {c : ℝ} (hf : AnalyticAt ℂ f c) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => f t) c = iteratedDeriv k f c := by
  suffices iteratedDeriv k (fun t : ℝ => f t) =ᶠ[𝓝 c] fun t : ℝ => iteratedDeriv k f t from this.self_of_nhds
  have h : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 c) (𝓝 (c:ℂ)) := Complex.continuous_ofReal.tendsto c
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    filter_upwards [ih.eventuallyEq_nhds, h.eventually (iteratedDeriv_analytic hf k).eventually_analyticAt] with t ht hu
    rw [ht.deriv_eq]
    exact hu.differentiableAt.hasDerivAt.comp_ofReal.deriv

/-- f is holomorphic on the disc |u - c| < r and bounded there by C. -/
def Hol (f : ℂ → ℂ) (c : ℂ) (r C : ℝ) : Prop := DifferentiableOn ℂ f (ball c r) ∧ ∀ u ∈ ball c r, ‖f u‖ ≤ C

theorem Hol.cauchy {f : ℂ → ℂ} {c : ℂ} {r C R : ℝ} (h : Hol f c r C) (h0 : 0 < R) (hR : R < r) (k : ℕ) :
    ‖iteratedDeriv k f c‖ ≤ k.factorial * C / R^k := by
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k h0 ?_ fun z hz =>
    h.2 z (closedBall_subset_ball hR (sphere_subset_closedBall hz))
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball c h0.ne']
  exact h.1.mono (closedBall_subset_ball hR)

/-- Uniformly bounded holomorphic functions on a disc whose derivatives at the centre converge, converge locally uniformly. -/
theorem disc_tendsto {ι : Type*} {φ : Filter ι} {f : ι → ℂ → ℂ} {g : ℂ → ℂ} {c : ℂ} {r C : ℝ} (hf : ∀ᶠ n in φ, Hol (f n) c r C)
    (hg : Hol g c r C) (h : ∀ k, Tendsto (fun n => iteratedDeriv k (f n) c) φ (𝓝 (iteratedDeriv k g c))) :
    TendstoLocallyUniformlyOn f g φ (ball c r) := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun K hK hc => ?_
  obtain ⟨ρ, hρ, hKρ⟩ := exists_lt_subset_ball hc.isClosed hK
  rcases le_or_gt ρ 0 with h0 | h0
  · rw [ball_eq_empty.2 h0, subset_empty_iff] at hKρ
    rw [hKρ]; exact tendstoUniformlyOn_empty
  obtain ⟨R, h1, h2⟩ := exists_between hρ
  have hR : 0 < R := h0.trans h1
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg.2 c (mem_ball_self (hR.trans h2)))
  set S : ι → ℕ → ℝ := fun n k => ‖iteratedDeriv k (f n) c - iteratedDeriv k g c‖ / k.factorial * ρ^k with hS'
  have hk : ∀ k : ℕ, (0:ℝ) < k.factorial := fun k => by exact_mod_cast k.factorial_pos
  have hb : Summable fun k : ℕ => 2 * C * (ρ/R)^k :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hR).2 h1)).mul_left _
  have hS : ∀ᶠ n in φ, ∀ k, ‖S n k‖ ≤ 2 * C * (ρ/R)^k := by
    filter_upwards [hf] with n hn k
    have e1 : ‖iteratedDeriv k (f n) c - iteratedDeriv k g c‖ ≤ (2 * C / R^k) * k.factorial := by
      refine (norm_sub_le _ _).trans ((add_le_add (hn.cauchy hR h2 k) (hg.cauchy hR h2 k)).trans_eq ?_)
      ring
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (norm_nonneg _) (hk k).le) (pow_nonneg h0.le k)), div_pow]
    calc S n k ≤ (2 * C / R^k) * ρ^k := mul_le_mul_of_nonneg_right ((div_le_iff₀ (hk k)).2 e1) (pow_nonneg h0.le k)
      _ = _ := by ring
  have hT : Tendsto (fun n => ∑' k, S n k) φ (𝓝 0) := by
    have h3 := tendsto_tsum_of_dominated_convergence hb (f := S) (g := fun _ => 0) (fun k => ?_) hS
    · simpa using h3
    · have h4 := (((h k).sub_const (iteratedDeriv k g c)).norm.div_const (k.factorial:ℝ)).mul_const (ρ^k)
      simpa using h4
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [hT.eventually (gt_mem_nhds hε), hS, hf] with n h3 h4 h5 u hu
  have hu' := ball_subset_ball hρ.le (hKρ hu)
  have s1 := (Complex.hasSum_taylorSeries_on_ball h5.1 hu').sub (Complex.hasSum_taylorSeries_on_ball hg.1 hu')
  have hs : Summable (S n) := Summable.of_norm_bounded hb h4
  have hd : ‖u - c‖ ≤ ρ := (mem_ball_iff_norm.1 (hKρ hu)).le
  have ht : ∀ k : ℕ, ‖((k.factorial:ℂ))⁻¹ • (u - c)^k • iteratedDeriv k (f n) c -
      ((k.factorial:ℂ))⁻¹ • (u - c)^k • iteratedDeriv k g c‖ ≤ S n k := fun k => by
    rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, norm_pow, norm_inv, RCLike.norm_natCast]
    calc ((k.factorial:ℝ))⁻¹ * (‖u - c‖^k * ‖iteratedDeriv k (f n) c - iteratedDeriv k g c‖)
        ≤ ((k.factorial:ℝ))⁻¹ * (ρ^k * ‖iteratedDeriv k (f n) c - iteratedDeriv k g c‖) := by gcongr
      _ = _ := by simp only [hS']; ring
  rw [dist_comm, dist_eq_norm, ← s1.tsum_eq]
  exact (tsum_of_norm_bounded hs.hasSum ht).trans_lt h3

/-- The function F on the real axis is on (b - r, b + r) the restriction of a holomorphic function on |u - b| < r that is bounded
by C. -/
def Local (F : ℝ → ℂ) (b r C : ℝ) : Prop := ∃ f : ℂ → ℂ, Hol f b r C ∧ ∀ t : ℝ, |t - b| < r → F t = f t

theorem mem_disc {b r t : ℝ} : (t:ℂ) ∈ ball (b:ℂ) r ↔ |t - b| < r := by
  rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem local_deriv {F : ℝ → ℂ} {f : ℂ → ℂ} {b r C : ℝ} (h : Hol f b r C) (hF : ∀ t : ℝ, |t - b| < r → F t = f t)
    {t : ℝ} (ht : |t - b| < r) (k : ℕ) : iteratedDeriv k F t = iteratedDeriv k f t := by
  have h1 : F =ᶠ[𝓝 t] fun t : ℝ => f t := by
    have h2 : Continuous fun s : ℝ => |s - b| := by fun_prop
    filter_upwards [h2.continuousAt.eventually (gt_mem_nhds ht)] with s hs using hF s hs
  rw [h1.iteratedDeriv_eq k, restrict_at (h.1.analyticAt (isOpen_ball.mem_nhds (mem_disc.2 ht))) k]

/-- **Convergence along a chain of discs.**  Functions on the real axis that are, near every b, restrictions of holomorphic
functions on one disc with one bound, converge at every b if all their derivatives at 0 converge. -/
theorem along {ι : Type*} {φ : Filter ι} [φ.NeBot] {F : ι → ℝ → ℂ} {G : ℝ → ℂ}
    (hF : ∀ b : ℝ, ∃ r C, 0 < r ∧ Local G b r C ∧ ∀ᶠ n in φ, Local (F n) b r C)
    (h : ∀ k, Tendsto (fun n => iteratedDeriv k (F n) 0) φ (𝓝 (iteratedDeriv k G 0))) (b : ℝ) (k : ℕ) :
    Tendsto (fun n => iteratedDeriv k (F n) b) φ (𝓝 (iteratedDeriv k G b)) := by
  let S : Set ℝ := {b | ∀ k, Tendsto (fun n => iteratedDeriv k (F n) b) φ (𝓝 (iteratedDeriv k G b))}
  -- from one point of a disc to the points nearby
  have step : ∀ {b c r C : ℝ}, Local G b r C → (∀ᶠ n in φ, Local (F n) b r C) → |c - b| < r/2 → c ∈ S →
      ∀ t : ℝ, |t - c| < r/2 → t ∈ S := fun {b c r C} hG hn hc hS t ht k => by
    obtain ⟨g, hg, hg'⟩ := hG
    obtain ⟨f, hf⟩ := hn.choice
    have hr : 0 < r := by linarith [abs_nonneg (c - b)]
    have hsub : ball (c:ℂ) (r/2) ⊆ ball (b:ℂ) r := ball_subset_ball' (by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith)
    have hol : ∀ {f : ℂ → ℂ}, Hol f b r C → Hol f c (r/2) C := fun h => ⟨h.1.mono hsub, fun u hu => h.2 u (hsub hu)⟩
    have hc' : |c - b| < r := by linarith
    have h1 := disc_tendsto (hf.mono fun n hn => hol hn.1) (hol hg) fun k =>
      ((hS k).congr' (hf.mono fun n hn => local_deriv hn.1 hn.2 hc' k)).trans_eq (by rw [local_deriv hg hg' hc' k])
    have ht' : |t - b| < r := mem_disc.1 (hsub (mem_disc.2 ht))
    have h2 := (iteratedDeriv_tendsto isOpen_ball h1 (hf.mono fun n hn => (hol hn.1).1) k).tendsto_at (mem_disc.2 ht)
    rw [local_deriv hg hg' ht' k]
    exact h2.congr' (hf.mono fun n hn => (local_deriv hn.1 hn.2 ht' k).symm)
  have hS : IsClopen S := by
    refine ⟨isClosed_of_closure_subset fun b hb => ?_, isOpen_iff.2 fun b hb => ?_⟩
    · obtain ⟨r, C, hr, hG, hn⟩ := hF b
      obtain ⟨c, hc, hd⟩ := Metric.mem_closure_iff.1 hb (r/2) (half_pos hr)
      rw [Real.dist_eq] at hd
      exact step hG hn (by rwa [abs_sub_comm]) hc b hd
    · obtain ⟨r, C, hr, hG, hn⟩ := hF b
      refine ⟨r/2, half_pos hr, fun t ht => step hG hn (by simpa using half_pos hr) hb t ?_⟩
      rwa [mem_ball, Real.dist_eq] at ht
  have : S = univ := hS.eq_univ ⟨0, h⟩
  exact (this ▸ mem_univ b : b ∈ S) k

#print axioms iteratedDeriv_continuousAt
#print axioms along
end XXZ.AnnalsGibbs.TBA.Bridge.ImpZ
end
