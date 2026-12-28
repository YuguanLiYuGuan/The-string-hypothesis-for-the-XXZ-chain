import Bridge.Uncond
import StringsIX.MuIXSum
import StringsIX.CoreIXActualAnalytic
import StringsIX.FlipIXReturn

/-!
Analyticity of the means of local observables for the chains, for all real b, z and Δ.

* `mean_holomorphic`, `mean_analytic`: ω(A) extends holomorphically to a complex neighbourhood of every real b, with the bound
  C^d ‖A‖ for every operator A on d sites that conserves the number of down spins; the neighbourhood and C do not depend on A
  and d (03_gibbs.tex:138-145).
* `returns_sum`, `returns_holomorphic`, `returns_analytic`, `returns_reverse`: the statements of 11_resonance.tex:111-118 on the
  functions μ_a(w;b,z) = Σ_{l≥1} ω(O_{a,l}) of (5.17), a = 0 (`false`) and a = s (`true`): the series converges exponentially,
  μ_a is holomorphic in w for Re w ≠ 0, |Im w - π| < π/s, real analytic in b, and μ_s(w;b,z) = μ_0(w;b,-z).

ω is the bulk limit of the free-end Gibbs states (`bulkMean` of `freeExponent b z Δ`).  There is no premise on the chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Set Filter Metric
open scoped Topology Matrix.Norms.L2Operator Matrix Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open XXZ.AnnalsGibbs.Product Gibbs Gibbs.Bond Gibbs.Bond.Energy Gibbs.Centered Gibbs.Centered.Cluster
open Step61.Site.Fusion.Spin.Pass
open XXZ.StringsIX (TraceLimit.links TraceLimit.spend TraceLimit.overhead TraceLimit.middle TraceLimit.middle_tendsto
  TraceLimit.analytic_mu)
open XXZ.StringsIX.Resonance (Model.uniform_returns Model.localSeries Model.norm_gibbs)

private theorem cast_smul {a n : ℕ} (e : a = n) (c : ℂ) (A : Physical a) :
    (e ▸ (c • A) : Physical n) = c • (e ▸ A : Physical n) := by
  subst e; rfl

private theorem insertAt_smul {d : ℕ} (r : Bool) (l t : ℕ) (c : ℂ) (A : Physical d) :
    insertAt r l t (c • A) = c • insertAt r l t A := by
  unfold insertAt
  ext x y
  simp only [Product.join, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem middle_smul (c : ℕ → ℂ) (X : (j : ℕ) → Physical (j+1)) (k n : ℕ) :
    TraceLimit.middle (fun j => c j • X j) k n = c k • TraceLimit.middle X k n := by
  unfold TraceLimit.middle
  split_ifs
  · simp only [translates, insertAt_smul, cast_smul]
  · rw [smul_zero]

/-- **The mean of a local observable is holomorphic in b with a uniform bound** (03_gibbs.tex:138-145), for all real b, z and Δ.
There are ρ > 0 and M ≥ 1 such that for every operator X k on k+1 consecutive sites that conserves the number of down spins the
mean ω(X k) in the bulk state, which is `bulkMean H (translates false X) k`, has a holomorphic extension to the disc of radius ρ
around b, bounded by M^{k+1} ‖X k‖. -/
theorem mean_holomorphic (b z Δ : ℝ) : ∃ ρ M : ℝ, 0 < ρ ∧ 1 ≤ M ∧
    ∀ X : (k : ℕ) → Physical (k+1), (∀ k, Preserves (X k)) → ∀ k, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball (b:ℂ) ρ) ∧
      (∀ u ∈ ball (b:ℂ) ρ, ‖f u‖ ≤ M^(k+1) * ‖X k‖) ∧
      ∀ t : ℝ, |t - b| < ρ → f t = bulkMean (freeExponent t z Δ) (translates false X) k := by
  obtain ⟨ε₀, d₀, C, h₀⟩ := TraceLimit.links (temperatures z Δ b)
  obtain ⟨ε, d, h, hs⟩ := h₀.shrink one_pos
  obtain ⟨r, hr, hr', hl⟩ := h.lower
  set D := (1 + cutConstant (16*Bond.size b z Δ)) * 1 with hD
  have hD0 : 0 < D := by have := cutConstant_pos (16*Bond.size b z Δ); positivity
  set S := TraceLimit.spend D C d * TraceLimit.overhead d with hS
  have hd := h.pos
  refine ⟨ε*r, Real.exp 1 * max 1 |S|, mul_pos h.small hr, ?_, fun X hX k => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (le_max_left _ _)
  set c : ℕ → ℂ := fun j => ((Real.exp (-1*j) * ‖X j‖⁻¹ : ℝ) : ℂ) with hc
  have hU : ∀ j, ‖c j • X j‖ ≤ Real.exp (-1*j) := fun j => by
    rw [norm_smul, hc, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_mul_le_one)
  have hL : LocalReturns (freeExponent b z Δ) (fun j => c j • X j) 1 1 := by
    refine ⟨fun j x y hxy => hX j x y fun h0 => hxy (by simp [h0]), fun j => (hU j).trans ?_, fun j => ?_, fun j => ?_⟩
    · exact Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    · rw [one_mul]; exact (Model.norm_gibbs (free_self b z Δ _) _).trans (hU j)
    · rw [one_mul]; refine (Model.norm_gibbs (free_self b z Δ _) _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose]; exact hU j
  have ha := hL.translates (free_self b z Δ) zero_le_one (cutConstant_pos (16*Bond.size b z Δ)) (xxz_cut le_rfl) false
  obtain ⟨f, df, bf, tf⟩ := h.middle_disk ha hD0 (by linarith) hr' hl k
  refine ⟨fun u => ((Real.exp k * ‖X k‖ : ℝ) : ℂ) * f u, df.const_mul _, fun u hu => ?_, fun t ht => ?_⟩
  · have h1 : ‖f u‖ ≤ max 1 |S| := by
      refine (bf u hu).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_abs_self S) (Real.exp_pos _).le).trans ?_
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2
        (by have := Nat.cast_nonneg (α := ℝ) k; nlinarith))).trans (le_max_right _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, ← Real.exp_nat_mul]
    have h2 : (1:ℝ) ≤ max 1 |S| := le_max_left _ _
    have h3 : max 1 |S| ≤ max 1 |S| ^ (k+1) := le_self_pow₀ h2 (by omega)
    have h4 : Real.exp k ≤ Real.exp (((k+1 : ℕ) : ℝ) * 1) := Real.exp_le_exp.2 (by push_cast; linarith)
    calc Real.exp k * ‖X k‖ * ‖f u‖ = Real.exp k * ‖f u‖ * ‖X k‖ := by ring
      _ ≤ Real.exp (((k+1 : ℕ) : ℝ) * 1) * max 1 |S| ^ (k+1) * ‖X k‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul h4 (h1.trans h3) (norm_nonneg _) (Real.exp_pos _).le
  · have h1 : (t:ℂ) ∈ ball (b:ℂ) (ε*r) := by
      rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ε * r ≤ ε := mul_le_of_le_one_right h.small.le (by linarith)
    have h3 := abs_lt.1 (ht.trans_le h2)
    have hb := h.bulk t ⟨by linarith, by linarith⟩
    have hC := h.coeff
    have g1 := TraceLimit.middle_tendsto (U := X) hb (by linarith) (by positivity) k
    have g2 := tf t h1
    have g3 : f t = c k * bulkMean (freeExponent t z Δ) (translates false X) k := by
      refine tendsto_nhds_unique g2 ((g1.const_mul (c k)).congr fun n => ?_)
      show _ = mean (freeExponent t z Δ n) (TraceLimit.middle (fun j => c j • X j) k n)
      rw [middle_smul]; simp [mean, Matrix.trace_smul]
    show ((Real.exp k * ‖X k‖ : ℝ) : ℂ) * f t = _
    rw [g3, ← mul_assoc]
    by_cases h0 : ‖X k‖ = 0
    · have g4 : ∀ n, TraceLimit.middle X k n = 0 := fun n => by
        have e : TraceLimit.middle X k n = TraceLimit.middle (fun j => (if j = k then (0:ℂ) else 1) • X j) k n := by
          unfold TraceLimit.middle translates; simp [norm_eq_zero.1 h0]
        rw [e, middle_smul]; simp
      have g5 : bulkMean (freeExponent t z Δ) (translates false X) k = 0 :=
        tendsto_nhds_unique g1 (tendsto_const_nhds.congr fun n => by rw [g4]; simp [mean])
      rw [g5, mul_zero]
    · have : ((Real.exp k * ‖X k‖ : ℝ) : ℂ) * c k = 1 := by
        rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_one]
        congr 1
        have e : Real.exp k * Real.exp (-1*k) = 1 := by rw [← Real.exp_add]; simp
        calc Real.exp k * ‖X k‖ * (Real.exp (-1*k) * ‖X k‖⁻¹)
            = (Real.exp k * Real.exp (-1*k)) * (‖X k‖ * ‖X k‖⁻¹) := by ring
          _ = 1 := by rw [e, mul_inv_cancel₀ h0, one_mul]
      rw [this, one_mul]

/-- **The mean of a local observable in the bulk state is real analytic in b** (03_gibbs.tex:143-145), for all real b, z and Δ. -/
theorem mean_analytic (z Δ : ℝ) {X : (k : ℕ) → Physical (k+1)} (hX : ∀ k, Preserves (X k)) (k : ℕ) :
    AnalyticOnNhd ℝ (fun b => bulkMean (freeExponent b z Δ) (translates false X) k) univ := by
  intro b _
  obtain ⟨ρ, M, hρ, _, h⟩ := mean_holomorphic b z Δ
  obtain ⟨f, df, _, hf⟩ := h X hX k
  have h1 := df.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  refine (h1.restrictScalars.comp (Complex.ofRealCLM.analyticAt b)).congr ?_
  filter_upwards [Metric.ball_mem_nhds b hρ] with t ht
  exact hf t (by rwa [mem_ball, Real.dist_eq] at ht)

variable {c : XXZ.StringsIX.Resonance.Model}

/-- **The series (5.17) converges exponentially** (11_resonance.tex:113-115). -/
theorem returns_sum (hs : c.strip) (a : Bool) (b z Δ : ℝ) : ∃ B γ : ℝ, 0 < γ ∧
    (∀ k : ℕ, ‖c.localSeries a b z Δ k‖ ≤ B * Real.exp (-γ * k)) ∧ HasSum (c.localSeries a b z Δ) (c.mu a b z Δ) := by
  obtain ⟨T, γ, hT, hγ, ha⟩ := Model.uniform_returns hs false a b z Δ
  obtain ⟨C, δ, hC, hδ, hc⟩ := clusters b z Δ
  have h1 := ha.self_of_nhds.translates (free_self b z Δ) hT.le (cutConstant_pos (16*Bond.size b z Δ)) (xxz_cut le_rfl) false
  have h2 := hc.self_of_nhds.1 (c.localOps false a) (c.local_charge false a)
  have e : c.localSeries a b z Δ = bulkMean (freeExponent b z Δ) (translates false (c.localOps false a)) := by
    unfold Model.localSeries; rw [c.translated_array]
  have h3 : Summable (c.localSeries a b z Δ) := by
    rw [e]; exact h1.summable (free_self b z Δ) hγ (by linarith) hδ h2
  refine ⟨(1 + cutConstant (16*Bond.size b z Δ)) * T, γ, hγ, fun k => ?_, h3.hasSum⟩
  rw [e]; exact h1.bulk (free_self b z Δ) (by linarith) hδ h2 k

/-- **μ_0 and μ_s are holomorphic in w** for Re w ≠ 0, |Im w - π| < π/s (11_resonance.tex:115). -/
theorem returns_holomorphic (hc : c.p.Coprime c.s) (a : Bool) (b z Δ : ℝ) :
    AnalyticOnNhd ℂ (fun w => (c.returnModel w).mu a b z Δ) {w | w.re ≠ 0 ∧ |w.im - π| < π / (c.s:ℝ)} :=
  c.mu_holomorphic hc (clusters b z Δ) a

/-- **μ_0 and μ_s are real analytic in b** (11_resonance.tex:115-116). -/
theorem returns_analytic (hs : c.strip) (a : Bool) (z Δ : ℝ) : AnalyticOnNhd ℝ (fun b => c.mu a b z Δ) univ :=
  fun b _ => TraceLimit.analytic_mu hs a (temperatures z Δ b)

/-- **μ_s(w;b,z) = μ_0(w;b,-z)** by spin reversal (11_resonance.tex:117-118). -/
theorem returns_reverse (b z Δ : ℝ) : c.mu true b z Δ = c.mu false b (-z) Δ := c.mu_s_eq_mu_zero b z Δ

#print axioms mean_holomorphic
#print axioms mean_analytic
#print axioms returns_sum
#print axioms returns_holomorphic
#print axioms returns_analytic
#print axioms returns_reverse
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
