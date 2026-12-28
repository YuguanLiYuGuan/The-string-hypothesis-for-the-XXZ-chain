import AnnalsGibbs.ClaudeTBAVar
import AnnalsGibbs.ClaudeTBALemma42

/-!
The two uniform limits behind Proposition 4.3.  On the line the rows decay like 1/n.
On the circle the suprema and the integrals of |h_n - h_n⁰| are bounded convex sequences.
A positive lower bound of s forces their limits to agree, so the rows become constant.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

section Tails
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

theorem HalfKernel.abs_cv_le (S : HalfKernel X μ) {f : X → ℝ} (hf : BM f) {C : ℝ}
    (h : ∀ y, |f y| ≤ C) (x : X) : |S.cv f x| ≤ C / 2 := by
  rw [abs_le]
  have h1 := S.cv_le hf (fun y => (abs_le.1 (h y)).2) x
  have h2 := S.cv_mono (BM.const (-C)) hf (fun y => (abs_le.1 (h y)).1) x
  rw [S.cv_const] at h2
  constructor <;> linarith

theorem tail_of_uniform (S : HalfKernel X μ) {d : ℕ → X → ℝ} {D : ℝ} {ε : ℕ → ℝ}
    (hd : ∀ n, BM (d (n+1))) (h : ∀ n x, |d (n+1) x - D| ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) : Tail S d := by
  refine ⟨D / 2, fun δ hδ => ?_⟩
  filter_upwards [hε.eventually (gt_mem_nhds hδ)] with n hn x
  have h1 := S.abs_cv_le ((hd n).sub (BM.const D)) (h n) x
  rw [S.cv_sub (hd n) (BM.const D), S.cv_const] at h1
  have h2 : 0 ≤ ε n := (abs_nonneg _).trans (h n x)
  linarith

namespace Model
variable (M : Model X μ)

theorem l_zero (z : ℝ) (n : ℕ) (x : X) : M.l z 0 (n+1) x = lref z (n+1) := by
  have h := M.abs_l_sub_le z 0 n x
  simp only [abs_zero, mul_zero, zero_mul] at h
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h (abs_nonneg _)))

theorem l_monotone (z : ℝ) (n : ℕ) (x : X) : Monotone fun b => M.l z b (n+1) x := by
  have hd := fun b => M.hasDerivAt_l z b (n+1) x
  refine monotone_of_deriv_nonneg (fun b => (hd b).differentiableAt) fun b => ?_
  rw [(hd b).deriv]
  have := M.g_pos
  exact mul_nonneg (by positivity) (M.T_pos z b n x).le

/-- The deviation has the sign of b in every row and at every rapidity. -/
theorem dev_sign (z b : ℝ) (n : ℕ) (x : X) :
    M.dev z b (n+1) x = (if 0 ≤ b then 1 else -1) * |M.dev z b (n+1) x| := by
  split_ifs with hb
  · have h : 0 ≤ M.dev z b (n+1) x := by
      refine sub_nonneg.2 (soft_mono.monotone ?_)
      rw [← M.l_zero z n x]
      exact M.l_monotone z n x hb
    rw [abs_of_nonneg h, one_mul]
  · have h : M.dev z b (n+1) x ≤ 0 := by
      refine sub_nonpos.2 (soft_mono.monotone ?_)
      rw [← M.l_zero z n x]
      exact M.l_monotone z n x (not_le.1 hb).le
    rw [abs_of_nonpos h]; ring

theorem abs_dev_le (z b : ℝ) (n : ℕ) (x : X) :
    |M.dev z b (n+1) x| ≤ |M.l z b (n+1) x - lref z (n+1)| := soft_lipschitz _ _

/-- |d_{n}| ≤ s*|d_{n-1}| + s*|d_{n+1}| for n ≥ 2. -/
theorem abs_dev_step (z b : ℝ) (n : ℕ) (x : X) : |M.dev z b (n+2) x| ≤
    M.S.cv (fun y => |M.dev z b (n+1) y|) x + M.S.cv (fun y => |M.dev z b (n+3) y|) x := by
  have ha : ∀ i, |M.S.cv (M.dev z b i) x| ≤ M.S.cv (fun y => |M.dev z b i y|) x := fun i =>
    abs_integral_le_integral_abs
  have e : M.l z b (n+2) x - lref z (n+2) =
      M.S.cv (M.dev z b (n+1)) x + M.S.cv (M.dev z b (n+3)) x := by
    unfold dev
    rw [M.S.cv_sub (M.h_bm z b (n+1)) (BM.const _), M.S.cv_sub (M.h_bm z b (n+3)) (BM.const _),
      M.S.cv_const, M.S.cv_const, M.l_step, lref_succ]
    ring
  refine (M.abs_dev_le z b (n+1) x).trans ?_
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add (ha _) (ha _))

/-- The rows of h - h⁰ become constant when the rapidity space is compact. -/
theorem tail_dev_compact [CompactSpace X] [IsFiniteMeasure μ] (z b : ℝ) :
    Tail M.S (M.dev z b) := by
  obtain ⟨N, hN⟩ := M.a_bdd
  obtain ⟨Λ, hΛ0, hΛ⟩ := M.s_bm.exists_nonneg
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := X)) M.S.cont.continuousOn
  set σ := M.S.s x₀ with hσd
  have hσ : 0 < σ := M.S.pos x₀
  have hs : ∀ x, σ ≤ M.S.s x := fun x => hx₀ (mem_univ x)
  set e : ℕ → X → ℝ := fun n x => |M.dev z b (n+1) x| with he
  have hbm : ∀ n, BM (e n) := fun n => by
    simpa only [he, Real.norm_eq_abs] using (M.dev_bm z b (n+1)).norm
  have hint : ∀ n, Integrable (e n) μ := fun n => (hbm n).integrable μ
  set K := 4 * π * |b| * M.g * N
  have hK : ∀ n x, e n x ≤ K := fun n x =>
    (M.abs_dev_le z b n x).trans ((M.abs_l_sub_le z b n x).trans
      (mul_le_mul_of_nonneg_left (hN n x) (by have := M.g_pos; positivity)))
  have he0 : ∀ n x, 0 ≤ e n x := fun n x => abs_nonneg _
  have hbd : ∀ n, BddAbove (range (e n)) := fun n => ⟨K, by rintro _ ⟨x, rfl⟩; exact hK n x⟩
  set E : ℕ → ℝ := fun n => ⨆ x, e n x with hE
  have hle : ∀ n x, e n x ≤ E n := fun n x => le_ciSup (hbd n) x
  have hEK : ∀ n, E n ≤ K := fun n => ciSup_le (hK n)
  have hE0 : ∀ n, 0 ≤ E n := fun n => (he0 n 0).trans (hle n 0)
  set I : ℕ → ℝ := fun n => ∫ x, e n x ∂μ with hI
  set v := μ.real univ with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  have hdef : ∀ n, ∫ x, (E n - e n x) ∂μ = v * E n - I n := fun n => by
    rw [integral_sub (integrable_const _) (hint n), integral_const, smul_eq_mul]
  have hG0 : ∀ n, 0 ≤ v * E n - I n := fun n => by
    rw [← hdef]; exact integral_nonneg fun x => sub_nonneg.2 (hle n x)
  -- s * (E_n - e_n) lies between multiples of its integral
  have hcv : ∀ n x, E n / 2 - M.S.cv (e n) x = ∫ y, M.S.s (x - y) * (E n - e n y) ∂μ := by
    intro n x
    rw [← M.S.cv_const (E n) x, ← M.S.cv_sub (BM.const _) (hbm n), M.S.cv_swap]
    rfl
  have hdi : ∀ n, Integrable (fun y => E n - e n y) μ := fun n => (integrable_const _).sub (hint n)
  have hsi : ∀ n x, Integrable (fun y => M.S.s (x - y) * (E n - e n y)) μ := fun n x => by
    have h1 := mul_bm_int (hdi n) (f := fun y => E n - e n y) (g := fun y => M.S.s (x - y))
      ⟨M.S.cont.measurable.comp (measurable_const.sub measurable_id), Λ, fun y => hΛ _⟩
    simpa only [mul_comm] using h1
  have hlow : ∀ n x, σ * (v * E n - I n) ≤ E n / 2 - M.S.cv (e n) x := fun n x => by
    rw [hcv, ← hdef, ← integral_const_mul]
    exact integral_mono ((hdi n).const_mul _) (hsi n x) fun y =>
      mul_le_mul_of_nonneg_right (hs _) (sub_nonneg.2 (hle n y))
  have hupp : ∀ n x, E n / 2 - M.S.cv (e n) x ≤ Λ * (v * E n - I n) := fun n x => by
    rw [hcv, ← hdef, ← integral_const_mul]
    exact integral_mono (hsi n x) ((hdi n).const_mul _) fun y =>
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hΛ _)) (sub_nonneg.2 (hle n y))
  have hstep : ∀ n x, e (n+1) x ≤ M.S.cv (e n) x + M.S.cv (e (n+2)) x := M.abs_dev_step z b
  have hEs : ∀ n, E (n+1) ≤ (E n + E (n+2)) / 2 - σ * (v * E n - I n) -
      σ * (v * E (n+2) - I (n+2)) := fun n => ciSup_le fun x => by
    linarith [hstep n x, hlow n x, hlow (n+2) x]
  have hEc : ∀ n, 2 * E (n+1) ≤ E n + E (n+2) := fun n => by
    linarith [hEs n, mul_nonneg hσ.le (hG0 n), mul_nonneg hσ.le (hG0 (n+2))]
  have hIc : ∀ n, 2 * I (n+1) ≤ I n + I (n+2) := fun n => by
    have hc : ∀ i, Integrable (M.S.cv (e i)) μ := fun i => M.S.cv_integrable (hint i)
    have h1 := integral_mono (hint (n+1)) ((hc n).add (hc (n+2))) (hstep n)
    have h2 : ∫ x, (M.S.cv (e n) x + M.S.cv (e (n+2)) x) ∂μ = I n / 2 + I (n+2) / 2 := by
      rw [integral_add (hc n) (hc (n+2)), M.S.integral_cv (hint n), M.S.integral_cv (hint (n+2))]
    have h3 : I (n+1) ≤ I n / 2 + I (n+2) / 2 := h1.trans h2.le
    linarith
  have hI0 : ∀ n, 0 ≤ I n := fun n => integral_nonneg (he0 n)
  have hIK : ∀ n, I n ≤ v * K := fun n => by
    linarith [hG0 n, mul_le_mul_of_nonneg_left (hEK n) hv0]
  have limE := tendsto_atTop_ciInf (antitone_of_convex hEc hEK)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hE0 n⟩
  have limI := tendsto_atTop_ciInf (antitone_of_convex hIc hIK)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hI0 n⟩
  set Einf := ⨅ n, E n
  set Iinf := ⨅ n, I n
  have limG : Tendsto (fun n => v * E n - I n) atTop (𝓝 (v * Einf - Iinf)) :=
    (limE.const_mul v).sub limI
  have hG : v * Einf - Iinf = 0 := by
    refine le_antisymm ?_ (ge_of_tendsto' limG hG0)
    have s1 := tendsto_add_atTop_nat 1
    have s2 := tendsto_add_atTop_nat 2
    have h1 := le_of_tendsto_of_tendsto' (limE.comp s1)
      ((((limE.add (limE.comp s2)).div_const 2).sub (limG.const_mul σ)).sub
        ((limG.comp s2).const_mul σ)) hEs
    have h2 : σ * (v * Einf - Iinf) ≤ σ * 0 := by linarith
    exact le_of_mul_le_mul_left h2 hσ
  rw [hG] at limG
  -- the smoothed rows
  set sg : ℝ := if 0 ≤ b then 1 else -1 with hsg
  have hsg1 : |sg| = 1 := by rw [hsg]; split_ifs <;> simp
  refine ⟨sg * (Einf / 2), fun ε hε => ?_⟩
  have hlim : Tendsto (fun n => |E n - Einf| / 2 + Λ * (v * E n - I n)) atTop (𝓝 0) := by
    have h1 := ((limE.sub_const Einf).abs.div_const 2).add (limG.const_mul Λ)
    simpa using h1
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x
  have e1 : M.S.cv (M.dev z b (n+1)) x = sg * M.S.cv (e n) x := by
    rw [← M.S.cv_mul_left]
    congr 1
    ext y
    exact M.dev_sign z b n y
  rw [e1, ← mul_sub, abs_mul, hsg1, one_mul]
  refine le_trans ?_ hn.le
  have h1 := hupp n x
  have h2 := hlow n x
  have h3 := mul_nonneg hσ.le (hG0 n)
  have h4 := abs_le.1 (le_refl |E n - Einf|)
  rw [abs_le]
  constructor <;> linarith

end Model
end Tails

theorem tendsto_inv_row (C : ℝ) : Tendsto (fun n : ℕ => C / (((n+1 : ℕ):ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  push_cast; ring

/-- On the line both rows decay like 1/n. -/
theorem lineTails : lineModel.Tails where
  a := by
    refine tail_of_uniform _ (D := 0) lineModel.a_bm (fun n x => ?_) (tendsto_inv_row (1/π))
    rw [sub_zero, abs_of_pos (lineModel.a_pos n x)]
    refine (aLine_le (by positivity) x).trans (le_of_eq ?_)
    rw [div_div]
  dev z b := by
    refine tail_of_uniform _ (D := 0) (fun n => lineModel.dev_bm z b (n+1)) (fun n x => ?_)
      (tendsto_inv_row (4 * π * |b| * lineModel.g * (1/π)))
    rw [sub_zero]
    refine (lineModel.abs_dev_le z b n x).trans ((lineModel.abs_l_sub_le z b n x).trans ?_)
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by have := lineModel.g_pos; positivity)
    refine (aLine_le (by positivity) x).trans (le_of_eq ?_)
    rw [div_div]

/-- On the circle a_n → 1/(2π) exponentially, and h_n - h_n⁰ becomes constant. -/
theorem circleTails {Δ : ℝ} (hΔ : 1 < Δ) : (circleModel Δ hΔ).Tails where
  a := by
    have ht : 0 < Real.arcosh Δ := Real.arcosh_pos hΔ
    refine tail_of_uniform _ (D := 1 / (2 * π)) (circleModel Δ hΔ).a_bm
      (ε := fun n => Real.exp (-Real.arcosh Δ) ^ (n+1) / (π * (1 - Real.exp (-Real.arcosh Δ))))
      (fun n u => aCirc_asymp ht (by omega) u) ?_
    have h1 : Real.exp (-Real.arcosh Δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le h1).comp
      (tendsto_add_atTop_nat 1)).div_const (π * (1 - Real.exp (-Real.arcosh Δ)))
    simpa using h2
  dev := (circleModel Δ hΔ).tail_dev_compact

#print axioms lineTails
#print axioms circleTails
end XXZ.AnnalsGibbs.TBA
end
