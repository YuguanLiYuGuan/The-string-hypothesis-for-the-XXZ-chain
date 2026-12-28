import AnnalsGibbs.ClaudeTBAHoles
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
Competitors for the variational principle of Section 4.1: masses, the tangent of the
binary entropy, and the summation by parts that produces the remainder R_n of (4.10).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

section Sequences
variable {m : ℕ → ℝ}

theorem antitone_of_convex (hc : ∀ n, 2 * m (n+1) ≤ m n + m (n+2)) {C : ℝ} (hC : ∀ n, m n ≤ C) :
    Antitone m := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h := nonpos_of_bounded (D := fun k => m (n+k) - m n) (by simp)
    (fun k => by have := hc (n+k); simp only [← add_assoc]; linarith)
    (M := C - m n) (fun k => by linarith [hC (n+k)]) 1
  have h' : m (n+1) - m n ≤ 0 := h
  linarith

theorem step_antitone (hc : ∀ n, 2 * m (n+1) ≤ m n + m (n+2)) :
    Antitone fun n => m n - m (n+1) :=
  antitone_nat_of_succ_le fun n => by linarith [hc n]

theorem mul_step_le (hc : ∀ n, 2 * m (n+1) ≤ m n + m (n+2)) {k n : ℕ} (hkn : k ≤ n) :
    ((n:ℝ) - k) * (m n - m (n+1)) ≤ m k - m n := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    have h1 : m (n+1) - m (n+1+1) ≤ m n - m (n+1) := step_antitone hc (Nat.le_succ n)
    have h2 : (0:ℝ) ≤ (n:ℝ) - k := sub_nonneg.2 (by exact_mod_cast hkn)
    push_cast
    nlinarith

/-- n (m_n - m_{n+1}) → 0 for a bounded convex sequence. -/
theorem tendsto_mul_step (hc : ∀ n, 2 * m (n+1) ≤ m n + m (n+2)) {C c : ℝ}
    (hC : ∀ n, m n ≤ C) (hl : Tendsto m atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ) * (m n - m (n+1))) atTop (𝓝 0) := by
  have ha := antitone_of_convex hc hC
  have hd : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun a ha => by omega⟩
  have h2 : Tendsto (fun n : ℕ => 2 * (m (n/2) - m n)) atTop (𝓝 0) := by
    have := ((hl.comp hd).sub hl).const_mul 2
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => ?_) fun n => ?_
  · exact mul_nonneg n.cast_nonneg (sub_nonneg.2 (ha (Nat.le_succ n)))
  · have h := mul_step_le hc (show n / 2 ≤ n by omega)
    have h3 : 0 ≤ m n - m (n+1) := sub_nonneg.2 (ha (Nat.le_succ n))
    have h4 : (n:ℝ) ≤ 2 * ((n:ℝ) - (n/2 : ℕ)) := by
      have : 2 * (n/2) ≤ n := by omega
      have : (2:ℝ) * ((n/2 : ℕ):ℝ) ≤ n := by exact_mod_cast this
      linarith
    simp only
    nlinarith

theorem weighted_partial (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j:ℝ)+1) * (m (j+2) - 2 * m (j+1) + m j) =
      m 0 - m n - n * (m n - m (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Σ_j j (m_{j+1} - 2 m_j + m_{j-1}) = m_0 - c. -/
theorem hasSum_weighted (hc : ∀ n, 2 * m (n+1) ≤ m n + m (n+2)) {C c : ℝ}
    (hC : ∀ n, m n ≤ C) (hl : Tendsto m atTop (𝓝 c)) :
    HasSum (fun j : ℕ => ((j:ℝ)+1) * (m (j+2) - 2 * m (j+1) + m j)) (m 0 - c) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j => ?_) _).2 ?_
  · exact mul_nonneg (by positivity) (by linarith [hc j])
  · simp only [weighted_partial]
    have := (tendsto_const_nhds (x := m 0)).sub hl |>.sub (tendsto_mul_step hc hC hl)
    simpa using this

end Sequences

/-! ### The tangent of the binary entropy -/

theorem cross_entropy {v p : ℝ} (hv : 0 ≤ v) (hp : 0 < p) :
    v * Real.log p - v * Real.log v ≤ p - v ∧
      (v * Real.log p - v * Real.log v = p - v → v = p) := by
  rcases hv.eq_or_lt with h | h
  · subst h
    refine ⟨by simpa using hp.le, fun e => ?_⟩
    simpa using e
  · have e : v * Real.log p - v * Real.log v = v * Real.log (p / v) := by
      rw [Real.log_div hp.ne' h.ne']; ring
    have e2 : p - v = v * (p / v - 1) := by field_simp
    rw [e, e2]
    refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hv,
      fun h1 => ?_⟩
    by_contra hne
    have h3 : p / v ≠ 1 := fun h4 => hne ((div_eq_one_iff_eq h.ne').1 h4).symm
    have h5 := Real.log_lt_sub_one_of_pos (by positivity : 0 < p / v) h3
    exact absurd h1 (mul_lt_mul_of_pos_left h5 h).ne

/-- With h = log(1+e^l): T H₂((T-H)/T) ≤ T h - H l, and equality forces H = q T. -/
theorem entropy_tangent {T H : ℝ} (l : ℝ) (h0 : 0 ≤ H) (h1 : H ≤ T) :
    T * Real.binEntropy ((T - H) / T) ≤ T * soft l - H * l ∧
      (T * Real.binEntropy ((T - H) / T) = T * soft l - H * l → H = fill l * T) := by
  rcases (h0.trans h1).eq_or_lt with h | h
  · have : H = 0 := le_antisymm (h ▸ h1) h0
    subst h; subst this
    simp
  · set v := (T - H) / T with hv
    have hv0 : 0 ≤ v := div_nonneg (by linarith) h.le
    have hv1 : 1 - v = H / T := by rw [hv]; field_simp; ring
    have hv2 : 0 ≤ 1 - v := by rw [hv1]; positivity
    have hH : H = (1 - v) * T := by rw [hv1]; field_simp
    have hp : 0 < 1 - fill l := by linarith [fill_lt_one l]
    have e1 : Real.log (1 - fill l) = - soft l := by
      rw [one_sub_fill, Real.log_inv, soft]
    have e2 : Real.log (fill l) = l - soft l := by
      rw [fill, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, soft]
    obtain ⟨a1, a2⟩ := cross_entropy hv0 hp
    obtain ⟨b1, b2⟩ := cross_entropy hv2 (fill_pos l)
    rw [e1] at a1 a2
    rw [e2] at b1 b2
    have eb : Real.binEntropy v = - (v * Real.log v) - (1 - v) * Real.log (1 - v) := by
      unfold Real.binEntropy
      rw [Real.log_inv, Real.log_inv]; ring
    have key : Real.binEntropy v ≤ soft l - (1 - v) * l := by rw [eb]; linarith
    have eT : T * soft l - H * l = T * (soft l - (1 - v) * l) := by rw [hH]; ring
    rw [eT]
    refine ⟨mul_le_mul_of_nonneg_left key h.le, fun he => ?_⟩
    have he' : Real.binEntropy v = soft l - (1 - v) * l := mul_left_cancel₀ h.ne' he
    rw [eb] at he'
    have hvp : v = 1 - fill l := a2 (by linarith)
    rw [hH, hvp]; ring

section Pairing
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (S : HalfKernel X μ)

theorem mul_bm_int {f g : X → ℝ} (hf : Integrable f μ) (hg : BM g) :
    Integrable (fun x => f x * g x) μ := by
  obtain ⟨C, hC⟩ := hg.bdd
  exact hf.mul_bdd (c := C) hg.meas.aestronglyMeasurable (Eventually.of_forall hC)

/-- ⟨f, s*g⟩ = ⟨g, s*f⟩. -/
theorem HalfKernel.pair_symm {f g : X → ℝ} (hf : Integrable f μ) (hg : BM g) :
    ∫ x, f x * S.cv g x ∂μ = ∫ x, g x * S.cv f x ∂μ := by
  have h1 : Integrable (fun p : X × X => f p.2 * S.s (p.1 - p.2) * g p.1) (μ.prod μ) := by
    obtain ⟨C, hC⟩ := hg.bdd
    have h0 := hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) S.int
    refine Integrable.mul_bdd (c := C) h0
      (hg.meas.comp measurable_fst).aestronglyMeasurable (Eventually.of_forall fun p => hC _)
  calc ∫ x, f x * S.cv g x ∂μ = ∫ t, ∫ x, f t * S.s (x - t) * g x ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only
        rw [S.cv_swap, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [smul_eq_mul]
        rw [← S.even (x - t), neg_sub]; ring
    _ = ∫ x, ∫ t, f t * S.s (x - t) * g x ∂μ ∂μ :=
        integral_integral_swap (f := fun t x => f t * S.s (x - t) * g x) h1.swap
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        rw [S.cv_swap, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [smul_eq_mul]; ring

theorem HalfKernel.cv_zero (h : X → ℝ) : S.cv h 0 = ∫ x, S.s x * h x ∂μ := by
  rw [S.cv_swap]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [S.even]

/-- Competitors: T = e₁ s + K H at every point, 0 ≤ H ≤ T, and bounded masses. -/
structure Comp (H T : ℕ → X → ℝ) : Prop where
  meas : ∀ n, Measurable (H (n+1))
  nonneg : ∀ n x, 0 ≤ H (n+1) x
  le : ∀ n x, H (n+1) x ≤ T (n+1) x
  int : ∀ n, Integrable (H (n+1)) μ
  mass : ∃ C, ∀ n, ∫ x, H (n+1) x ∂μ ≤ C
  first : ∀ x, T 1 x = S.s x + S.cv (H 2) x
  step : ∀ n x, T (n+2) x = S.cv (H (n+1)) x + S.cv (H (n+3)) x

/-- The masses m_0 = 1, m_j = ∫ H_j. -/
def ms (μ : Measure X) (H : ℕ → X → ℝ) (n : ℕ) : ℝ := if n = 0 then 1 else ∫ x, H n x ∂μ

theorem ms_succ (H : ℕ → X → ℝ) (n : ℕ) : ms μ H (n+1) = ∫ x, H (n+1) x ∂μ := by simp [ms]

/-- The remainder R_{n+1} = ⟨H_{n+2}, s*h_{n+1}⟩ - ⟨H_{n+1}, s*h_{n+2}⟩. -/
def rem (H h : ℕ → X → ℝ) (n : ℕ) : ℝ :=
  ∫ x, H (n+2) x * S.cv (h (n+1)) x ∂μ - ∫ x, H (n+1) x * S.cv (h (n+2)) x ∂μ

namespace Comp
variable {S} {H T : ℕ → X → ℝ}

theorem cv_le_mass {N : ℝ} (hN : ∀ x, S.s x ≤ N) {f : X → ℝ} (hf : Integrable f μ)
    (h0 : ∀ x, 0 ≤ f x) (x : X) : S.cv f x ≤ N * ∫ y, f y ∂μ := by
  rw [S.cv_swap, ← integral_const_mul]
  have hs : BM fun y => S.s (x - y) := by
    refine ⟨S.cont.measurable.comp (measurable_const.sub measurable_id), N, fun y => ?_⟩
    rw [Real.norm_of_nonneg (S.pos _).le]; exact hN _
  refine integral_mono ?_ (hf.const_mul N) fun y => mul_le_mul_of_nonneg_right (hN _) (h0 y)
  have := mul_bm_int hf hs
  simpa only [smul_eq_mul, mul_comm] using this

/-- The total densities are bounded uniformly in the row. -/
theorem bound (C : Comp S H T) (hs : BM S.s) : ∃ B, 0 ≤ B ∧ ∀ n x, T (n+1) x ≤ B := by
  obtain ⟨N, hN0, hN⟩ := hs.exists_nonneg
  obtain ⟨M, hM⟩ := C.mass
  have hN' : ∀ x, S.s x ≤ N := fun x => (le_abs_self _).trans (hN x)
  have h1 : ∀ n x, S.cv (H (n+1)) x ≤ N * M := fun n x =>
    (cv_le_mass hN' (C.int n) (C.nonneg n) x).trans (mul_le_mul_of_nonneg_left (hM n) hN0)
  have hM0 : 0 ≤ M := (integral_nonneg (C.nonneg 0)).trans (hM 0)
  refine ⟨N + 2 * (N * M), by positivity, fun n x => ?_⟩
  have h2 : 0 ≤ N * M := by positivity
  cases n with
  | zero => rw [C.first]; linarith [hN' x, h1 1 x]
  | succ n => rw [C.step]; linarith [h1 n x, h1 (n+2) x]

theorem T_nonneg (C : Comp S H T) (n : ℕ) (x : X) : 0 ≤ T (n+1) x := (C.nonneg n x).trans (C.le n x)

theorem H_bm (C : Comp S H T) (hs : BM S.s) (n : ℕ) : BM (H (n+1)) := by
  obtain ⟨B, _, hB⟩ := C.bound hs
  refine ⟨C.meas n, B, fun x => ?_⟩
  rw [Real.norm_of_nonneg (C.nonneg n x)]
  exact (C.le n x).trans (hB n x)

theorem T_eq_one (C : Comp S H T) : T 1 = fun x => S.s x + S.cv (H 2) x := funext C.first
theorem T_eq_succ (C : Comp S H T) (n : ℕ) :
    T (n+2) = fun x => S.cv (H (n+1)) x + S.cv (H (n+3)) x := funext (C.step n)

theorem T_bm (C : Comp S H T) (hs : BM S.s) (n : ℕ) : BM (T (n+1)) := by
  cases n with
  | zero => rw [C.T_eq_one]; exact hs.add (S.cv_bm (C.H_bm hs 1))
  | succ n =>
    rw [C.T_eq_succ]
    exact (S.cv_bm (C.H_bm hs n)).add (S.cv_bm (C.H_bm hs (n+2)))

theorem T_int (C : Comp S H T) (n : ℕ) : Integrable (T (n+1)) μ := by
  cases n with
  | zero => rw [C.T_eq_one]; exact S.int.add (S.cv_integrable (C.int 1))
  | succ n =>
    rw [C.T_eq_succ]
    exact (S.cv_integrable (C.int n)).add (S.cv_integrable (C.int (n+2)))

/-- ∫ T_j = (m_{j-1} + m_{j+1}) / 2. -/
theorem T_mass (C : Comp S H T) (n : ℕ) :
    ∫ x, T (n+1) x ∂μ = (ms μ H n + ms μ H (n+2)) / 2 := by
  cases n with
  | zero =>
    rw [C.T_eq_one, integral_add S.int (S.cv_integrable (C.int 1)), S.half,
      S.integral_cv (C.int 1), ms_succ]
    simp only [ms, ite_true]
    ring
  | succ n =>
    rw [C.T_eq_succ, integral_add (S.cv_integrable (C.int n)) (S.cv_integrable (C.int (n+2))),
      S.integral_cv (C.int n), S.integral_cv (C.int (n+2)), ms_succ, ms_succ]
    ring

/-- m_{j+1} - 2 m_j + m_{j-1} = 2 ∫ ρ_j. -/
theorem ρ_mass (C : Comp S H T) (n : ℕ) : ∫ x, (T (n+1) x - H (n+1) x) ∂μ =
    (ms μ H (n+2) - 2 * ms μ H (n+1) + ms μ H n) / 2 := by
  rw [integral_sub (C.T_int n) (C.int n), C.T_mass, ms_succ H n]
  ring

theorem convex (C : Comp S H T) (n : ℕ) :
    2 * ms μ H (n+1) ≤ ms μ H n + ms μ H (n+2) := by
  have h : 0 ≤ ∫ x, (T (n+1) x - H (n+1) x) ∂μ :=
    integral_nonneg fun x => sub_nonneg.2 (C.le n x)
  rw [C.ρ_mass] at h
  linarith

theorem ms_nonneg (C : Comp S H T) (n : ℕ) : 0 ≤ ms μ H n := by
  cases n with
  | zero => simp [ms]
  | succ n => rw [ms_succ]; exact integral_nonneg (C.nonneg n)

theorem ms_bdd (C : Comp S H T) : ∃ B, ∀ n, ms μ H n ≤ B := by
  obtain ⟨M, hM⟩ := C.mass
  refine ⟨max 1 M, fun n => ?_⟩
  cases n with
  | zero => simp [ms]
  | succ n => rw [ms_succ]; exact (hM n).trans (le_max_right _ _)

theorem ms_antitone (C : Comp S H T) : Antitone (ms μ H) := by
  obtain ⟨B, hB⟩ := C.ms_bdd
  exact antitone_of_convex C.convex hB

theorem ms_le_one (C : Comp S H T) (n : ℕ) : ms μ H n ≤ 1 := by
  have := C.ms_antitone (Nat.zero_le n)
  simpa [ms] using this

/-- The limiting mass c. -/
theorem exists_limit (C : Comp S H T) : ∃ c, 0 ≤ c ∧ c ≤ 1 ∧ Tendsto (ms μ H) atTop (𝓝 c) := by
  have hb : BddBelow (range (ms μ H)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact C.ms_nonneg n⟩
  refine ⟨⨅ n, ms μ H n, le_ciInf C.ms_nonneg, ?_, tendsto_atTop_ciInf C.ms_antitone hb⟩
  exact (ciInf_le hb 0).trans (C.ms_le_one 0)

/-- (4.7): ν' = Σ_j j ∫ρ_j = (1-c)/2. -/
theorem hasSum_mass (C : Comp S H T) {c : ℝ} (hc : Tendsto (ms μ H) atTop (𝓝 c)) :
    HasSum (fun j : ℕ => ((j:ℝ)+1) * ∫ x, (T (j+1) x - H (j+1) x) ∂μ) ((1 - c) / 2) := by
  have h := (hasSum_weighted C.convex C.ms_le_one hc).div_const 2
  have e0 : ms μ H 0 = 1 := by simp [ms]
  rw [e0] at h
  have e : (fun j : ℕ => ((j:ℝ)+1) * ∫ x, (T (j+1) x - H (j+1) x) ∂μ) =
      fun j : ℕ => ((j:ℝ)+1) * (ms μ H (j+2) - 2 * ms μ H (j+1) + ms μ H j) / 2 := by
    ext j
    rw [C.ρ_mass]; ring
  rw [e]
  exact h

/-- Summation by parts through row n+1. -/
theorem green_sum (C : Comp S H T) (hs : BM S.s) {h l : ℕ → X → ℝ} {β : ℝ}
    (hh : ∀ n, BM (h (n+1))) (hl : ∀ n, BM (l (n+1)))
    (l1 : ∀ x, l 1 x = β * S.s x + S.cv (h 2) x)
    (l2 : ∀ n x, l (n+2) x = S.cv (h (n+1)) x + S.cv (h (n+3)) x) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), ∫ x, (T (j+1) x * h (j+1) x - H (j+1) x * l (j+1) x) ∂μ =
      S.cv (h 1) 0 - β * S.cv (H 1) 0 + rem S H h n := by
  have hT : ∀ j, Integrable (fun x => T (j+1) x * h (j+1) x) μ := fun j =>
    mul_bm_int (C.T_int j) (hh j)
  have hH : ∀ j, Integrable (fun x => H (j+1) x * l (j+1) x) μ := fun j =>
    mul_bm_int (C.int j) (hl j)
  have hc : ∀ i j, Integrable (fun x => H (i+1) x * S.cv (h (j+1)) x) μ := fun i j =>
    mul_bm_int (C.int i) (S.cv_bm (hh j))
  have hc' : ∀ i j, Integrable (fun x => h (i+1) x * S.cv (H (j+1)) x) μ := fun i j => by
    have := mul_bm_int (S.cv_integrable (C.int j)) (hh i)
    simpa only [mul_comm] using this
  have hsy : ∀ i j, ∫ x, h (i+1) x * S.cv (H (j+1)) x ∂μ =
      ∫ x, H (j+1) x * S.cv (h (i+1)) x ∂μ := fun i j => (S.pair_symm (C.int j) (hh i)).symm
  induction n with
  | zero =>
    rw [Finset.sum_range_one, integral_sub (hT 0) (hH 0)]
    have e1 : ∫ x, T (0+1) x * h (0+1) x ∂μ =
        S.cv (h 1) 0 + ∫ x, H 2 x * S.cv (h 1) x ∂μ := by
      rw [S.cv_zero, ← hsy 0 1, ← integral_add (mul_bm_int S.int (hh 0)) (hc' 0 1)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [zero_add]
      rw [C.first]; ring
    have e2 : ∫ x, H (0+1) x * l (0+1) x ∂μ =
        β * S.cv (H 1) 0 + ∫ x, H 1 x * S.cv (h 2) x ∂μ := by
      rw [S.cv_zero, ← integral_const_mul, ← integral_add
        ((mul_bm_int S.int (C.H_bm hs 0)).const_mul β) (hc 0 1)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [zero_add]
      rw [l1]; ring
    rw [e1, e2, rem]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, integral_sub (hT (n+1)) (hH (n+1))]
    have e1 : ∫ x, T (n+1+1) x * h (n+1+1) x ∂μ =
        ∫ x, H (n+1) x * S.cv (h (n+2)) x ∂μ + ∫ x, H (n+3) x * S.cv (h (n+2)) x ∂μ := by
      rw [← hsy (n+1) n, ← hsy (n+1) (n+2), ← integral_add (hc' (n+1) n) (hc' (n+1) (n+2))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [C.step]; ring
    have e2 : ∫ x, H (n+1+1) x * l (n+1+1) x ∂μ =
        ∫ x, H (n+2) x * S.cv (h (n+1)) x ∂μ + ∫ x, H (n+2) x * S.cv (h (n+3)) x ∂μ := by
      rw [← integral_add (hc (n+1) n) (hc (n+1) (n+2))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [l2]; ring
    rw [e1, e2, rem, rem]
    ring

end Comp

/-- The smoothed rows s*d_n tend uniformly to a constant. -/
def Tail (d : ℕ → X → ℝ) : Prop :=
  ∃ D : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x, |S.cv (d (n+1)) x - D| ≤ ε

/-- The limit of the remainder: only the growing constants contribute. -/
theorem Comp.rem_limit {S : HalfKernel X μ} {H T : ℕ → X → ℝ} (C : Comp S H T)
    {h d : ℕ → X → ℝ} {α : ℕ → ℝ} {c θ : ℝ} (hd : ∀ n, BM (d (n+1)))
    (he : ∀ n x, h (n+1) x = α (n+1) + d (n+1) x) (ht : Tail S d)
    (hc : Tendsto (ms μ H) atTop (𝓝 c))
    (hα : Tendsto (fun n => α (n+2) - α (n+1)) atTop (𝓝 θ)) :
    Tendsto (rem S H h) atTop (𝓝 (-(θ * c / 2))) := by
  obtain ⟨D, hD⟩ := ht
  have hint : ∀ i j, Integrable (fun x => H (i+1) x * S.cv (d (j+1)) x) μ := fun i j =>
    mul_bm_int (C.int i) (S.cv_bm (hd j))
  -- pairing with a smoothed row
  have hp : ∀ i j, ∫ x, H (i+1) x * S.cv (h (j+1)) x ∂μ =
      α (j+1) / 2 * ms μ H (i+1) + ∫ x, H (i+1) x * S.cv (d (j+1)) x ∂μ := by
    intro i j
    rw [ms_succ, ← integral_const_mul, ← integral_add ((C.int i).const_mul _) (hint i j)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : h (j+1) = fun y => α (j+1) + d (j+1) y := funext (he j)
    simp only
    rw [this, S.cv_add (BM.const _) (hd j), S.cv_const]; ring
  -- the bounded part converges to D c
  have hq : ∀ {i j : ℕ → ℕ}, Tendsto i atTop atTop → Tendsto j atTop atTop →
      Tendsto (fun n => ∫ x, H (i n + 1) x * S.cv (d (j n + 1)) x ∂μ) atTop (𝓝 (D * c)) := by
    intro i j hi hj
    have h1 : Tendsto (fun n => D * ms μ H (i n + 1)) atTop (𝓝 (D * c)) :=
      (hc.comp ((tendsto_add_atTop_nat 1).comp hi)).const_mul D
    have h2 : Tendsto (fun n => ∫ x, H (i n + 1) x * S.cv (d (j n + 1)) x ∂μ -
        D * ms μ H (i n + 1)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop']
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hj.eventually (hD (ε/2) (by positivity)))
      refine ⟨N, fun n hn => ?_⟩
      have h3 := hN n hn.le
      rw [Real.dist_eq, sub_zero, ms_succ, ← integral_const_mul,
        ← integral_sub (hint _ _) ((C.int _).const_mul D)]
      have h4 : |∫ x, (H (i n + 1) x * S.cv (d (j n + 1)) x - D * H (i n + 1) x) ∂μ| ≤
          ∫ x, ε / 2 * H (i n + 1) x ∂μ := by
        refine (abs_integral_le_integral_abs).trans (integral_mono
          ((hint _ _).sub ((C.int _).const_mul D)).abs ((C.int _).const_mul _) fun x => ?_)
        simp only
        rw [show H (i n + 1) x * S.cv (d (j n + 1)) x - D * H (i n + 1) x =
          (S.cv (d (j n + 1)) x - D) * H (i n + 1) x by ring, abs_mul,
          abs_of_nonneg (C.nonneg _ x)]
        exact mul_le_mul_of_nonneg_right (h3 x) (C.nonneg _ x)
      rw [integral_const_mul, ← ms_succ] at h4
      have h5 := C.ms_le_one (i n + 1)
      have h6 := C.ms_nonneg (i n + 1)
      nlinarith
    have := h2.add h1
    simpa using this
  -- the constants grow at most linearly
  obtain ⟨B, hB⟩ := hα.norm.bddAbove_range
  have hB' : ∀ n, |α (n+2) - α (n+1)| ≤ B := fun n => hB ⟨n, rfl⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB' 0)
  have hlin : ∀ n : ℕ, |α (n+1)| ≤ (|α 1| + B) * ((n+1 : ℕ):ℝ) := by
    intro n
    induction n with
    | zero => simpa using hB0
    | succ n ih =>
      have h1 := abs_add_le (α (n+1)) (α (n+2) - α (n+1))
      rw [add_sub_cancel] at h1
      have h2 := hB' n
      have h3 := abs_nonneg (α 1)
      push_cast at ih ⊢
      change |α (n+2)| ≤ _
      nlinarith
  have hstep := (tendsto_mul_step C.convex C.ms_le_one hc).comp (tendsto_add_atTop_nat 1)
  have ht1 : Tendsto (fun n => α (n+1) * (ms μ H (n+1) - ms μ H (n+2))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => (|α 1| + B) *
      (((n+1 : ℕ):ℝ) * (ms μ H (n+1) - ms μ H (n+1+1)))) (fun n => ?_) ?_
    · have h1 : 0 ≤ ms μ H (n+1) - ms μ H (n+2) :=
        sub_nonneg.2 (C.ms_antitone (Nat.le_succ (n+1)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hlin n) h1
    · simpa using hstep.const_mul (|α 1| + B)
  have ht2 : Tendsto (fun n => (α (n+2) - α (n+1)) * ms μ H (n+1)) atTop (𝓝 (θ * c)) :=
    hα.mul (hc.comp (tendsto_add_atTop_nat 1))
  have h1 := hq (tendsto_add_atTop_nat 1) tendsto_id
  have h2 := hq tendsto_id (tendsto_add_atTop_nat 1)
  have hf := ((ht1.add ht2).div_const 2).neg.add (h1.sub h2)
  have e : rem S H h = fun n => -((α (n+1) * (ms μ H (n+1) - ms μ H (n+2)) +
      (α (n+2) - α (n+1)) * ms μ H (n+1)) / 2) +
      (∫ x, H (n + 1 + 1) x * S.cv (d (id n + 1)) x ∂μ -
        ∫ x, H (id n + 1) x * S.cv (d (n + 1 + 1)) x ∂μ) := by
    ext n
    rw [rem, hp (n+1) n, hp n (n+1)]
    simp only [id]
    ring
  rw [e]
  simpa using hf

end Pairing
#print axioms Comp.green_sum
#print axioms Comp.rem_limit
#print axioms entropy_tangent
end XXZ.AnnalsGibbs.TBA
end
