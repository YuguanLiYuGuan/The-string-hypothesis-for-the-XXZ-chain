import AnnalsGibbs.ClaudeTBATail

/-!
Proposition 4.3 (prop:varaxis) for the actual kernels at Δ = 1 and Δ > 1.  Competitors
are taken in the almost-everywhere sense.  The function P is the one of (4.8), built
from the TBA solution.  Its identification with the pressure of the chain is not used.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

section Statement
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]

/-- Competitors of Section 4.1: T = e₁ s + K H, 0 ≤ H ≤ T almost everywhere, ρ = T - H,
and sup_j ∫H_j < ∞. -/
structure Competitor (μ : Measure X) (s : X → ℝ) (H T : ℕ → X → ℝ) : Prop where
  int : ∀ j, 1 ≤ j → Integrable (H j) μ
  nonneg : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, 0 ≤ H j x
  le : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, H j x ≤ T j x
  mass : ∃ C, ∀ j, 1 ≤ j → ∫ x, H j x ∂μ ≤ C
  eq : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, T j x = src s j x + KOp μ s H j x

/-- The binary entropy H₂(v) = -v log v - (1-v) log(1-v), zero at the endpoints. -/
theorem binEntropy_eq (v : ℝ) :
    Real.binEntropy v = -v * Real.log v - (1 - v) * Real.log (1 - v) := by
  unfold Real.binEntropy
  rw [Real.log_inv, Real.log_inv]; ring

/-- S' = Σ_j ∫ T_j H₂(ρ_j/T_j). -/
def entropyYY (μ : Measure X) (H T : ℕ → X → ℝ) : ℝ :=
  ∑' j : ℕ, ∫ x, T (j+1) x * Real.binEntropy ((T (j+1) x - H (j+1) x) / T (j+1) x) ∂μ

/-- e' = 4πg Σ_j ∫ a_j ρ_j. -/
def energyTBA (μ : Measure X) (a : ℕ → X → ℝ) (g : ℝ) (H T : ℕ → X → ℝ) : ℝ :=
  4 * π * g * ∑' j : ℕ, ∫ x, a (j+1) x * (T (j+1) x - H (j+1) x) ∂μ

/-- ν' = Σ_j j ∫ ρ_j. -/
def densityTBA (μ : Measure X) (H T : ℕ → X → ℝ) : ℝ :=
  ∑' j : ℕ, ((j:ℝ)+1) * ∫ x, (T (j+1) x - H (j+1) x) ∂μ

/-- The convolution s * f of Mathlib. -/
def conv (μ : Measure X) (s f : X → ℝ) : X → ℝ :=
  convolution s f (ContinuousLinearMap.mul ℝ ℝ) μ

/-- P = (s*h_1)(0) - b e_*, with e_* = 4πg (s*a_1)(0) and h_1 = log(1+exp l_1). -/
def pressureTBA (μ : Measure X) (s : X → ℝ) (a : ℕ → X → ℝ) (g b : ℝ) (l : ℕ → X → ℝ) : ℝ :=
  conv μ s (fun x => Real.log (1 + Real.exp (l 1 x))) 0 - b * (4 * π * g * conv μ s (a 1) 0)

/-- The remainder R_{n+1} = ⟨H_{n+2}, s*h_{n+1}⟩ - ⟨H_{n+1}, s*h_{n+2}⟩ of (4.10),
with h_j = log(1 + exp l_j). -/
def remainder (μ : Measure X) (s : X → ℝ) (H l : ℕ → X → ℝ) (n : ℕ) : ℝ :=
  ∫ x, H (n+2) x * conv μ s (fun y => Real.log (1 + Real.exp (l (n+1) y))) x ∂μ -
    ∫ x, H (n+1) x * conv μ s (fun y => Real.log (1 + Real.exp (l (n+2) y))) x ∂μ

/-- The holes H = qT of a solution. -/
def holes (l T : ℕ → X → ℝ) (j : ℕ) (x : X) : ℝ := fill (l j x) * T j x

/-- The content of Proposition 4.3 with the identities (4.7), (4.8) and (4.10), for a family
(l,T) of solutions of (4.2)-(4.4) indexed by the field z and by b. -/
structure VariationalStatement (μ : Measure X) (s : X → ℝ) (a : ℕ → X → ℝ) (g : ℝ)
    (l T : ℝ → ℝ → ℕ → X → ℝ) : Prop where
  /-- the equilibrium densities are admissible -/
  admissible : ∀ z b, Competitor μ s (holes (l z b) (T z b)) (T z b)
  /-- m_{j+1} - 2 m_j + m_{j-1} = 2 ∫ρ_j ≥ 0 for the masses m_0 = 1, m_j = ∫H_j, which
  decrease to some c ≥ 0 with n (m_n - m_{n+1}) → 0, and (4.7): Σ_j j∫ρ_j = (1-c)/2 -/
  mass : ∀ H' T', Competitor μ s H' T' →
    (∀ j : ℕ, Integrable (fun x => T' (j+1) x - H' (j+1) x) μ ∧
      ms μ H' (j+2) - 2 * ms μ H' (j+1) + ms μ H' j = 2 * ∫ x, (T' (j+1) x - H' (j+1) x) ∂μ ∧
      2 * ms μ H' (j+1) ≤ ms μ H' j + ms μ H' (j+2)) ∧
    Antitone (ms μ H') ∧
    Tendsto (fun n : ℕ => n * (ms μ H' n - ms μ H' (n+1))) atTop (𝓝 0) ∧
    ∃ c, 0 ≤ c ∧ Tendsto (ms μ H') atTop (𝓝 c) ∧
      HasSum (fun j : ℕ => ((j:ℝ)+1) * ∫ x, (T' (j+1) x - H' (j+1) x) ∂μ) ((1 - c) / 2)
  /-- c = 0 at equilibrium and z = 0 -/
  mass_zero : ∀ b, Tendsto (ms μ (holes (l 0 b) (T 0 b))) atTop (𝓝 0)
  /-- (4.8): Σ_j ∫a_jρ_j = (s*a_1)(0) - (s*H_1)(0) -/
  energy : ∀ H' T', Competitor μ s H' T' →
    (∀ j : ℕ, Integrable (fun x => a (j+1) x * (T' (j+1) x - H' (j+1) x)) μ) ∧
    HasSum (fun j : ℕ => ∫ x, a (j+1) x * (T' (j+1) x - H' (j+1) x) ∂μ)
      (conv μ s (a 1) 0 - conv μ s (H' 1) 0)
  /-- the entropy is finite -/
  finite : ∀ H' T', Competitor μ s H' T' →
    (∀ j : ℕ, Integrable (fun x => T' (j+1) x *
      Real.binEntropy ((T' (j+1) x - H' (j+1) x) / T' (j+1) x)) μ) ∧
    Summable (fun j : ℕ => ∫ x, T' (j+1) x *
      Real.binEntropy ((T' (j+1) x - H' (j+1) x) / T' (j+1) x) ∂μ)
  /-- (4.10) through row n+1, for the equilibrium l, h and the densities of a competitor -/
  tangent : ∀ z b H' T', Competitor μ s H' T' → ∀ n : ℕ,
    ∑ j ∈ Finset.range (n+1), ∫ x, T' (j+1) x *
        Real.binEntropy ((T' (j+1) x - H' (j+1) x) / T' (j+1) x) ∂μ ≤
      ∑ j ∈ Finset.range (n+1), ∫ x, (T' (j+1) x * Real.log (1 + Real.exp (l z b (j+1) x)) -
        H' (j+1) x * l z b (j+1) x) ∂μ ∧
    ∑ j ∈ Finset.range (n+1), ∫ x, (T' (j+1) x * Real.log (1 + Real.exp (l z b (j+1) x)) -
        H' (j+1) x * l z b (j+1) x) ∂μ =
      conv μ s (fun x => Real.log (1 + Real.exp (l z b 1 x))) 0 -
        4 * π * b * g * conv μ s (H' 1) 0 + remainder μ s H' (l z b) n
  /-- R_n → -|z| c / 2 -/
  rem_limit : ∀ z b H' T' c, Competitor μ s H' T' → Tendsto (ms μ H') atTop (𝓝 c) →
    Tendsto (remainder μ s H' (l z b)) atTop (𝓝 (-(|z| * c / 2)))
  /-- (4.9) -/
  le : ∀ z ≤ 0, ∀ b H' T', Competitor μ s H' T' →
    entropyYY μ H' T' - b * energyTBA μ a g H' T' + z * (densityTBA μ H' T' - 1/2) ≤
      pressureTBA μ s a g b (l z b)
  /-- equality precisely at equilibrium -/
  eq_iff : ∀ z ≤ 0, ∀ b H' T', Competitor μ s H' T' →
    (entropyYY μ H' T' - b * energyTBA μ a g H' T' + z * (densityTBA μ H' T' - 1/2) =
      pressureTBA μ s a g b (l z b) ↔
      ∀ j, 1 ≤ j → H' j =ᵐ[μ] holes (l z b) (T z b) j ∧ T' j =ᵐ[μ] T z b j)
  /-- e = -P_b -/
  deriv_b : ∀ z b, HasDerivAt (fun b => pressureTBA μ s a g b (l z b))
    (-energyTBA μ a g (holes (l z b) (T z b)) (T z b)) b
  /-- ν - 1/2 = P_z wherever P_z exists -/
  deriv_z : ∀ z ≤ 0, ∀ b D, HasDerivAt (fun z => pressureTBA μ s a g b (l z b)) D z →
    densityTBA μ (holes (l z b) (T z b)) (T z b) - 1/2 = D

end Statement

section Reduction
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

theorem HalfKernel.cv_measurable (S : HalfKernel X μ) {f : X → ℝ} (hf : Measurable f) :
    Measurable (S.cv f) := by
  have h : StronglyMeasurable fun p : X × X => f (p.1 - p.2) :=
    (hf.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact h.integral_prod_right.measurable

theorem HalfKernel.cv_add_int (S : HalfKernel X μ) (hs : BM S.s) {f f' : X → ℝ}
    (hf : Integrable f μ) (hf' : Integrable f' μ) (x : X) :
    S.cv (fun y => f y + f' y) x = S.cv f x + S.cv f' x := by
  have hb : BM fun y => S.s (x - y) := by
    obtain ⟨N, hN⟩ := hs.bdd
    exact ⟨hs.meas.comp (measurable_const.sub measurable_id), N, fun y => hN _⟩
  have h : ∀ {k : X → ℝ}, Integrable k μ → Integrable (fun y => S.s (x - y) • k y) μ :=
    fun hk => by simpa only [smul_eq_mul, mul_comm] using mul_bm_int hk hb
  rw [S.cv_swap, S.cv_swap, S.cv_swap, ← integral_add (h hf) (h hf')]
  simp only [smul_add]

theorem HalfKernel.cv_nonneg_ae (S : HalfKernel X μ) {f : X → ℝ} (h : ∀ᵐ y ∂μ, 0 ≤ f y) (x : X) :
    0 ≤ S.cv f x := by
  rw [S.cv_swap]
  exact integral_nonneg_of_ae (h.mono fun y hy => mul_nonneg (S.pos _).le hy)

namespace Model
variable (M : Model X μ)

/-- A competitor in the almost-everywhere sense agrees almost everywhere with one for
which all relations hold at every point. -/
theorem exists_comp {H T : ℕ → X → ℝ} (h : Competitor μ M.S.s H T) :
    ∃ H' T', Comp M.S H' T' ∧ ∀ n, H (n+1) =ᵐ[μ] H' (n+1) ∧ T (n+1) =ᵐ[μ] T' (n+1) := by
  have hex : ∀ n, ∃ G : X → ℝ, Measurable G ∧ H (n+1) =ᵐ[μ] G := fun n =>
    ⟨(h.int (n+1) (by omega)).1.mk _, (h.int (n+1) (by omega)).1.stronglyMeasurable_mk.measurable,
      (h.int (n+1) (by omega)).1.ae_eq_mk⟩
  choose G hGm hGe using hex
  have hGi : ∀ n, Integrable (G n) μ := fun n => (h.int (n+1) (by omega)).congr (hGe n)
  have hG0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ G n x := fun n => by
    filter_upwards [h.nonneg (n+1) (by omega), hGe n] with x h1 h2
    rwa [← h2]
  let T' : ℕ → X → ℝ := fun j => match j with
    | 0 => 0
    | 1 => fun x => M.S.s x + M.S.cv (G 1) x
    | n+2 => fun x => M.S.cv (G n) x + M.S.cv (G (n+2)) x
  have hT'm : ∀ n, Measurable (T' (n+1)) := by
    intro n
    cases n with
    | zero => exact M.S.cont.measurable.add (M.S.cv_measurable (hGm 1))
    | succ n => exact (M.S.cv_measurable (hGm n)).add (M.S.cv_measurable (hGm (n+2)))
  have hT'0 : ∀ n x, 0 ≤ T' (n+1) x := by
    intro n x
    cases n with
    | zero => exact add_nonneg (M.S.pos x).le (M.S.cv_nonneg_ae (hG0 1) x)
    | succ n => exact add_nonneg (M.S.cv_nonneg_ae (hG0 n) x) (M.S.cv_nonneg_ae (hG0 (n+2)) x)
  have hTT : ∀ n, T (n+1) =ᵐ[μ] T' (n+1) := by
    intro n
    filter_upwards [h.eq (n+1) (by omega)] with x hx
    rw [hx]
    cases n with
    | zero =>
      change src M.S.s 1 x + KOp μ M.S.s H 1 x = M.S.s x + M.S.cv (G 1) x
      rw [KOp_one, M.cv_congr_ae (hGe 1)]
      simp [src]
    | succ n =>
      change src M.S.s (n+2) x + KOp μ M.S.s H (n+2) x = M.S.cv (G n) x + M.S.cv (G (n+2)) x
      have h1 : KOp μ M.S.s H (n+2) x = M.S.cv (H (n+1)) x + M.S.cv (H (n+3)) x := by
        rw [← M.S.cv_add_int M.s_bm (h.int (n+1) (by omega)) (h.int (n+3) (by omega))]
        unfold KOp
        rw [← M.S.cv_eq_convolution]
        simp
      rw [h1, M.cv_congr_ae (hGe n), M.cv_congr_ae (hGe (n+2))]
      simp [src]
  let H' : ℕ → X → ℝ := fun j x => match j with
    | 0 => 0
    | n+1 => max 0 (min (G n x) (T' (n+1) x))
  have hHH : ∀ n, H (n+1) =ᵐ[μ] H' (n+1) := by
    intro n
    filter_upwards [hGe n, hTT n, h.nonneg (n+1) (by omega), h.le (n+1) (by omega)]
      with x h1 h2 h3 h4
    change H (n+1) x = max 0 (min (G n x) (T' (n+1) x))
    rw [← h1, ← h2, min_eq_left h4, max_eq_right h3]
  have hGH : ∀ n, G n =ᵐ[μ] H' (n+1) := fun n => (hGe n).symm.trans (hHH n)
  obtain ⟨C, hC⟩ := h.mass
  refine ⟨H', T', ⟨fun n => ?_, fun n x => le_max_left _ _, fun n x => ?_, fun n => ?_, ⟨C, fun n => ?_⟩,
    fun x => ?_, fun n x => ?_⟩, fun n => ⟨hHH n, hTT n⟩⟩
  · exact measurable_const.max ((hGm n).min (hT'm n))
  · exact max_le (hT'0 n x) (min_le_right _ _)
  · exact (h.int (n+1) (by omega)).congr (hHH n)
  · rw [← integral_congr_ae (hHH n)]
    exact hC (n+1) (by omega)
  · change M.S.s x + M.S.cv (G 1) x = _
    rw [M.cv_congr_ae (hGH 1)]
  · change M.S.cv (G n) x + M.S.cv (G (n+2)) x = _
    rw [M.cv_congr_ae (hGH n), M.cv_congr_ae (hGH (n+2))]

theorem entropy_congr {H T H' T' : ℕ → X → ℝ}
    (h : ∀ n, H (n+1) =ᵐ[μ] H' (n+1) ∧ T (n+1) =ᵐ[μ] T' (n+1)) (n : ℕ) :
    ∫ x, T (n+1) x * Real.binEntropy ((T (n+1) x - H (n+1) x) / T (n+1) x) ∂μ =
      ∫ x, T' (n+1) x * Real.binEntropy ((T' (n+1) x - H' (n+1) x) / T' (n+1) x) ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [(h n).1, (h n).2] with x h1 h2
  rw [h1, h2]

theorem weighted_congr {H T H' T' : ℕ → X → ℝ} (w : ℕ → X → ℝ)
    (h : ∀ n, H (n+1) =ᵐ[μ] H' (n+1) ∧ T (n+1) =ᵐ[μ] T' (n+1)) (n : ℕ) :
    ∫ x, w (n+1) x * (T (n+1) x - H (n+1) x) ∂μ =
      ∫ x, w (n+1) x * (T' (n+1) x - H' (n+1) x) ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [(h n).1, (h n).2] with x h1 h2
  rw [h1, h2]

theorem mass_congr {H T H' T' : ℕ → X → ℝ}
    (h : ∀ n, H (n+1) =ᵐ[μ] H' (n+1) ∧ T (n+1) =ᵐ[μ] T' (n+1)) (n : ℕ) :
    ∫ x, (T (n+1) x - H (n+1) x) ∂μ = ∫ x, (T' (n+1) x - H' (n+1) x) ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [(h n).1, (h n).2] with x h1 h2
  rw [h1, h2]

/-- The three functionals only depend on the rows j ≥ 1 up to null sets. -/
theorem functionals_congr {H T H' T' : ℕ → X → ℝ}
    (h : ∀ n, H (n+1) =ᵐ[μ] H' (n+1) ∧ T (n+1) =ᵐ[μ] T' (n+1)) :
    entropyYY μ H T = entropy μ H' T' ∧ energyTBA μ M.a M.g H T = M.energy H' T' ∧
      densityTBA μ H T = dens μ H' T' := by
  refine ⟨tsum_congr (entropy_congr h), ?_, ?_⟩
  · unfold energyTBA energy
    rw [tsum_congr (weighted_congr M.a h)]
  · unfold densityTBA dens
    exact tsum_congr fun j => by rw [mass_congr h j]

theorem comp_T_eq {H T : ℕ → X → ℝ} (C : Comp M.S H T) {z b : ℝ}
    (h : ∀ n, H (n+1) =ᵐ[μ] M.H z b (n+1)) (n : ℕ) (x : X) : T (n+1) x = M.T z b (n+1) x := by
  cases n with
  | zero => rw [C.first, M.T_first, M.cv_congr_ae (h 1)]
  | succ i => rw [C.step, M.T_step, M.cv_congr_ae (h i), M.cv_congr_ae (h (i+2))]

/-- Proposition 4.3 for a kernel table with the two uniform limits. -/
theorem variational (hM : M.Tails) {l T : ℝ → ℝ → ℕ → X → ℝ}
    (hl : ∀ z b, NonlinearTBA μ M.S.s M.g b z (l z b))
    (hT : ∀ z b, LinearTBA μ M.S.s (fun j x => fill (l z b j x)) (T z b)) :
    VariationalStatement μ M.S.s M.a M.g l T := by
  have el : ∀ z b n x, l z b (n+1) x = M.l z b (n+1) x := fun z b n x =>
    (M.solution_eq (hl z b) (hT z b) (by omega) x).1
  have eT : ∀ z b n x, T z b (n+1) x = M.T z b (n+1) x := fun z b n x =>
    (M.solution_eq (hl z b) (hT z b) (by omega) x).2
  have eH : ∀ z b n x, holes (l z b) (T z b) (n+1) x = M.H z b (n+1) x := fun z b n x => by
    rw [holes, el, eT]; rfl
  have eP : ∀ z b, pressureTBA μ M.S.s M.a M.g b (l z b) = M.P z b := fun z b => by
    unfold pressureTBA conv
    rw [← M.S.cv_eq_convolution, ← M.S.cv_eq_convolution, P, eStar]
    congr 2
    ext x
    rw [show l z b 1 x = M.l z b 1 x from el z b 0 x]
    rfl
  have eQ : ∀ z b n, holes (l z b) (T z b) (n+1) =ᵐ[μ] M.H z b (n+1) ∧
      T z b (n+1) =ᵐ[μ] M.T z b (n+1) := fun z b n =>
    ⟨Eventually.of_forall (eH z b n), Eventually.of_forall (eT z b n)⟩
  have hms : ∀ {H H' : ℕ → X → ℝ}, (∀ n, H (n+1) =ᵐ[μ] H' (n+1)) → ms μ H = ms μ H' := fun h => by
    ext n
    cases n with
    | zero => simp [ms]
    | succ n => rw [ms_succ, ms_succ, integral_congr_ae (h n)]
  have hρ : ∀ {H T H' T' : ℕ → X → ℝ},
      (∀ n, H (n+1) =ᵐ[μ] H' (n+1) ∧ T (n+1) =ᵐ[μ] T' (n+1)) → ∀ n,
      (fun x => T (n+1) x - H (n+1) x) =ᵐ[μ] fun x => T' (n+1) x - H' (n+1) x := fun h n => by
    filter_upwards [(h n).1, (h n).2] with x h1 h2
    rw [h1, h2]
  have eh : ∀ z b n, (fun x => Real.log (1 + Real.exp (l z b (n+1) x))) = M.h z b (n+1) :=
    fun z b n => funext fun x => by rw [el]; rfl
  have hrem : ∀ z b {H H' : ℕ → X → ℝ}, (∀ n, H (n+1) =ᵐ[μ] H' (n+1)) →
      remainder μ M.S.s H (l z b) = rem M.S H' (M.h z b) := fun z b H H' h => by
    ext n
    unfold remainder conv rem
    simp only [← M.S.cv_eq_convolution]
    rw [eh z b n, eh z b (n+1)]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [h (n+1)] with x h1
      rw [h1]
    · refine integral_congr_ae ?_
      filter_upwards [h n] with x h1
      rw [h1]
  refine ⟨fun z b => ?_, fun H' T' h => ?_, fun b => ?_, fun H' T' h => ?_, fun H' T' h => ?_,
    fun z b H' T' h n => ?_, fun z b H' T' c h hc => ?_,
    fun z hz b H' T' h => ?_, fun z hz b H' T' h => ?_, fun z b => ?_, fun z hz b D hD => ?_⟩
  · have C := M.equilibrium_comp z b
    have hj : ∀ j, 1 ≤ j → ∃ n, j = n + 1 := fun j hj => ⟨j - 1, by omega⟩
    refine ⟨fun j hj1 => ?_, fun j hj1 => ?_, fun j hj1 => ?_, ⟨1, fun j hj1 => ?_⟩, fun j hj1 => ?_⟩
    · obtain ⟨n, rfl⟩ := hj j hj1
      exact (C.int n).congr (eQ z b n).1.symm
    · obtain ⟨n, rfl⟩ := hj j hj1
      exact Eventually.of_forall fun x => by rw [eH]; exact C.nonneg n x
    · obtain ⟨n, rfl⟩ := hj j hj1
      exact Eventually.of_forall fun x => by rw [eH, eT]; exact C.le n x
    · obtain ⟨n, rfl⟩ := hj j hj1
      rw [integral_congr_ae (eQ z b n).1, ← ms_succ]
      exact C.ms_le_one _
    · exact Eventually.of_forall fun x => (hT z b).eq j hj1 x
  · obtain ⟨H'', T'', C, he⟩ := M.exists_comp h
    obtain ⟨c, hc0, _, hc⟩ := C.exists_limit
    rw [hms fun n => (he n).1]
    refine ⟨fun j => ⟨((C.T_int j).sub (C.int j)).congr (hρ he j).symm, ?_, C.convex j⟩,
      C.ms_antitone, tendsto_mul_step C.convex C.ms_le_one hc, c, hc0, hc, ?_⟩
    · rw [mass_congr he, C.ρ_mass]; ring
    · simp only [mass_congr he]
      exact C.hasSum_mass hc
  · rw [hms fun n => (eQ 0 b n).1]
    exact M.mass_zero b
  · obtain ⟨H'', T'', C, he⟩ := M.exists_comp h
    refine ⟨fun j => ?_, ?_⟩
    · have h1 : Integrable (fun x => (T'' (j+1) x - H'' (j+1) x) * M.a (j+1) x) μ :=
        mul_bm_int ((C.T_int j).sub (C.int j)) (M.a_bm j)
      refine h1.congr ?_
      filter_upwards [hρ he j] with x h2
      rw [← h2, mul_comm]
    · simp only [weighted_congr M.a he]
      unfold conv
      rw [← M.S.cv_eq_convolution, ← M.S.cv_eq_convolution, M.cv_congr_ae (he 0).1]
      exact hasSum_energy C hM
  · obtain ⟨H'', T'', C, he⟩ := M.exists_comp h
    refine ⟨fun j => (entropy_int C j).congr ?_, ?_⟩
    · filter_upwards [(he j).1, (he j).2] with x h1 h2
      rw [h1, h2]
    · simp only [entropy_congr he]
      exact (variational_identity C hM le_rfl 0).1
  · obtain ⟨H'', T'', C, he⟩ := M.exists_comp h
    have e1 : ∀ j, ∫ x, (T' (j+1) x * Real.log (1 + Real.exp (l z b (j+1) x)) -
        H' (j+1) x * l z b (j+1) x) ∂μ =
        ∫ x, (T'' (j+1) x * M.h z b (j+1) x - H'' (j+1) x * M.l z b (j+1) x) ∂μ := fun j => by
      refine integral_congr_ae ?_
      filter_upwards [(he j).1, (he j).2] with x h1 h2
      rw [h1, h2, el]; rfl
    simp only [e1, entropy_congr he]
    refine ⟨Finset.sum_le_sum fun j _ => ?_, ?_⟩
    · have := gap_nonneg C z b j
      rw [gap] at this
      linarith
    · rw [hrem z b fun n => (he n).1, C.green_sum M.s_bm (h := M.h z b) (l := M.l z b)
        (β := 4 * π * b * M.g) (fun n => M.h_bm z b (n+1)) (fun n => M.l_bm z b (n+1))
        (M.l_first z b) (M.l_step z b) n]
      unfold conv
      rw [← M.S.cv_eq_convolution, ← M.S.cv_eq_convolution, M.cv_congr_ae (he 0).1, eh z b 0]
  · obtain ⟨H'', T'', C, he⟩ := M.exists_comp h
    rw [hrem z b fun n => (he n).1]
    rw [hms fun n => (he n).1] at hc
    exact C.rem_limit (h := M.h z b) (d := M.dev z b) (α := fun n => soft (lref z n))
      (θ := |z|) (fun n => M.dev_bm z b (n+1)) (fun n x => by unfold dev; ring) (hM.dev z b) hc
      (tendsto_ref_step z)
  · obtain ⟨H'', T'', C, he⟩ := M.exists_comp h
    obtain ⟨e1, e2, e3⟩ := M.functionals_congr he
    rw [e1, e2, e3, eP]
    exact variational_le C hM hz b
  · obtain ⟨H'', T'', C, he⟩ := M.exists_comp h
    obtain ⟨e1, e2, e3⟩ := M.functionals_congr he
    rw [e1, e2, e3, eP, variational_eq_iff C hM hz b]
    constructor
    · intro h1 j hj
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      refine ⟨((he n).1.trans (h1 n)).trans (eQ z b n).1.symm, (he n).2.trans ?_⟩
      exact Eventually.of_forall fun x => by rw [M.comp_T_eq C h1, eT]
    · intro h1 n
      exact ((he n).1.symm.trans (h1 (n+1) (by omega)).1).trans (eQ z b n).1
  · have h1 := M.hasDerivAt_P hM z b
    rw [(M.functionals_congr (eQ z b)).2.1]
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun b => eP z b)
  · rw [(M.functionals_congr (eQ z b)).2.2]
    exact M.P_field_deriv hM hz b (hD.congr_of_eventuallyEq
      (Eventually.of_forall fun z => (eP z b).symm))

end Model
end Reduction

/-- On the line h_j - h_j⁰ → 0 uniformly, with h_j⁰ = 2 log χ_{j+1}. -/
theorem line_dev_tendsto {z b : ℝ} {l : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ x,
      |Real.log (1 + Real.exp (l j x)) - 2 * Real.log (chi z (j+1))| ≤ ε := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl
  have h1 := (tendsto_inv_row (4 * π * |b| * lineModel.g * (1/π))).eventually (ge_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine eventually_atTop.2 ⟨N + 1, fun j hj x => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hn := hN n (by omega)
  have e : l (n+1) x = lineModel.l z b (n+1) x := lineModel.nonlinear_unique hl (by omega) x
  rw [e, ← soft_lref z (by omega)]
  refine le_trans ?_ hn
  refine (lineModel.abs_dev_le z b n x).trans ((lineModel.abs_l_sub_le z b n x).trans ?_)
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by have := lineModel.g_pos; positivity)
  refine (aLine_le (by positivity) x).trans (le_of_eq ?_)
  rw [div_div]

/-- Proposition 4.3 at Δ = 1, on the line with s(x) = 1/(4 cosh(πx/2)),
a_j(x) = j/[π(x²+j²)] and g = 1. -/
theorem prop_4_3_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => fill (l z b j x)) (T z b)) :
    VariationalStatement volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 l T := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT ⊢
  exact lineModel.variational lineTails hl hT

/-- Proposition 4.3 at Δ > 1, on the circle of length 2π with t = arcosh Δ, g = sinh t,
s the periodization of sech(πx/2t)/(4t) and a_j = sinh(jt)/[2π(cosh jt - cos x)]. -/
theorem prop_4_3_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z
      (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b)) :
    VariationalStatement volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) l T :=
  (circleModel Δ hΔ).variational (circleTails hΔ) hl hT

#print axioms line_dev_tendsto
#print axioms prop_4_3_isotropic
#print axioms prop_4_3_easyAxis
end XXZ.AnnalsGibbs.TBA
end
