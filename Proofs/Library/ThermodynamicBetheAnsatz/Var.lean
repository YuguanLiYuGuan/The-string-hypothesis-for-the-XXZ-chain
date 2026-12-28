import AnnalsGibbs.ClaudeTBAEntropy
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.PSeries

/-!
Proposition 4.3 (prop:varaxis) for a kernel table with the two uniform limits
s*a_n → const and s*(h_n - h_n⁰) → const.  These limits are proved for the line and for
the circle in the next file.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

/-- Equality in the tangent inequality at H = q T. -/
theorem entropy_tangent_eq (T l : ℝ) :
    T * Real.binEntropy ((T - fill l * T) / T) = T * soft l - fill l * T * l := by
  rcases eq_or_ne T 0 with h | h
  · subst h; simp
  · have hv : (T - fill l * T) / T = 1 - fill l := by field_simp
    have e1 : Real.log (1 - fill l) = - soft l := by
      rw [one_sub_fill, Real.log_inv, soft]
    have e2 : Real.log (fill l) = l - soft l := by
      rw [fill, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, soft]
    rw [hv]
    unfold Real.binEntropy
    rw [Real.log_inv, Real.log_inv, sub_sub_cancel, e1, e2]
    ring

theorem hasDerivAt_soft_comp {f : ℝ → ℝ} {f' b : ℝ} (hf : HasDerivAt f f' b) :
    HasDerivAt (fun b => soft (f b)) (fill (f b) * f') b :=
  (hasDerivAt_soft (f b)).comp b hf

/-- The reference rows h⁰_n = 2 log χ_{n+1} grow with slope |z|. -/
theorem tendsto_ref_step (z : ℝ) :
    Tendsto (fun n : ℕ => soft (lref z (n+2)) - soft (lref z (n+1))) atTop (𝓝 |z|) := by
  have e : ∀ n : ℕ, soft (lref z (n+2)) - soft (lref z (n+1)) =
      2 * (Real.log (chi z (n+3)) - Real.log (chi z (n+2))) := fun n => by
    rw [soft_lref z (by omega), soft_lref z (by omega)]; ring
  simp only [e]
  rcases eq_or_ne z 0 with h | h
  · subst h
    simp only [chi_zero_field, abs_zero]
    have h1 : Tendsto (fun n : ℕ => 1 + 1 / ((n:ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    have h2 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul 2
    rw [Real.log_one, mul_zero] at h2
    refine (h2.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    simp only [Function.comp]
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 2
    push_cast
    field_simp
    ring
  · set y := |z| / 2 with hy
    have hy0 : 0 < y := by have := abs_pos.2 h; positivity
    set r := Real.exp (-(2*y)) with hr
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hs : ∀ D : ℕ, 1 ≤ D → Real.log (chi z D) =
        D * y + Real.log (1 - r ^ D) - Real.log 2 - Real.log (Real.sinh y) := by
      intro D hD
      have hp : 0 < 1 - r ^ D := by
        have : r ^ D < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
        linarith
      have e1 : chi z D = Real.exp (D * y) * (1 - r ^ D) / 2 / Real.sinh y := by
        rw [← chi_abs]
        unfold chi
        rw [ite_eq_right (abs_pos.2 h).ne', ← hy]
        congr 1
        rw [show (D:ℝ) * |z| / 2 = D * y by rw [hy]; ring, Real.sinh_eq, hr, ← Real.exp_nat_mul,
          mul_sub, mul_one, ← Real.exp_add]
        congr 3
        ring
      have hsy : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy0
      rw [e1, Real.log_div (by positivity) hsy.ne', Real.log_div (by positivity) (by norm_num),
        Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]
    have hlim : Tendsto (fun D : ℕ => Real.log (1 - r ^ D)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun D : ℕ => 1 - r ^ D) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
      rw [sub_zero] at h1
      have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rwa [Real.log_one] at this
    have h3 := (((tendsto_const_nhds (x := y)).add (hlim.comp (tendsto_add_atTop_nat 3))).sub
      (hlim.comp (tendsto_add_atTop_nat 2))).const_mul 2
    have e4 : 2 * (y + 0 - 0) = |z| := by rw [hy]; ring
    rw [e4] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp]
    rw [hs (n+3) (by omega), hs (n+2) (by omega)]
    push_cast
    ring

namespace Model
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (M : Model X μ)

/-- The deviation d_n = h_n - h_n⁰. -/
def dev (z b : ℝ) (n : ℕ) (x : X) : ℝ := M.h z b n x - soft (lref z n)

theorem dev_bm (z b : ℝ) (n : ℕ) : BM (M.dev z b n) := (M.h_bm z b n).sub (BM.const _)

/-- The two uniform limits used in the proof of Proposition 4.3. -/
structure Tails : Prop where
  a : Tail M.S M.a
  dev : ∀ z b, Tail M.S (M.dev z b)

/-- e_* = 4π g (s*a_1)(0). -/
def eStar : ℝ := 4 * π * M.g * M.S.cv (M.a 1) 0

/-- P(b,z) = (s*h_1)(0) - b e_*, (4.8). -/
def P (z b : ℝ) : ℝ := M.S.cv (M.h z b 1) 0 - b * M.eStar

/-- The Yang--Yang entropy Σ_j ∫ T_j H₂(ρ_j/T_j). -/
def entropy (μ : Measure X) (H T : ℕ → X → ℝ) : ℝ :=
  ∑' j : ℕ, ∫ x, T (j+1) x * Real.binEntropy ((T (j+1) x - H (j+1) x) / T (j+1) x) ∂μ

/-- e' = 4π g Σ_j ∫ a_j ρ_j. -/
def energy (H T : ℕ → X → ℝ) : ℝ :=
  4 * π * M.g * ∑' j : ℕ, ∫ x, M.a (j+1) x * (T (j+1) x - H (j+1) x) ∂μ

/-- ν' = Σ_j j ∫ ρ_j. -/
def dens (μ : Measure X) (H T : ℕ → X → ℝ) : ℝ :=
  ∑' j : ℕ, ((j:ℝ)+1) * ∫ x, (T (j+1) x - H (j+1) x) ∂μ

/-- The loss in the tangent inequality in row j+1. -/
def gap (z b : ℝ) (H T : ℕ → X → ℝ) (j : ℕ) : ℝ :=
  ∫ x, (T (j+1) x * M.h z b (j+1) x - H (j+1) x * M.l z b (j+1) x) ∂μ -
    ∫ x, T (j+1) x * Real.binEntropy ((T (j+1) x - H (j+1) x) / T (j+1) x) ∂μ

section Competitor
variable {M} {H T : ℕ → X → ℝ} (C : Comp M.S H T)

include C in
theorem dens_eq {c : ℝ} (hc : Tendsto (ms μ H) atTop (𝓝 c)) :
    dens μ H T = (1 - c) / 2 := (C.hasSum_mass hc).tsum_eq

include C in
/-- Σ_j ∫ a_j ρ_j = (s*a_1)(0) - (s*H_1)(0). -/
theorem hasSum_energy (hM : M.Tails) :
    HasSum (fun j : ℕ => ∫ x, M.a (j+1) x * (T (j+1) x - H (j+1) x) ∂μ)
      (M.S.cv (M.a 1) 0 - M.S.cv (H 1) 0) := by
  obtain ⟨c, _, _, hc⟩ := C.exists_limit
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j => integral_nonneg fun x =>
    mul_nonneg (M.a_pos j x).le (sub_nonneg.2 (C.le j x))) _).2 ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := C.rem_limit (h := M.a) (d := M.a) (α := fun _ => 0) (θ := 0) M.a_bm (by simp)
    hM.a hc (by simp)
  have h2 := h1.const_add (M.S.cv (M.a 1) 0 - 1 * M.S.cv (H 1) 0)
  have e : ∀ n, ∑ j ∈ Finset.range (n+1), ∫ x, M.a (j+1) x * (T (j+1) x - H (j+1) x) ∂μ =
      M.S.cv (M.a 1) 0 - 1 * M.S.cv (H 1) 0 + rem M.S H M.a n := by
    intro n
    rw [← C.green_sum M.s_bm (h := M.a) (l := M.a) (β := 1) M.a_bm M.a_bm
      (fun x => by rw [one_mul]; exact M.first x) M.step n]
    refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
  simp only [e]
  simpa using h2

include C in
theorem energy_eq (hM : M.Tails) :
    M.energy H T = M.eStar - 4 * π * M.g * M.S.cv (H 1) 0 := by
  rw [energy, (hasSum_energy C hM).tsum_eq, eStar]; ring

include C in
theorem entropy_int (n : ℕ) : Integrable (fun x => T (n+1) x *
    Real.binEntropy ((T (n+1) x - H (n+1) x) / T (n+1) x)) μ := by
  refine (C.T_int n).mul_bdd (c := Real.log 2) ?_ (Eventually.of_forall fun x => ?_)
  · have h1 := (C.T_bm M.s_bm n).meas
    exact (Real.binEntropy_continuous.measurable.comp
      ((h1.sub (C.meas n)).div h1)).aestronglyMeasurable
  · have h0 := C.nonneg n x
    have h1 := C.le n x
    have h2 := C.T_nonneg n x
    rw [Real.norm_of_nonneg (Real.binEntropy_nonneg (div_nonneg (by linarith) h2)
      (div_le_one_of_le₀ (by linarith) h2))]
    exact Real.binEntropy_le_log_two

include C in
theorem linear_int (z b : ℝ) (n : ℕ) : Integrable (fun x => T (n+1) x * M.h z b (n+1) x -
    H (n+1) x * M.l z b (n+1) x) μ :=
  (mul_bm_int (C.T_int n) (M.h_bm z b (n+1))).sub (mul_bm_int (C.int n) (M.l_bm z b (n+1)))

include C in
theorem entropy_nonneg (n : ℕ) : 0 ≤ ∫ x, T (n+1) x *
    Real.binEntropy ((T (n+1) x - H (n+1) x) / T (n+1) x) ∂μ := by
  refine integral_nonneg fun x => ?_
  have h0 := C.nonneg n x
  have h1 := C.le n x
  have h2 := C.T_nonneg n x
  exact mul_nonneg h2 (Real.binEntropy_nonneg (div_nonneg (by linarith) h2)
    (div_le_one_of_le₀ (by linarith) h2))

include C in
theorem gap_nonneg (z b : ℝ) (n : ℕ) : 0 ≤ M.gap z b H T n :=
  sub_nonneg.2 (integral_mono (entropy_int C n) (linear_int C z b n) fun x =>
    (entropy_tangent (M.l z b (n+1) x) (C.nonneg n x) (C.le n x)).1)

include C in
/-- The sum of the tangents, with the limit of R_n. -/
theorem hasSum_linear (hM : M.Tails) (z b : ℝ) {c : ℝ} (hc : Tendsto (ms μ H) atTop (𝓝 c)) :
    HasSum (fun j : ℕ => ∫ x, (T (j+1) x * M.h z b (j+1) x - H (j+1) x * M.l z b (j+1) x) ∂μ)
      (M.S.cv (M.h z b 1) 0 - 4 * π * b * M.g * M.S.cv (H 1) 0 - |z| * c / 2) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j => ?_) _).2 ?_
  · have := gap_nonneg C z b j
    rw [gap] at this
    linarith [entropy_nonneg C j]
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := C.rem_limit (h := M.h z b) (d := M.dev z b) (α := fun n => soft (lref z n))
    (θ := |z|) (fun n => M.dev_bm z b (n+1)) (fun n x => by unfold dev; ring) (hM.dev z b) hc
    (tendsto_ref_step z)
  have h2 := h1.const_add (M.S.cv (M.h z b 1) 0 - 4 * π * b * M.g * M.S.cv (H 1) 0)
  have e := fun n => C.green_sum M.s_bm (h := M.h z b) (l := M.l z b) (β := 4 * π * b * M.g)
    (fun n => M.h_bm z b (n+1)) (fun n => M.l_bm z b (n+1)) (M.l_first z b) (M.l_step z b) n
  simp only [e]
  rwa [← sub_eq_add_neg] at h2

include C in
/-- The entropy is finite, and S' - b e' + z (ν' - 1/2) is P minus the total loss. -/
theorem variational_identity (hM : M.Tails) {z : ℝ} (hz : z ≤ 0) (b : ℝ) :
    Summable (fun j : ℕ => ∫ x, T (j+1) x *
      Real.binEntropy ((T (j+1) x - H (j+1) x) / T (j+1) x) ∂μ) ∧
    Summable (M.gap z b H T) ∧
    entropy μ H T - b * M.energy H T + z * (dens μ H T - 1/2) =
      M.P z b - ∑' j, M.gap z b H T j := by
  obtain ⟨c, _, _, hc⟩ := C.exists_limit
  have hL := hasSum_linear C hM z b hc
  have hle : ∀ j : ℕ, ∫ x, T (j+1) x *
      Real.binEntropy ((T (j+1) x - H (j+1) x) / T (j+1) x) ∂μ ≤
      ∫ x, (T (j+1) x * M.h z b (j+1) x - H (j+1) x * M.l z b (j+1) x) ∂μ := fun j => by
    have := gap_nonneg C z b j
    rw [gap] at this
    linarith
  have hS : Summable (fun j : ℕ => ∫ x, T (j+1) x *
      Real.binEntropy ((T (j+1) x - H (j+1) x) / T (j+1) x) ∂μ) :=
    Summable.of_nonneg_of_le (entropy_nonneg C) hle hL.summable
  have hG : Summable (M.gap z b H T) := hL.summable.sub hS
  refine ⟨hS, hG, ?_⟩
  have e1 : ∑' j, M.gap z b H T j = (M.S.cv (M.h z b 1) 0 - 4 * π * b * M.g * M.S.cv (H 1) 0 -
      |z| * c / 2) - entropy μ H T := by
    rw [← hL.tsum_eq, entropy, ← hL.summable.tsum_sub hS]
    rfl
  rw [e1, energy_eq C hM, dens_eq C hc, P, abs_of_nonpos hz]
  ring

include C in
/-- (4.9). -/
theorem variational_le (hM : M.Tails) {z : ℝ} (hz : z ≤ 0) (b : ℝ) :
    entropy μ H T - b * M.energy H T + z * (dens μ H T - 1/2) ≤ M.P z b := by
  rw [(variational_identity C hM hz b).2.2]
  have h : 0 ≤ ∑' j, M.gap z b H T j := tsum_nonneg (gap_nonneg C z b)
  linarith

end Competitor

/-! ### The equality case -/

theorem cv_congr_ae {f f' : X → ℝ} (h : f =ᵐ[μ] f') (x : X) : M.S.cv f x = M.S.cv f' x := by
  rw [M.S.cv_swap, M.S.cv_swap]
  exact integral_congr_ae (h.mono fun y hy => by simp only [hy])

/-- The equilibrium densities are competitors. -/
theorem equilibrium_comp (z b : ℝ) : Comp M.S (M.H z b) (M.T z b) where
  meas n := (M.H_cont z b (n+1)).measurable
  nonneg n x := (M.H_pos z b n x).le
  le n x := (M.H_lt z b n x).le
  int n := (M.a_int n).mono' (M.H_cont z b (n+1)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (M.H_pos z b n x).le]
      exact (M.H_lt z b n x).le.trans (M.T_le z b n x))
  mass := ⟨1, fun n => by
    rw [← M.a_mass n]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => (M.H_pos z b n x).le)
      (M.a_int n) (Eventually.of_forall fun x => (M.H_lt z b n x).le.trans (M.T_le z b n x))⟩
  first := M.T_first z b
  step := M.T_step z b

variable {M} in
theorem comp_eq_of_fill {H T : ℕ → X → ℝ} (C : Comp M.S H T) {z b : ℝ}
    (h : ∀ n, ∀ᵐ x ∂μ, H (n+1) x = M.q z b (n+1) x * T (n+1) x) (n : ℕ) (x : X) :
    T (n+1) x = M.T z b (n+1) x := by
  obtain ⟨B, hB0, hB⟩ := C.bound M.s_bm
  have hq : ∀ i, BM fun y => M.q z b (i+1) y * T (i+1) y := fun i =>
    (M.q_bm z b (i+1)).mul (C.T_bm M.s_bm i)
  have hL : LinearTBA μ M.S.s (M.q z b) T := by
    refine ⟨fun j hj => ?_, ⟨B, fun j hj x => ?_⟩, fun j hj x => ?_⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      exact (C.T_bm M.s_bm i).meas
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [abs_of_nonneg (C.T_nonneg i x)]; exact hB i x
    · match j, hj with
      | 1, _ =>
        rw [KOp_one, C.first, M.cv_congr_ae (h 1)]
        simp [src]
      | i+2, _ =>
        rw [KOp_succ M.S i (hq i) (hq (i+2)), C.step, M.cv_congr_ae (h i), M.cv_congr_ae (h (i+2))]
        simp [src]
  exact M.linear_unique hL (by omega) x

variable {M} in
/-- Equality in (4.9) holds precisely at equilibrium. -/
theorem variational_eq_iff {H T : ℕ → X → ℝ} (C : Comp M.S H T) (hM : M.Tails) {z : ℝ}
    (hz : z ≤ 0) (b : ℝ) :
    entropy μ H T - b * M.energy H T + z * (dens μ H T - 1/2) = M.P z b ↔
      ∀ n, H (n+1) =ᵐ[μ] M.H z b (n+1) := by
  obtain ⟨_, hG, e⟩ := variational_identity C hM hz b
  rw [e, sub_eq_self]
  have h0 : ∑' j, M.gap z b H T j = 0 ↔ ∀ n, M.gap z b H T n = 0 := by
    constructor
    · intro h n
      have h1 := hG.hasSum
      rw [h] at h1
      exact congrFun ((hasSum_zero_iff_of_nonneg (gap_nonneg C z b)).1 h1) n
    · intro h
      simp [h]
  have h1 : ∀ n, M.gap z b H T n = 0 ↔
      ∀ᵐ x ∂μ, H (n+1) x = M.q z b (n+1) x * T (n+1) x := by
    intro n
    have hnn : 0 ≤ fun x => T (n+1) x * M.h z b (n+1) x - H (n+1) x * M.l z b (n+1) x -
        T (n+1) x * Real.binEntropy ((T (n+1) x - H (n+1) x) / T (n+1) x) := fun x =>
      sub_nonneg.2 (entropy_tangent (M.l z b (n+1) x) (C.nonneg n x) (C.le n x)).1
    rw [gap, ← integral_sub (linear_int C z b n) (entropy_int C n),
      integral_eq_zero_iff_of_nonneg hnn ((linear_int C z b n).sub (entropy_int C n))]
    constructor
    · intro h
      filter_upwards [h] with x hx
      exact (entropy_tangent (M.l z b (n+1) x) (C.nonneg n x) (C.le n x)).2
        (sub_eq_zero.1 hx).symm
    · intro h
      filter_upwards [h] with x hx
      have := entropy_tangent_eq (T (n+1) x) (M.l z b (n+1) x)
      change H (n+1) x = fill (M.l z b (n+1) x) * T (n+1) x at hx
      rw [← hx] at this
      exact sub_eq_zero.2 this.symm
  rw [h0]
  simp only [h1]
  constructor
  · intro h n
    filter_upwards [h n] with x hx
    rw [hx, comp_eq_of_fill C h n x]
    rfl
  · intro h n
    have hT : ∀ i x, T (i+1) x = M.T z b (i+1) x := by
      intro i x
      cases i with
      | zero => rw [C.first, M.T_first, M.cv_congr_ae (h 1)]
      | succ i => rw [C.step, M.T_step, M.cv_congr_ae (h i), M.cv_congr_ae (h (i+2))]
    filter_upwards [h n] with x hx
    rw [hx, hT]
    rfl

/-! ### The equilibrium: c = 0 at zero field, and the derivatives of P -/

theorem l_le_ref (z b : ℝ) : ∃ K, ∀ n x, M.l z b (n+1) x ≤ lref z (n+1) + K := by
  obtain ⟨N, hN⟩ := M.a_bdd
  refine ⟨4 * π * |b| * M.g * N, fun n x => ?_⟩
  have h1 := (abs_le.1 (M.abs_l_sub_le z b n x)).2
  have h2 : 4 * π * |b| * M.g * M.a (n+1) x ≤ 4 * π * |b| * M.g * N :=
    mul_le_mul_of_nonneg_left (hN n x) (by have := M.g_pos; positivity)
  linarith

/-- At equilibrium with z = 0 no mass is left at infinite length. -/
theorem mass_zero (b : ℝ) : Tendsto (ms μ (M.H 0 b)) atTop (𝓝 0) := by
  have C := M.equilibrium_comp 0 b
  obtain ⟨c, hc0, _, hc⟩ := C.exists_limit
  rcases hc0.eq_or_lt with h | hcp
  · rwa [← h] at hc
  exfalso
  obtain ⟨K, hK⟩ := M.l_le_ref 0 b
  set A := 1 + Real.exp K with hA
  have hA0 : 0 < A := by positivity
  have hθ : ∀ (n : ℕ) x, (A * ((n:ℝ)+2) ^ 2)⁻¹ ≤ 1 - M.q 0 b (n+1) x := by
    intro n x
    change _ ≤ 1 - fill (M.l 0 b (n+1) x)
    rw [one_sub_fill]
    refine inv_anti₀ (by positivity) ?_
    have h1 : Real.exp (M.l 0 b (n+1) x) ≤ ((n:ℝ)+1) * ((n:ℝ)+3) * Real.exp K := by
      refine (Real.exp_le_exp.2 (hK n x)).trans (le_of_eq ?_)
      rw [Real.exp_add, lref, chi_zero_field, chi_zero_field, Real.exp_log (by positivity)]
      push_cast; ring
    have h2 := Real.exp_pos K
    have h3 : (0:ℝ) ≤ n := n.cast_nonneg
    rw [hA]
    nlinarith [mul_nonneg h3 h2.le]
  have hρ : ∀ n : ℕ, c / (4 * A) * (1 / ((n+1 : ℕ):ℝ)) ≤
      ((n:ℝ)+1) * ∫ x, (M.T 0 b (n+1) x - M.H 0 b (n+1) x) ∂μ := by
    intro n
    have h1 : (A * ((n:ℝ)+2) ^ 2)⁻¹ * c ≤ ∫ x, (M.T 0 b (n+1) x - M.H 0 b (n+1) x) ∂μ := by
      have h2 : c ≤ ∫ x, M.H 0 b (n+1) x ∂μ := by
        rw [← ms_succ]
        exact C.ms_antitone.le_of_tendsto hc _
      calc _ ≤ (A * ((n:ℝ)+2) ^ 2)⁻¹ * ∫ x, M.H 0 b (n+1) x ∂μ := by gcongr
        _ = ∫ x, (A * ((n:ℝ)+2) ^ 2)⁻¹ * M.H 0 b (n+1) x ∂μ := (integral_const_mul _ _).symm
        _ ≤ _ := by
            refine integral_mono ((C.int n).const_mul _) ((C.T_int n).sub (C.int n)) fun x => ?_
            have h3 := hθ n x
            have h4 := M.T_pos 0 b n x
            have h5 := M.H_lt 0 b n x
            have h6 : M.T 0 b (n+1) x - M.H 0 b (n+1) x =
                (1 - M.q 0 b (n+1) x) * M.T 0 b (n+1) x := by unfold H; ring
            simp only
            rw [h6]
            refine mul_le_mul h3 h5.le (M.H_pos 0 b n x).le ?_
            linarith [M.q_lt_one 0 b (n+1) x]
    have h3 : (0:ℝ) ≤ n := n.cast_nonneg
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    push_cast
    rw [← div_eq_inv_mul, div_mul_div_comm, mul_one, ← mul_div_assoc, div_le_div_iff₀
      (by positivity) (by positivity)]
    have h4 : 0 ≤ c * A := by positivity
    nlinarith [mul_nonneg h4 h3, mul_nonneg (mul_nonneg h4 h3) h3]
  have hs : Summable fun n : ℕ => c / (4 * A) * (1 / ((n+1 : ℕ):ℝ)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hρ (C.hasSum_mass hc).summable
  have hs2 : Summable fun n : ℕ => 1 / ((n+1 : ℕ):ℝ) :=
    (summable_mul_left_iff (by positivity : c / (4 * A) ≠ 0)).1 hs
  exact Real.not_summable_one_div_natCast
    ((_root_.summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)) 1).1 hs2)

/-- The equilibrium value of ν = Σ_j j ∫ρ_j. -/
def nu (z b : ℝ) : ℝ := dens μ (M.H z b) (M.T z b)

/-- The equilibrium energy e = 4πg Σ_j ∫a_jρ_j. -/
def en (z b : ℝ) : ℝ := M.energy (M.H z b) (M.T z b)

/-- ν = 1/2 at zero field. -/
theorem nu_zero (b : ℝ) : M.nu 0 b = 1 / 2 := by
  rw [nu, dens_eq (M.equilibrium_comp 0 b) (M.mass_zero b)]
  norm_num

/-- P = S - b e + z(ν - 1/2) at equilibrium. -/
theorem P_eq (hM : M.Tails) {z : ℝ} (hz : z ≤ 0) (b : ℝ) :
    entropy μ (M.H z b) (M.T z b) - b * M.en z b + z * (M.nu z b - 1/2) = M.P z b :=
  (variational_eq_iff (M.equilibrium_comp z b) hM hz b).2 fun _ => EventuallyEq.rfl

theorem hasDerivAt_cv_h (z b : ℝ) :
    HasDerivAt (fun b => M.S.cv (M.h z b 1) 0) (4 * π * M.g * M.S.cv (M.H z b 1) 0) b := by
  obtain ⟨N, hN⟩ := M.a_bdd
  have hg := M.g_pos
  have hH : ∀ b x, M.H z b 1 x ≤ N := fun b x =>
    (M.H_lt z b 0 x).le.trans ((M.T_le z b 0 x).trans (hN 0 x))
  have hd : ∀ (b : ℝ) (y : X), HasDerivAt (fun b => M.h z b 1 (0 - y))
      (4 * π * M.g * M.H z b 1 (0 - y)) b := by
    intro b y
    refine (hasDerivAt_soft_comp (M.hasDerivAt_l z b 1 (0 - y))).congr_deriv ?_
    change fill (M.l z b 1 (0 - y)) * (4 * π * M.g * M.T z b 1 (0 - y)) =
      4 * π * M.g * (fill (M.l z b 1 (0 - y)) * M.T z b 1 (0 - y))
    ring
  have hm : ∀ b, BM fun y => M.h z b 1 (0 - y) := fun b => HalfKernel.bm_sub_left (M.h_bm z b 1) 0
  have hm' : ∀ b, BM fun y => 4 * π * M.g * M.H z b 1 (0 - y) := fun b =>
    (BM.const _).mul (HalfKernel.bm_sub_left (M.H_bm z b 1) 0)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := M.S.ν)
    (F := fun b y => M.h z b 1 (0 - y)) (F' := fun b y => 4 * π * M.g * M.H z b 1 (0 - y))
    (bound := fun _ => 4 * π * M.g * N) (x₀ := b) (s := univ) univ_mem
    (Eventually.of_forall fun b => (hm b).meas.aestronglyMeasurable) ((hm b).integrable _)
    (hm' b).meas.aestronglyMeasurable
    (Eventually.of_forall fun y b _ => by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (M.H_pos z b 0 _).le)]
      exact mul_le_mul_of_nonneg_left (hH b _) (by positivity))
    (integrable_const _) (Eventually.of_forall fun y b _ => hd b y)).2
  rwa [integral_const_mul] at h

/-- e = -P_b. -/
theorem hasDerivAt_P (hM : M.Tails) (z b : ℝ) : HasDerivAt (M.P z) (-M.en z b) b := by
  have h := (M.hasDerivAt_cv_h z b).sub ((hasDerivAt_id b).mul_const M.eStar)
  refine h.congr_deriv ?_
  rw [en, energy_eq (M.equilibrium_comp z b) hM]
  ring

theorem l_neg_field (z b : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : X) : M.l (-z) b j x = M.l z b j x := by
  refine M.nonlinear_unique ?_ hj x
  have h := M.nonlinear (-z) b
  refine ⟨h.meas, ?_, h.eq⟩
  obtain ⟨C, hC⟩ := h.bdd
  exact ⟨C, fun j hj x => by simpa only [chi_neg] using hC j hj x⟩

/-- P is even in the field. -/
theorem P_neg_field (z b : ℝ) : M.P (-z) b = M.P z b := by
  have h : M.h (-z) b 1 = M.h z b 1 := funext fun x => by
    unfold h; rw [M.l_neg_field z b le_rfl]
  rw [P, P, h]

/-- ν - 1/2 = P_z for z ≤ 0 wherever P_z exists. -/
theorem P_field_deriv (hM : M.Tails) {z : ℝ} (hz : z ≤ 0) (b : ℝ) {D : ℝ}
    (hD : HasDerivAt (fun z => M.P z b) D z) : M.nu z b - 1/2 = D := by
  rcases hz.eq_or_lt with h | h
  · subst h
    have h1 : HasDerivAt (fun z => M.P (-z) b) (-D) 0 := by
      have h0 := HasDerivAt.comp (0:ℝ) (h₂ := fun z => M.P z b) (h := fun z : ℝ => -z)
        (h₂' := D) (h' := -1) (by simpa using hD) (hasDerivAt_neg 0)
      rw [mul_neg_one] at h0
      exact h0
    have h2 : (fun z => M.P (-z) b) = fun z => M.P z b := funext fun z => M.P_neg_field z b
    rw [h2] at h1
    have h3 := h1.unique hD
    rw [M.nu_zero]
    linarith
  · set φ : ℝ → ℝ := fun w => M.P w b - (entropy μ (M.H z b) (M.T z b) - b * M.en z b +
      w * (M.nu z b - 1/2)) with hφ
    have hmin : IsLocalMin φ z := by
      filter_upwards [Iio_mem_nhds h] with w hw
      have h1 : φ z = 0 := by
        simp only [hφ]
        rw [M.P_eq hM h.le b, sub_self]
      have h2 := variational_le (M.equilibrium_comp z b) hM (le_of_lt hw) b
      rw [h1]
      exact sub_nonneg.2 h2
    have hd : HasDerivAt φ (D - (0 + 1 * (M.nu z b - 1/2))) z :=
      hD.sub ((hasDerivAt_const z _).add ((hasDerivAt_id z).mul_const _))
    have h3 := hmin.hasDerivAt_eq_zero hd
    linarith

#print axioms variational_eq_iff
#print axioms P_field_deriv
#print axioms hasDerivAt_P
end Model
end XXZ.AnnalsGibbs.TBA
end
