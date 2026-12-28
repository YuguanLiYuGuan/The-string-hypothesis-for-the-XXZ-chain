import AnnalsGibbs.ClaudeTBALinear
import AnnalsGibbs.ClaudeTBAChi
import AnnalsGibbs.ClaudeTBACircle

/-!
Lemma 4.1 (lem:halfline) for Δ = 1 on the line and Δ > 1 on the circle.

The equations are stated with Mathlib's convolution and with the kernels
written out in the paper.  The abstract solution on ℕ × X is transferred to
them, and strict positivity is propagated from the first row.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA

section Equations
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]

/-- (K h)_j = s * (h_{j-1} + h_{j+1}) with h_0 = 0. -/
def KOp (μ : Measure X) (s : X → ℝ) (h : ℕ → X → ℝ) (j : ℕ) (x : X) : ℝ :=
  convolution s (fun y => (if j = 1 then 0 else h (j-1) y) + h (j+1) y)
    (ContinuousLinearMap.mul ℝ ℝ) μ x

/-- The source e₁ s. -/
def src (s : X → ℝ) (j : ℕ) (x : X) : ℝ := if j = 1 then s x else 0

/-- Equation (4.2), l = 4π b g e₁ s + K h with h_j = log(1 + exp l_j), and the
condition (4.4) that l_j - log(χ_j χ_{j+2}) is bounded in j and x. -/
structure NonlinearTBA (μ : Measure X) (s : X → ℝ) (g b z : ℝ) (l : ℕ → X → ℝ) : Prop where
  meas : ∀ j, 1 ≤ j → Measurable (l j)
  bdd : ∃ C, ∀ j, 1 ≤ j → ∀ x, |l j x - Real.log (chi z j * chi z (j+2))| ≤ C
  eq : ∀ j, 1 ≤ j → ∀ x,
    l j x = 4 * π * b * g * src s j x + KOp μ s (fun i y => Real.log (1 + Real.exp (l i y))) j x

/-- Equation (4.3), T = e₁ s + K (q T), in the bounded functions. -/
structure LinearTBA (μ : Measure X) (s : X → ℝ) (q T : ℕ → X → ℝ) : Prop where
  meas : ∀ j, 1 ≤ j → Measurable (T j)
  bdd : ∃ C, ∀ j, 1 ≤ j → ∀ x, |T j x| ≤ C
  eq : ∀ j, 1 ≤ j → ∀ x, T j x = src s j x + KOp μ s (fun i y => q i y * T i y) j x

/-- Only the rows i ≥ 1 enter. -/
theorem KOp_congr {μ : Measure X} {s : X → ℝ} {h h' : ℕ → X → ℝ}
    (hh : ∀ i, 1 ≤ i → ∀ y, h i y = h' i y) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    KOp μ s h j x = KOp μ s h' j x := by
  unfold KOp
  congr 1
  funext y
  rw [hh (j+1) (by omega)]
  split_ifs with h1
  · rfl
  · rw [hh (j-1) (by omega)]

/-- q = ∂h/∂l. -/
theorem fill_eq_deriv (x : ℝ) : fill x = deriv (fun l => Real.log (1 + Real.exp l)) x :=
  (hasDerivAt_soft x).deriv.symm

end Equations

section Walk
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- The kernel on ℕ × X is the operator K of the paper. -/
theorem HalfKernel.integral_walk (S : HalfKernel X μ) {F : ℕ × X → ℝ} (hF : Measurable F)
    (hb : ∀ n, BM fun y => F (n+1, y)) (n : ℕ) (x : X) :
    ∫ p, F p ∂S.walk (n+1, x) = KOp μ S.s (fun i y => F (i, y)) (n+1) x := by
  unfold KOp
  rw [← S.cv_eq_convolution]
  match n with
  | 0 =>
    rw [S.integral_walk_one hF]
    simp
  | n + 1 =>
    rw [S.integral_walk_succ hF n x (S.integrable_hop hF (hb n) x) (S.integrable_hop hF (hb (n+2)) x),
      ← S.cv_add (hb n) (hb (n+2))]
    simp

theorem KOp_one (S : HalfKernel X μ) (h : ℕ → X → ℝ) (x : X) :
    KOp μ S.s h 1 x = S.cv (h 2) x := by
  unfold KOp
  rw [← S.cv_eq_convolution]
  simp

theorem KOp_succ (S : HalfKernel X μ) {h : ℕ → X → ℝ} (n : ℕ) (h1 : BM (h (n+1)))
    (h3 : BM (h (n+3))) (x : X) :
    KOp μ S.s h (n+2) x = S.cv (h (n+1)) x + S.cv (h (n+3)) x := by
  unfold KOp
  rw [← S.cv_eq_convolution, ← S.cv_add h1 h3]
  simp

theorem measurable_rows {F : ℕ × X → ℝ} (h : ∀ n, Measurable fun y => F (n, y)) : Measurable F :=
  measurable_from_prod_countable_right h

end Walk

/-- The kernels of Section 4.1 on one rapidity space: s, the a_j with j ≥ 1 and
(I - K) a = e₁ s, and the constant g. -/
structure Model (X : Type*) [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) where
  S : HalfKernel X μ
  a : ℕ → X → ℝ
  g : ℝ
  g_pos : 0 < g
  a_cont : ∀ n, Continuous (a (n+1))
  a_pos : ∀ n x, 0 < a (n+1) x
  a_even : ∀ n x, a n (-x) = a n x
  a_int : ∀ n, Integrable (a (n+1)) μ
  a_mass : ∀ n, ∫ x, a (n+1) x ∂μ = 1
  a_bdd : ∃ M, ∀ n x, a (n+1) x ≤ M
  first : ∀ x, a 1 x = S.s x + S.cv (a 2) x
  step : ∀ n x, a (n+2) x = S.cv (a (n+1)) x + S.cv (a (n+3)) x

namespace Model
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (M : Model X μ)

theorem s_bm : BM M.S.s := by
  obtain ⟨N, hN⟩ := M.a_bdd
  refine ⟨M.S.cont.measurable, N, fun x => ?_⟩
  rw [Real.norm_of_nonneg (M.S.pos x).le]
  have h := M.first x
  have h2 := M.S.cv_nonneg (fun y => (M.a_pos 1 y).le) x
  linarith [hN 0 x]

/-- The rows of a, with zero in the absorbing row. -/
def aΩ (p : ℕ × X) : ℝ := if p.1 = 0 then 0 else M.a p.1 p.2
/-- The source on ℕ × X. -/
def σΩ (p : ℕ × X) : ℝ := src M.S.s p.1 p.2
/-- The reference solution on ℕ × X. -/
def lΩ (z : ℝ) (p : ℕ × X) : ℝ := if p.1 = 0 then 0 else lref z p.1

theorem aΩ_succ (n : ℕ) (x : X) : M.aΩ (n+1, x) = M.a (n+1) x := by simp [aΩ]
theorem σΩ_one (x : X) : M.σΩ (1, x) = M.S.s x := by simp [σΩ, src]
theorem σΩ_succ (n : ℕ) (x : X) : M.σΩ (n+2, x) = 0 := by simp [σΩ, src]
theorem σΩ_zero (x : X) : M.σΩ (0, x) = 0 := by simp [σΩ, src]
theorem lΩ_succ (z : ℝ) (n : ℕ) (x : X) : lΩ (X := X) z (n+1, x) = lref z (n+1) := by simp [lΩ]

theorem aΩ_bm : BM M.aΩ := by
  obtain ⟨N, hN⟩ := M.a_bdd
  refine ⟨measurable_rows fun n => ?_, max N 0, ?_⟩
  · cases n with
    | zero => simpa [aΩ] using measurable_const
    | succ n => simpa only [aΩ_succ] using (M.a_cont n).measurable
  · rintro ⟨n, x⟩
    cases n with
    | zero => simp [aΩ]
    | succ n =>
      rw [aΩ_succ, Real.norm_of_nonneg (M.a_pos n x).le]
      exact (hN n x).trans (le_max_left _ _)

theorem a_bm (n : ℕ) : BM (M.a (n+1)) := by
  have h := HalfKernel.bm_row M.aΩ_bm (n+1)
  simpa only [aΩ_succ] using h

theorem σΩ_bm : BM M.σΩ := by
  obtain ⟨N, hN0, hN⟩ := M.s_bm.exists_nonneg
  refine ⟨measurable_rows fun n => ?_, N, ?_⟩
  · change Measurable fun y => if n = 1 then M.S.s y else 0
    split_ifs
    · exact M.S.cont.measurable
    · exact measurable_const
  · rintro ⟨n, x⟩
    unfold σΩ src
    split_ifs
    · exact hN x
    · simpa using hN0

/-- The table of Section 4.1 at field z. -/
def table (z : ℝ) : Table (ℕ × X) where
  κ := M.S.walk
  sub := inferInstance
  absorbs := M.S.walk_absorbs
  feller := fun f hf => M.S.walk_feller hf
  σ := M.σΩ
  a := M.aΩ
  l0 := lΩ z
  hσ := M.σΩ_bm
  σ_nonneg := by
    rintro ⟨n, x⟩
    unfold σΩ src
    split_ifs
    · exact (M.S.pos x).le
    · exact le_rfl
  σ_cont := by
    rw [continuous_prod_of_discrete_left]
    intro n
    change Continuous fun y => if n = 1 then M.S.s y else 0
    split_ifs
    · exact M.S.cont
    · exact continuous_const
  ha := M.aΩ_bm
  a_nonneg := by
    rintro ⟨n, x⟩
    cases n with
    | zero => simp [aΩ]
    | succ n => rw [aΩ_succ]; exact (M.a_pos n x).le
  green := by
    rintro ⟨n, x⟩
    match n with
    | 0 => rw [M.S.integral_walk_zero]; simp [aΩ, σΩ_zero]
    | 1 =>
      rw [M.S.integral_walk_one M.aΩ_bm.meas, σΩ_one, aΩ_succ]
      simpa only [aΩ_succ] using M.first x
    | n + 2 =>
      rw [M.S.integral_walk_succ_bm M.aΩ_bm, σΩ_succ, aΩ_succ, zero_add]
      simpa only [aΩ_succ] using M.step n x
  l0_cont := by
    rw [continuous_prod_of_discrete_left]
    intro n
    change Continuous fun _ : X => if n = 0 then 0 else lref z n
    exact continuous_const
  l0_int := by
    have hm : Measurable fun y : ℕ × X => soft (lΩ z y) :=
      measurable_rows fun n => by
        change Measurable fun _ : X => soft (if n = 0 then 0 else lref z n)
        exact measurable_const
    have hb : ∀ m, BM fun y : X => soft (lΩ z (m, y)) := fun m =>
      BM.const (soft (if m = 0 then 0 else lref z m))
    rintro ⟨n, x⟩
    match n with
    | 0 => rw [HalfKernel.walk_zero]; exact integrable_zero_measure
    | 1 => rw [HalfKernel.walk_one]; exact M.S.integrable_hop hm (hb 2) x
    | n + 2 =>
      rw [HalfKernel.walk_succ]
      exact (M.S.integrable_hop hm (hb _) x).add_measure (M.S.integrable_hop hm (hb _) x)
  l0_eq := by
    have hm : Measurable fun y : ℕ × X => soft (lΩ z y) :=
      measurable_rows fun n => by
        change Measurable fun _ : X => soft (if n = 0 then 0 else lref z n)
        exact measurable_const
    have hb : ∀ m, BM fun y : X => soft (lΩ z (m, y)) := fun m =>
      BM.const (soft (if m = 0 then 0 else lref z m))
    rintro ⟨n, x⟩
    match n with
    | 0 => rw [M.S.integral_walk_zero]; simp [lΩ]
    | 1 =>
      rw [M.S.integral_walk_one hm]
      simp only [lΩ_succ]
      rw [M.S.cv_const]
      exact lref_one z
    | n + 2 =>
      rw [M.S.integral_walk_succ hm n x (M.S.integrable_hop hm (hb _) x)
        (M.S.integrable_hop hm (hb _) x)]
      simp only [lΩ_succ]
      rw [M.S.cv_const, M.S.cv_const, ← add_div]
      exact lref_succ z n

/-- The coupling 4π b g. -/
def β (b : ℝ) : ℝ := 4 * π * b * M.g

/-- The solution l_j(x) of (4.2) at inverse temperature b and field z. -/
def l (z b : ℝ) (j : ℕ) (x : X) : ℝ := lref z j + (M.table z).sol (M.β b) (j, x)
/-- The total density T_j(x). -/
def T (z b : ℝ) (j : ℕ) (x : X) : ℝ := (M.table z).dens (M.β b) (j, x)
/-- The filling q_j = ∂h_j/∂l_j = 1 - ϑ_j. -/
def q (z b : ℝ) (j : ℕ) (x : X) : ℝ := fill (M.l z b j x)
/-- The hole density H_j(x). -/
def H (z b : ℝ) (j : ℕ) (x : X) : ℝ := M.q z b j x * M.T z b j x
/-- The string density ρ_j(x). -/
def ρ (z b : ℝ) (j : ℕ) (x : X) : ℝ := M.T z b j x - M.H z b j x

theorem table_q (z b : ℝ) (n : ℕ) (x : X) :
    (M.table z).q (M.β b) (n+1, x) = M.q z b (n+1) x := by
  unfold Table.q q l
  change fill (lΩ z (n+1, x) + _) = _
  rw [lΩ_succ]

theorem q_pos (z b : ℝ) (j : ℕ) (x : X) : 0 < M.q z b j x := fill_pos _
theorem q_lt_one (z b : ℝ) (j : ℕ) (x : X) : M.q z b j x < 1 := fill_lt_one _

/-- The rows of the source and of K in the notation of the paper. -/
theorem table_rows (z : ℝ) {F : ℕ × X → ℝ} (hF : Measurable F)
    (hb : ∀ n, BM fun y => F (n+1, y)) (n : ℕ) (x : X) :
    ∫ p, F p ∂(M.table z).κ (n+1, x) = KOp μ M.S.s (fun i y => F (i, y)) (n+1) x :=
  M.S.integral_walk hF hb n x

theorem nonlinear (z b : ℝ) : NonlinearTBA μ M.S.s M.g b z (M.l z b) where
  meas := fun j _ => by
    unfold l
    exact measurable_const.add (((M.table z).sol (M.β b)).continuous.measurable.comp
      measurable_prodMk_left)
  bdd := ⟨‖(M.table z).sol (M.β b)‖, fun j _ x => by
    unfold l lref
    rw [add_sub_cancel_left]
    exact ((M.table z).sol (M.β b)).norm_coe_le_norm _⟩
  eq := by
    intro j hj x
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    set D := M.table z
    set u := D.sol (M.β b)
    have hu : BM u := Table.bm_of_bcf u
    have h1 := D.sol_eq (M.β b) (n+1, x)
    have h2 := D.integral_soft hu (n+1, x)
    have hm : Measurable fun y => soft (D.l0 y + u y) :=
      continuous_soft.measurable.comp (D.l0_cont.measurable.add hu.meas)
    have hb : ∀ m, BM fun y : X => soft (D.l0 (m+1, y) + u (m+1, y)) := by
      intro m
      refine ⟨hm.comp measurable_prodMk_left, |soft (lref z (m+1))| + ‖u‖, fun y => ?_⟩
      have h3 := soft_lipschitz (lref z (m+1) + u (m+1, y)) (lref z (m+1))
      rw [add_sub_cancel_left] at h3
      have h4 : D.l0 (m+1, y) = lref z (m+1) := lΩ_succ z m y
      rw [h4, Real.norm_eq_abs]
      have h5 := abs_sub_abs_le_abs_sub (soft (lref z (m+1) + u (m+1, y))) (soft (lref z (m+1)))
      have h6 : |u (m+1, y)| ≤ ‖u‖ := u.norm_coe_le_norm _
      linarith
    rw [M.table_rows z hm hb] at h2
    have h7 : D.l0 (n+1, x) = lref z (n+1) := lΩ_succ z n x
    have h8 : KOp μ M.S.s (fun i y => soft (D.l0 (i, y) + u (i, y))) (n+1) x =
        KOp μ M.S.s (fun i y => Real.log (1 + Real.exp (M.l z b i y))) (n+1) x := by
      refine KOp_congr (fun i hi y => ?_) hj x
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
      have : D.l0 (m+1, y) = lref z (m+1) := lΩ_succ z m y
      rw [this]
      rfl
    have h9 : D.σ (n+1, x) = src M.S.s (n+1) x := rfl
    rw [h7, h8] at h2
    rw [h9] at h1
    change lref z (n+1) + u (n+1, x) = M.β b * _ + _
    linarith

theorem nonlinear_unique {z b : ℝ} {l' : ℕ → X → ℝ} (h : NonlinearTBA μ M.S.s M.g b z l')
    {j : ℕ} (hj : 1 ≤ j) (x : X) : l' j x = M.l z b j x := by
  set D := M.table z
  obtain ⟨C, hC⟩ := h.bdd
  let u : ℕ × X → ℝ := fun p => if p.1 = 0 then 0 else l' p.1 p.2 - lref z p.1
  have hus : ∀ n x, u (n+1, x) = l' (n+1) x - lref z (n+1) := fun n x => by simp [u]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 le_rfl x)
  have hu : BM u := by
    refine ⟨measurable_rows fun n => ?_, C, ?_⟩
    · cases n with
      | zero => simpa [u] using measurable_const
      | succ n =>
        simp only [hus]
        exact (h.meas (n+1) (by omega)).sub measurable_const
    · rintro ⟨n, y⟩
      cases n with
      | zero => simpa [u] using hC0
      | succ n => rw [hus]; exact hC (n+1) (by omega) y
  have key : ∀ ω, u ω = M.β b * D.σ ω + ∫ y, D.rincr u y ∂D.κ ω := by
    rintro ⟨n, y⟩
    cases n with
    | zero =>
      have h1 : ∫ p, D.rincr u p ∂D.κ (0, y) = 0 := M.S.integral_walk_zero y
      have h2 : D.σ (0, y) = 0 := M.σΩ_zero y
      rw [h1, h2]
      simp [u]
    | succ n =>
      have h2 := D.integral_soft hu (n+1, y)
      have hm : Measurable fun p => soft (D.l0 p + u p) :=
        continuous_soft.measurable.comp (D.l0_cont.measurable.add hu.meas)
      have h3 : ∀ m y, D.l0 (m+1, y) + u (m+1, y) = l' (m+1) y := fun m y => by
        have : D.l0 (m+1, y) = lref z (m+1) := lΩ_succ z m y
        rw [this, hus]; ring
      have hb : ∀ m, BM fun y : X => soft (D.l0 (m+1, y) + u (m+1, y)) := by
        intro m
        refine ⟨hm.comp measurable_prodMk_left, |soft (lref z (m+1))| + C, fun y => ?_⟩
        rw [h3, Real.norm_eq_abs]
        have h4 := soft_lipschitz (l' (m+1) y) (lref z (m+1))
        have h5 := abs_sub_abs_le_abs_sub (soft (l' (m+1) y)) (soft (lref z (m+1)))
        have h6 : |l' (m+1) y - lref z (m+1)| ≤ C := hC (m+1) (by omega) y
        linarith
      rw [M.table_rows z hm hb] at h2
      have h8 : KOp μ M.S.s (fun i y => soft (D.l0 (i, y) + u (i, y))) (n+1) y =
          KOp μ M.S.s (fun i y => Real.log (1 + Real.exp (l' i y))) (n+1) y := by
        refine KOp_congr (fun i hi y => ?_) (by omega) y
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
        rw [h3]
        rfl
      have h9 := h.eq (n+1) (by omega) y
      have h10 : D.l0 (n+1, y) = lref z (n+1) := lΩ_succ z n y
      have h11 : D.σ (n+1, y) = src M.S.s (n+1) y := rfl
      rw [hus, h11]
      rw [h8, h10] at h2
      unfold β
      linarith
  have h1 := congrFun (D.sol_unique hu key) (j, x)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [hus] at h1
  unfold l
  linarith

theorem linear (z b : ℝ) : LinearTBA μ M.S.s (M.q z b) (M.T z b) where
  meas := fun j _ => ((M.table z).dens (M.β b)).continuous.measurable.comp measurable_prodMk_left
  bdd := ⟨‖(M.table z).dens (M.β b)‖, fun j _ x => ((M.table z).dens (M.β b)).norm_coe_le_norm _⟩
  eq := by
    intro j hj x
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have h := (M.table z).dens_eq (M.β b) (n+1, x)
    have hb := ((M.table z).q_bm (M.β b)).mul (Table.bm_of_bcf ((M.table z).dens (M.β b)))
    rw [M.table_rows z hb.meas (fun n => HalfKernel.bm_row hb _)] at h
    change (M.table z).dens (M.β b) (n+1, x) = _
    rw [h]
    refine congrArg₂ _ rfl (KOp_congr (fun i hi y => ?_) hj x)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [M.table_q]
    rfl

theorem linear_unique {z b : ℝ} {T' : ℕ → X → ℝ} (h : LinearTBA μ M.S.s (M.q z b) T')
    {j : ℕ} (hj : 1 ≤ j) (x : X) : T' j x = M.T z b j x := by
  set D := M.table z
  obtain ⟨C, hC⟩ := h.bdd
  let u : ℕ × X → ℝ := fun p => if p.1 = 0 then 0 else T' p.1 p.2
  have hus : ∀ n x, u (n+1, x) = T' (n+1) x := fun n x => by simp [u]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 le_rfl x)
  have hu : BM u := by
    refine ⟨measurable_rows fun n => ?_, C, ?_⟩
    · cases n with
      | zero => simpa [u] using measurable_const
      | succ n => simpa only [hus] using h.meas (n+1) (by omega)
    · rintro ⟨n, y⟩
      cases n with
      | zero => simpa [u] using hC0
      | succ n => rw [hus]; exact hC (n+1) (by omega) y
  have key : ∀ ω, u ω = D.σ ω + ∫ y, D.q (M.β b) y * u y ∂D.κ ω := by
    rintro ⟨n, y⟩
    cases n with
    | zero =>
      have h1 : ∫ p, D.q (M.β b) p * u p ∂D.κ (0, y) = 0 := M.S.integral_walk_zero y
      have h2 : D.σ (0, y) = 0 := M.σΩ_zero y
      rw [h1, h2]
      simp [u]
    | succ n =>
      have hb := (D.q_bm (M.β b)).mul hu
      rw [M.table_rows z hb.meas (fun n => HalfKernel.bm_row hb _), hus, h.eq (n+1) (by omega) y]
      refine congrArg₂ _ rfl (KOp_congr (fun i hi y => ?_) (by omega) y)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [M.table_q, hus]
  have h1 := congrFun (D.dens_unique hu key) (j, x)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [hus] at h1
  exact h1

theorem l_even (z b : ℝ) (j : ℕ) (x : X) : M.l z b j (-x) = M.l z b j x := by
  unfold l
  congr 1
  exact (M.table z).sol_symm (R := HalfKernel.refl) HalfKernel.refl_meas M.S.walk_refl
    (fun ω => by
      change src M.S.s ω.1 (-ω.2) = src M.S.s ω.1 ω.2
      unfold src; rw [M.S.even]) (fun ω => rfl) _ (j, x)

theorem T_even (z b : ℝ) (j : ℕ) (x : X) : M.T z b j (-x) = M.T z b j x :=
  (M.table z).dens_symm (R := HalfKernel.refl) HalfKernel.refl_meas M.S.walk_refl
    (fun ω => by
      change src M.S.s ω.1 (-ω.2) = src M.S.s ω.1 ω.2
      unfold src; rw [M.S.even]) (fun ω => rfl) _ (j, x)

/-- Strict positivity starts at the first row and is carried on by s * (q T). -/
theorem T_pos (z b : ℝ) (n : ℕ) (x : X) : 0 < M.T z b (n+1) x := by
  set D := M.table z
  have hb := (D.q_bm (M.β b)).mul (Table.bm_of_bcf (D.dens (M.β b)))
  have h0 : ∀ ω, 0 ≤ D.q (M.β b) ω * D.dens (M.β b) ω := fun ω =>
    mul_nonneg (D.q_pos _ ω).le (D.dens_nonneg _ ω)
  induction n generalizing x with
  | zero =>
    have h := D.dens_eq (M.β b) (1, x)
    have h1 : D.σ (1, x) = M.S.s x := M.σΩ_one x
    have h2 : 0 ≤ ∫ y, D.q (M.β b) y * D.dens (M.β b) y ∂D.κ (1, x) := integral_nonneg h0
    change 0 < D.dens (M.β b) (1, x)
    rw [h, h1]
    linarith [M.S.pos x]
  | succ n ih =>
    have h := D.dens_eq (M.β b) (n+2, x)
    have h1 : D.σ (n+2, x) = 0 := M.σΩ_succ n x
    have h2 : ∫ y, D.q (M.β b) y * D.dens (M.β b) y ∂D.κ (n+2, x) = _ :=
      M.S.integral_walk_succ_bm hb n x
    have h3 := M.S.cv_pos (HalfKernel.bm_row hb (n+1)) (fun y =>
      mul_pos (D.q_pos (M.β b) (n+1, y)) (ih y)) x
    have h4 := M.S.cv_nonneg (fun y => h0 (n+3, y)) x
    change 0 < D.dens (M.β b) (n+2, x)
    rw [h, h1, h2]
    linarith

theorem T_le (z b : ℝ) (n : ℕ) (x : X) : M.T z b (n+1) x ≤ M.a (n+1) x := by
  have h := (M.table z).dens_le (M.β b) (n+1, x)
  change _ ≤ M.aΩ (n+1, x) at h
  rwa [aΩ_succ] at h

theorem H_pos (z b : ℝ) (n : ℕ) (x : X) : 0 < M.H z b (n+1) x :=
  mul_pos (M.q_pos _ _ _ _) (M.T_pos z b n x)

theorem H_lt (z b : ℝ) (n : ℕ) (x : X) : M.H z b (n+1) x < M.T z b (n+1) x :=
  mul_lt_of_lt_one_left (M.T_pos z b n x) (M.q_lt_one _ _ _ _)

theorem ρ_pos (z b : ℝ) (n : ℕ) (x : X) : 0 < M.ρ z b (n+1) x := sub_pos.2 (M.H_lt z b n x)

theorem abs_l_sub_le (z b : ℝ) (n : ℕ) (x : X) :
    |M.l z b (n+1) x - lref z (n+1)| ≤ 4 * π * |b| * M.g * M.a (n+1) x := by
  have h := (M.table z).abs_sol_le (M.β b) (n+1, x)
  change _ ≤ _ * M.aΩ (n+1, x) at h
  rw [aΩ_succ] at h
  unfold l
  rw [add_sub_cancel_left]
  refine h.trans (le_of_eq ?_)
  unfold β
  rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 4 * π by positivity), abs_of_pos M.g_pos]

/-! The rows of the two equations. -/

theorem l_bm (z b : ℝ) (j : ℕ) : BM (M.l z b j) :=
  (BM.const (lref z j)).add (HalfKernel.bm_row (Table.bm_of_bcf ((M.table z).sol (M.β b))) j)

theorem T_bm (z b : ℝ) (j : ℕ) : BM (M.T z b j) :=
  HalfKernel.bm_row (Table.bm_of_bcf ((M.table z).dens (M.β b))) j

theorem l_cont (z b : ℝ) (j : ℕ) : Continuous (M.l z b j) :=
  continuous_const.add (((M.table z).sol (M.β b)).continuous.comp (Continuous.prodMk_right j))

theorem T_cont (z b : ℝ) (j : ℕ) : Continuous (M.T z b j) :=
  ((M.table z).dens (M.β b)).continuous.comp (Continuous.prodMk_right j)

theorem q_cont (z b : ℝ) (j : ℕ) : Continuous (M.q z b j) :=
  continuous_fill.comp (M.l_cont z b j)

theorem q_bm (z b : ℝ) (j : ℕ) : BM (M.q z b j) :=
  ⟨(M.q_cont z b j).measurable, 1, fun x => by
    rw [Real.norm_of_nonneg (M.q_pos z b j x).le]; exact (M.q_lt_one z b j x).le⟩

theorem H_bm (z b : ℝ) (j : ℕ) : BM (M.H z b j) := (M.q_bm z b j).mul (M.T_bm z b j)

theorem H_cont (z b : ℝ) (j : ℕ) : Continuous (M.H z b j) := (M.q_cont z b j).mul (M.T_cont z b j)

/-- h_j = log(1 + exp l_j). -/
def h (z b : ℝ) (j : ℕ) (x : X) : ℝ := soft (M.l z b j x)

theorem h_bm (z b : ℝ) (j : ℕ) : BM (M.h z b j) := by
  obtain ⟨C, hC⟩ := (M.l_bm z b j).bdd
  refine ⟨continuous_soft.measurable.comp (M.l_bm z b j).meas, soft C, fun x => ?_⟩
  change ‖soft (M.l z b j x)‖ ≤ soft C
  rw [Real.norm_of_nonneg (soft_pos _).le]
  exact soft_mono.monotone ((le_abs_self _).trans (hC x))

theorem h_cont (z b : ℝ) (j : ℕ) : Continuous (M.h z b j) :=
  continuous_soft.comp (M.l_cont z b j)

theorem l_first (z b : ℝ) (x : X) :
    M.l z b 1 x = 4 * π * b * M.g * M.S.s x + M.S.cv (M.h z b 2) x := by
  have h : M.l z b 1 x = 4 * π * b * M.g * src M.S.s 1 x + KOp μ M.S.s (M.h z b) 1 x :=
    (M.nonlinear z b).eq 1 le_rfl x
  rw [KOp_one] at h
  simpa only [src, ite_true] using h

theorem l_step (z b : ℝ) (n : ℕ) (x : X) :
    M.l z b (n+2) x = M.S.cv (M.h z b (n+1)) x + M.S.cv (M.h z b (n+3)) x := by
  have h : M.l z b (n+2) x = 4 * π * b * M.g * src M.S.s (n+2) x +
      KOp μ M.S.s (M.h z b) (n+2) x := (M.nonlinear z b).eq (n+2) (by omega) x
  rw [KOp_succ M.S n (M.h_bm z b (n+1)) (M.h_bm z b (n+3))] at h
  simp only [src, show n + 2 ≠ 1 by omega, ite_false, mul_zero, zero_add] at h
  exact h

theorem T_first (z b : ℝ) (x : X) : M.T z b 1 x = M.S.s x + M.S.cv (M.H z b 2) x := by
  have h : M.T z b 1 x = src M.S.s 1 x + KOp μ M.S.s (M.H z b) 1 x :=
    (M.linear z b).eq 1 le_rfl x
  rw [KOp_one] at h
  simpa only [src, ite_true] using h

theorem T_step (z b : ℝ) (n : ℕ) (x : X) :
    M.T z b (n+2) x = M.S.cv (M.H z b (n+1)) x + M.S.cv (M.H z b (n+3)) x := by
  have h : M.T z b (n+2) x = src M.S.s (n+2) x + KOp μ M.S.s (M.H z b) (n+2) x :=
    (M.linear z b).eq (n+2) (by omega) x
  rw [KOp_succ M.S n (M.H_bm z b (n+1)) (M.H_bm z b (n+3))] at h
  simp only [src, show n + 2 ≠ 1 by omega, ite_false, zero_add] at h
  exact h

/-- The comparison principle: v ≤ K v₊ in all rows and v bounded above give v ≤ 0. -/
theorem compare {v : ℕ → X → ℝ} (hm : ∀ n, Measurable (v (n+1))) {C : ℝ}
    (hC : ∀ n x, v (n+1) x ≤ C) (h1 : ∀ x, v 1 x ≤ M.S.cv (fun y => max (v 2 y) 0) x)
    (hs : ∀ n x, v (n+2) x ≤
      M.S.cv (fun y => max (v (n+1) y) 0) x + M.S.cv (fun y => max (v (n+3) y) 0) x)
    (n : ℕ) (x : X) : v (n+1) x ≤ 0 := by
  let D : ℕ × X → ℝ := fun p => if p.1 = 0 then 0 else max (v p.1 p.2) 0
  have hDs : ∀ n x, D (n+1, x) = max (v (n+1) x) 0 := fun n x => by simp [D]
  have hD0 : ∀ ω, 0 ≤ D ω := by
    rintro ⟨n, x⟩
    cases n with
    | zero => simp [D]
    | succ n => rw [hDs]; exact le_max_right _ _
  have hD : BM D := by
    refine ⟨measurable_rows fun n => ?_, max C 0, ?_⟩
    · cases n with
      | zero => simpa [D] using measurable_const
      | succ n => simp only [hDs]; exact (hm n).max measurable_const
    · intro ω
      rw [Real.norm_of_nonneg (hD0 ω)]
      obtain ⟨n, x⟩ := ω
      cases n with
      | zero => simp [D]
      | succ n => rw [hDs]; exact max_le_max (hC n x) le_rfl
  have key : ∀ ω, D ω ≤ ∫ y, D y ∂M.S.walk ω := by
    rintro ⟨n, x⟩
    match n with
    | 0 => rw [M.S.integral_walk_zero]; simp [D]
    | 1 =>
      rw [M.S.integral_walk_one hD.meas, hDs]
      simp only [hDs]
      exact max_le (h1 x) (M.S.cv_nonneg (fun y => le_max_right _ _) x)
    | n + 2 =>
      rw [M.S.integral_walk_succ_bm hD, hDs]
      simp only [hDs]
      exact max_le (hs n x) (add_nonneg (M.S.cv_nonneg (fun y => le_max_right _ _) x)
        (M.S.cv_nonneg (fun y => le_max_right _ _) x))
  have h := M.S.walk_absorbs D hD hD0 key (n+1, x)
  rw [hDs] at h
  exact (le_max_left _ _).trans h.le

/-- b ↦ l - l⁰ as a curve in the bounded functions on ℕ × X. -/
def u (z b : ℝ) : (ℕ × X) →ᵇ ℝ := (M.table z).sol (M.β b)
/-- b ↦ T as a curve in the bounded functions on ℕ × X. -/
def τ (z b : ℝ) : (ℕ × X) →ᵇ ℝ := (M.table z).dens (M.β b)

theorem analytic_β : AnalyticOnNhd ℝ M.β univ := fun b _ => by unfold β; fun_prop

theorem analytic_u (z : ℝ) : AnalyticOnNhd ℝ (M.u z) univ :=
  (M.table z).analytic_sol.comp M.analytic_β (fun _ _ => mem_univ _)

theorem analytic_τ (z : ℝ) : AnalyticOnNhd ℝ (M.τ z) univ :=
  (M.table z).analytic_dens.comp M.analytic_β (fun _ _ => mem_univ _)

theorem hasDerivAt_β (b : ℝ) : HasDerivAt M.β (4 * π * M.g) b := by
  have h := ((hasDerivAt_id b).const_mul (4 * π)).mul_const M.g
  rw [mul_one] at h
  exact h

/-- ∂l/∂b = 4π g T in the uniform norm. -/
theorem hasDerivAt_u (z b : ℝ) : HasDerivAt (M.u z) ((4 * π * M.g) • M.τ z b) b :=
  ((M.table z).hasDerivAt_sol (M.β b)).scomp b (M.hasDerivAt_β b)

theorem hasDerivAt_l (z b : ℝ) (j : ℕ) (x : X) :
    HasDerivAt (fun b => M.l z b j x) (4 * π * M.g * M.T z b j x) b := by
  have h := hasDerivAt_eval (M.hasDerivAt_u z b) (j, x)
  exact h.const_add _

theorem u_zero (z b : ℝ) (x : X) : M.u z b (0, x) = 0 := by
  have h := (M.table z).sol_eq (M.β b) (0, x)
  have h1 : (M.table z).σ (0, x) = 0 := M.σΩ_zero x
  have h2 : ∫ p, (M.table z).rincr ((M.table z).sol (M.β b)) p ∂(M.table z).κ (0, x) = 0 :=
    M.S.integral_walk_zero x
  rw [h1, h2, mul_zero, add_zero] at h
  exact h

theorem τ_zero (z b : ℝ) (x : X) : M.τ z b (0, x) = 0 := by
  have h := (M.table z).dens_eq (M.β b) (0, x)
  have h1 : (M.table z).σ (0, x) = 0 := M.σΩ_zero x
  have h2 : ∫ p, (M.table z).q (M.β b) p * (M.table z).dens (M.β b) p ∂(M.table z).κ (0, x) = 0 :=
    M.S.integral_walk_zero x
  rw [h1, h2, add_zero] at h
  exact h

/-- Lemma 4.1 for a pair of kernels.  The curves u and t are l - l⁰ and T in
the uniform norm over all rows j ≥ 1 and all rapidities. -/
theorem halfline (z : ℝ) : ∃ (l T : ℝ → ℕ → X → ℝ) (u t : ℝ → (ℕ × X) →ᵇ ℝ),
    (∀ b, NonlinearTBA μ M.S.s M.g b z (l b) ∧
      ∀ l', NonlinearTBA μ M.S.s M.g b z l' → ∀ j, 1 ≤ j → ∀ x, l' j x = l b j x) ∧
    (∀ b, LinearTBA μ M.S.s (fun j x => fill (l b j x)) (T b) ∧
      ∀ T', LinearTBA μ M.S.s (fun j x => fill (l b j x)) T' →
        ∀ j, 1 ≤ j → ∀ x, T' j x = T b j x) ∧
    (∀ b j, 1 ≤ j → ∀ x, l b j (-x) = l b j x ∧ T b j (-x) = T b j x) ∧
    (∀ b x, u b (0, x) = 0 ∧ t b (0, x) = 0) ∧
    (∀ b j, 1 ≤ j → ∀ x,
      u b (j, x) = l b j x - Real.log (chi z j * chi z (j+2)) ∧ t b (j, x) = T b j x) ∧
    AnalyticOnNhd ℝ u univ ∧ AnalyticOnNhd ℝ t univ ∧
    (∀ b, HasDerivAt u ((4 * π * M.g) • t b) b) ∧
    ∀ b j, 1 ≤ j → ∀ x,
      0 < fill (l b j x) * T b j x ∧ fill (l b j x) * T b j x < T b j x ∧ T b j x ≤ M.a j x ∧
      |l b j x - Real.log (chi z j * chi z (j+2))| ≤ 4 * π * |b| * M.g * M.a j x ∧
      HasDerivAt (fun b => l b j x) (4 * π * M.g * T b j x) b := by
  refine ⟨M.l z, M.T z, M.u z, M.τ z, fun b => ⟨M.nonlinear z b, fun l' h j hj x =>
    M.nonlinear_unique h hj x⟩, fun b => ⟨M.linear z b, fun T' h j hj x =>
    M.linear_unique h hj x⟩, fun b j _ x => ⟨M.l_even z b j x, M.T_even z b j x⟩,
    fun b x => ⟨M.u_zero z b x, M.τ_zero z b x⟩, fun b j _ x => ⟨?_, rfl⟩, M.analytic_u z,
    M.analytic_τ z, M.hasDerivAt_u z, fun b j hj x => ?_⟩
  · change _ = lref z j + _ - lref z j
    rw [add_sub_cancel_left]
    rfl
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact ⟨M.H_pos z b n x, M.H_lt z b n x, M.T_le z b n x, M.abs_l_sub_le z b n x,
      M.hasDerivAt_l z b (n+1) x⟩

end Model

/-- Δ = 1: the line, s = sech(π x / 2) / 4, a_j = j / (π (x² + j²)), g = 1. -/
def lineModel : Model ℝ volume where
  S := lineHalf 1 one_pos
  a := fun j => aLine j
  g := 1
  g_pos := one_pos
  a_cont := fun n => continuous_aLine (by positivity)
  a_pos := fun n => aLine_pos (by positivity)
  a_even := fun n => aLine_neg n
  a_int := fun n => integrable_aLine (by positivity)
  a_mass := fun n => integral_aLine (by positivity)
  a_bdd := by
    refine ⟨1 / π, fun n x => (aLine_le (by positivity) x).trans ?_⟩
    have hp := Real.pi_pos
    refine one_div_le_one_div_of_le hp ?_
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  first := fun x => by
    rw [lineHalf_cv]
    have h := aLine_first one_pos x
    rw [mul_one] at h
    push_cast
    exact h
  step := fun n x => by
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [lineHalf_cv, lineHalf_cv]
    have hi : ∀ {y : ℝ}, 0 < y → Integrable fun u => sLine 1 (x - u) * aLine y u := fun {y} hy =>
      ((integrable_sLine one_pos).comp_sub_left x).mul_bdd (c := 1 / (π * y))
        (continuous_aLine hy).aestronglyMeasurable (Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (aLine_pos hy u).le]; exact aLine_le hy u)
    rw [← integral_add (hi (by positivity)) (hi (by positivity))]
    have h := aLine_shift one_pos (show (1:ℝ) < ((n+2 : ℕ):ℝ) by push_cast; linarith) x
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have e1 : ((n+2 : ℕ):ℝ) + 1 = ((n+3 : ℕ):ℝ) := by push_cast; ring
    have e2 : ((n+2 : ℕ):ℝ) - 1 = ((n+1 : ℕ):ℝ) := by push_cast; ring
    simp only
    rw [e1, e2]
    ring

theorem height_pos {Δ : ℝ} (hΔ : 1 < Δ) (n : ℕ) : 0 < ((n+1 : ℕ):ℝ) * Real.arcosh Δ :=
  mul_pos (by positivity) (Real.arcosh_pos hΔ)

theorem circ_bdd {Δ : ℝ} (hΔ : 1 < Δ) (n : ℕ) (u : Circ) :
    aCirc (((n+1 : ℕ):ℝ) * Real.arcosh Δ) u ≤
      Real.cosh (Real.arcosh Δ / 2) / Real.sinh (Real.arcosh Δ / 2) / (2 * π) := by
  have ht := Real.arcosh_pos hΔ
  have h : Real.arcosh Δ ≤ ((n+1 : ℕ):ℝ) * Real.arcosh Δ := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) ht.le]
  exact aCirc_le ht h u

theorem circ_first {Δ : ℝ} (hΔ : 1 < Δ) (u : Circ) :
    aCirc (((1 : ℕ):ℝ) * Real.arcosh Δ) u = sCirc (Real.arcosh Δ) u +
      (circHalf (Real.arcosh Δ) (Real.arcosh_pos hΔ)).cv (aCirc (((2 : ℕ):ℝ) * Real.arcosh Δ)) u := by
  have h := aCirc_first (Real.arcosh_pos hΔ) u
  have e1 : ((1 : ℕ):ℝ) * Real.arcosh Δ = Real.arcosh Δ := by push_cast; ring
  have e2 : ((2 : ℕ):ℝ) * Real.arcosh Δ = 2 * Real.arcosh Δ := by push_cast; ring
  rw [e1, e2]
  exact h

theorem circ_step {Δ : ℝ} (hΔ : 1 < Δ) (n : ℕ) (u : Circ) :
    aCirc (((n+2 : ℕ):ℝ) * Real.arcosh Δ) u =
      (circHalf (Real.arcosh Δ) (Real.arcosh_pos hΔ)).cv (aCirc (((n+1 : ℕ):ℝ) * Real.arcosh Δ)) u +
      (circHalf (Real.arcosh Δ) (Real.arcosh_pos hΔ)).cv (aCirc (((n+3 : ℕ):ℝ) * Real.arcosh Δ)) u := by
  have ht := Real.arcosh_pos hΔ
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hlt : Real.arcosh Δ < ((n+2 : ℕ):ℝ) * Real.arcosh Δ := by
    push_cast; nlinarith [mul_nonneg hn ht.le]
  have h := aCirc_step ht hlt u
  have e1 : ((n+2 : ℕ):ℝ) * Real.arcosh Δ + Real.arcosh Δ = ((n+3 : ℕ):ℝ) * Real.arcosh Δ := by
    push_cast; ring
  have e2 : ((n+2 : ℕ):ℝ) * Real.arcosh Δ - Real.arcosh Δ = ((n+1 : ℕ):ℝ) * Real.arcosh Δ := by
    push_cast; ring
  rw [e1, e2] at h
  exact h.trans (add_comm _ _)

/-- Δ > 1: the circle ℝ / 2πℤ with t = arcosh Δ, the periodized s,
a_j = sinh(j t) / (2π (cosh(j t) - cos x)) and g = sinh t. -/
def circleModel (Δ : ℝ) (hΔ : 1 < Δ) : Model Circ volume where
  S := circHalf (Real.arcosh Δ) (Real.arcosh_pos hΔ)
  a := fun j => aCirc ((j:ℝ) * Real.arcosh Δ)
  g := Real.sinh (Real.arcosh Δ)
  g_pos := Real.sinh_pos_iff.2 (Real.arcosh_pos hΔ)
  a_cont := fun n => continuous_aCirc (height_pos hΔ n)
  a_pos := fun n => aCirc_pos (height_pos hΔ n)
  a_even := fun n => aCirc_neg _
  a_int := fun n => integrable_circ (f := aCirc (((n+1 : ℕ):ℝ) * Real.arcosh Δ))
    (continuous_aCirc (height_pos hΔ n))
  a_mass := fun n => integral_aCirc (height_pos hΔ n)
  a_bdd := ⟨_, circ_bdd hΔ⟩
  first := circ_first hΔ
  step := circ_step hΔ

#print axioms Model.halfline
#print axioms lineModel
#print axioms circleModel
end XXZ.AnnalsGibbs.TBA
end
