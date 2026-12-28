import AnnalsGibbs.ClaudeTBAAxEq

/-!
Theorem 7.1 for Δ ≥ 1 on the rapidity spaces of Section 4.1: the coupled equations (7.5), (7.6),
the pressure formula (7.7) and the equivalence with the nearest-neighbour equations.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Axis

/-! ### Scalar estimates -/

theorem soft_sub (t : ℝ) : soft t - t = soft (-t) := by
  unfold soft
  have h1 : 0 < 1 + Real.exp (-t) := by positivity
  have h2 : 1 + Real.exp t = (1 + Real.exp (-t)) * Real.exp t := by
    rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]
  rw [h2, Real.log_mul h1.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- e^{-l⁰_j} ≤ 1/(j(j+2)). -/
theorem exp_neg_lref (z : ℝ) (n : ℕ) : Real.exp (-lref z (n+1)) ≤ wt n := by
  have h1 := le_chi z (n+1)
  have h2 := le_chi z (n+1+2)
  have p1 := chi_pos z (show 1 ≤ n+1 by omega)
  have p2 := chi_pos z (show 1 ≤ n+1+2 by omega)
  unfold lref wt
  rw [Real.exp_neg, Real.exp_log (mul_pos p1 p2), one_div]
  push_cast at h1 h2
  refine inv_anti₀ (by positivity) ?_
  have h3 : (n:ℝ) + 1 + 2 = n + 3 := by ring
  rw [h3] at h2
  exact mul_le_mul h1 h2 (by positivity) p1.le

theorem exp_bound {z C t : ℝ} {n : ℕ} (h : |t - lref z (n+1)| ≤ C) :
    Real.exp (-t) ≤ Real.exp C * wt n := by
  calc Real.exp (-t) ≤ Real.exp (C + -lref z (n+1)) :=
        Real.exp_le_exp.2 (by linarith [(abs_le.1 h).1])
    _ = Real.exp C * Real.exp (-lref z (n+1)) := Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_neg_lref z n) (Real.exp_pos _).le

/-- R_j ≤ e^C/(j(j+2)). -/
theorem R_bound {z C t : ℝ} {n : ℕ} (h : |t - lref z (n+1)| ≤ C) :
    |soft (-t)| ≤ Real.exp C * wt n := by
  rw [abs_of_pos (soft_pos _)]
  refine le_trans ?_ (exp_bound h)
  unfold soft
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-t) by positivity)]

/-- For z ≤ 0: |h⁰_j + z j| ≤ 2 log(j+1). -/
theorem href_bound {z : ℝ} (hz : z ≤ 0) {j : ℕ} (hj : 1 ≤ j) :
    |soft (lref z j) + z * j| ≤ 2 * Real.log (j+1) := by
  rw [soft_lref z hj]
  obtain ⟨h1, h2⟩ := Plane.chi_add_bounds z (v := 1) le_rfl j
  rw [chi_one, mul_one, abs_of_nonpos hz] at h1 h2
  push_cast at h2
  rw [one_mul] at h2
  have p := chi_pos z (show 1 ≤ j+1 by omega)
  have hj0 : (0:ℝ) < (j:ℝ) + 1 := by positivity
  have a1 := Real.log_le_log (Real.exp_pos _) h1
  have a2 := Real.log_le_log p h2
  rw [Real.log_exp] at a1
  rw [Real.log_mul hj0.ne' (Real.exp_pos _).ne', Real.log_exp] at a2
  have a3 : 0 ≤ Real.log ((j:ℝ)+1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
  rw [abs_le]; constructor <;> linarith

theorem log_sublinear (C : ℝ) : Tendsto (fun j : ℕ => (C + 2 * Real.log ((j:ℝ)+1)) / j) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have h2 : Tendsto (fun j : ℕ => (j:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun j : ℕ => Real.log ((j:ℝ)+1) / j) atTop (𝓝 0) := by
    refine (h1.comp h2).congr fun j => ?_
    simp only [Function.comp, pow_one, one_mul]
    rw [show (j:ℝ) + 1 + -1 = j by ring]
  have h4 : Tendsto (fun j : ℕ => C / (j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h5 := h4.add (h3.const_mul 2)
  rw [mul_zero, add_zero] at h5
  refine h5.congr fun j => ?_
  rw [add_div, mul_div_assoc]

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-! ### Potentials -/

/-- The class of Lemma 4.1 for potentials given almost everywhere: sup_j ‖l_j - l_j⁰‖_∞ < ∞. -/
structure PotClass (μ : Measure X) (z : ℝ) (l : ℕ → X → ℝ) : Prop where
  meas : ∀ j, 1 ≤ j → AEStronglyMeasurable (l j) μ
  bdd : ∃ C, ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, |l j x - Real.log (chi z j * chi z (j+2))| ≤ C

variable (M : Model X μ)

section Pot
variable {z : ℝ} {l : ℕ → X → ℝ} (hl : PotClass μ z l)
include hl

/-- The class has the bounds needed for the comparison. -/
theorem PotClass.R : ∃ E, 0 ≤ E ∧ (∀ j, 1 ≤ j → AEStronglyMeasurable (fun x => soft (-l j x)) μ) ∧
    ∀ n, ∀ᵐ x ∂μ, |soft (-l (n+1) x)| ≤ E * wt n := by
  obtain ⟨C, hC⟩ := hl.bdd
  refine ⟨Real.exp C, (Real.exp_pos _).le, fun j hj =>
    continuous_soft.comp_aestronglyMeasurable (hl.meas j hj).neg, fun n => ?_⟩
  filter_upwards [hC (n+1) (by omega)] with x hx
  exact R_bound hx

/-- f_i = h_i + z i - 4πb g a_i. -/
def fpot (z b : ℝ) (l : ℕ → X → ℝ) (i : ℕ) (x : X) : ℝ :=
  (soft (l i x) + z * i) + -(4 * π * b * M.g) * M.a i x

theorem lx_soft : ∀ j, 1 ≤ j → LX μ fun y => soft (l j y) := by
  intro j hj
  obtain ⟨C, hC⟩ := hl.bdd
  refine LX.of_ae (M := C + soft (lref z j)) (continuous_soft.comp_aestronglyMeasurable (hl.meas j hj)) ?_
  filter_upwards [hC j hj] with x hx
  rw [abs_of_pos (soft_pos _)]
  have h1 := (abs_le.1 ((soft_lipschitz (l j x) (lref z j)).trans hx)).2
  linarith

theorem lx_a : ∀ j, 1 ≤ j → LX μ (M.a j) := fun j hj => by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  exact (ker_a M n).lx

theorem Kf_fpot (b : ℝ) {i : ℕ} (hi : 1 ≤ i) (x : X) :
    Kf M (fpot M z b l) i x = (Kf M (fun j y => soft (l j y)) i x + z * i) +
      -(4 * π * b * M.g) * (M.a i x - src M.S.s i x) := by
  unfold fpot
  have lz : ∀ j : ℕ, 1 ≤ j → LX μ fun _ : X => z * (j:ℝ) := fun j _ => LX.of_bm (BM.const _)
  rw [Kf_add M (fun j hj => (lx_soft hl j hj).add (lz j hj)) (fun j hj => (lx_a M hl j hj).smul _) hi,
    Kf_add M (lx_soft hl) lz hi, Kf_smul M M.a (-(4 * π * b * M.g)), Kf_a M hi, Kf_linear M z hi]

/-- The nearest-neighbour equation at x is f = K f + R at x. -/
theorem nn_iff (b : ℝ) {i : ℕ} (hi : 1 ≤ i) (x : X) :
    fpot M z b l i x = Kf M (fpot M z b l) i x + soft (-l i x) ↔
      l i x = 4 * π * b * M.g * src M.S.s i x +
        KOp μ M.S.s (fun j y => Real.log (1 + Real.exp (l j y))) i x := by
  have h1 : KOp μ M.S.s (fun j y => Real.log (1 + Real.exp (l j y))) i x =
      Kf M (fun j y => soft (l j y)) i x := KOp_eq M (lx_soft hl) hi x
  rw [h1, Kf_fpot M hl b hi]
  have h2 := soft_sub (l i x)
  unfold fpot
  constructor <;> intro h <;> linarith

theorem fpot_meas (b : ℝ) : ∀ j, 1 ≤ j → AEStronglyMeasurable (fpot M z b l j) μ := fun j hj =>
  ((continuous_soft.comp_aestronglyMeasurable (hl.meas j hj)).add aestronglyMeasurable_const).add
    ((lx_a M hl j hj).1.const_mul _)

theorem fpot_bound (hz : z ≤ 0) (b : ℝ) : ∃ φ : ℕ → ℝ, (∀ j, 1 ≤ j → 0 ≤ φ j) ∧
    Tendsto (fun j : ℕ => φ j / j) atTop (𝓝 0) ∧ ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, |fpot M z b l j x| ≤ φ j := by
  obtain ⟨C, hC⟩ := hl.bdd
  obtain ⟨A, hA⟩ := M.a_bdd
  have hA0 : 0 ≤ A := (M.a_pos 0 0).le.trans (hA 0 0)
  have hC0 : 0 ≤ C := by
    have hμ : μ ≠ 0 := by
      rintro rfl
      have := M.S.half
      simp at this
    haveI : NeZero μ := ⟨hμ⟩
    obtain ⟨x, hx⟩ := (hC 1 le_rfl).exists
    exact (abs_nonneg _).trans hx
  have hlog : ∀ j : ℕ, 0 ≤ Real.log ((j:ℝ)+1) := fun j =>
    Real.log_nonneg (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
  refine ⟨fun j => (C + |4 * π * b * M.g| * A) + 2 * Real.log ((j:ℝ)+1), fun j _ => ?_,
    log_sublinear _, fun j hj => ?_⟩
  · have := hlog j; positivity
  · filter_upwards [hC j hj] with x hx
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have h1 := (soft_lipschitz (l (n+1) x) (lref z (n+1))).trans hx
    have h2 := href_bound hz hj
    have h3 : |-(4 * π * b * M.g) * M.a (n+1) x| ≤ |4 * π * b * M.g| * A := by
      rw [abs_mul, abs_neg, abs_of_pos (M.a_pos n x)]
      exact mul_le_mul_of_nonneg_left (hA n x) (abs_nonneg _)
    unfold fpot
    have e : soft (l (n+1) x) + z * ((n+1:ℕ):ℝ) + -(4 * π * b * M.g) * M.a (n+1) x =
        (soft (l (n+1) x) - soft (lref z (n+1))) + (soft (lref z (n+1)) + z * ((n+1:ℕ):ℝ)) +
          -(4 * π * b * M.g) * M.a (n+1) x := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h4 := abs_add_le (soft (l (n+1) x) - soft (lref z (n+1)))
      (soft (lref z (n+1)) + z * ((n+1:ℕ):ℝ))
    linarith

/-- (7.6) from the nearest-neighbour equations, at every point where they hold. -/
theorem pot_forward (hz : z ≤ 0) (b : ℝ)
    (h : ∀ i, 1 ≤ i → ∀ᵐ x ∂μ, l i x = 4 * π * b * M.g * src M.S.s i x +
      KOp μ M.S.s (fun j y => Real.log (1 + Real.exp (l j y))) i x) {i : ℕ} (hi : 1 ≤ i) {x : X}
    (hx : l i x = 4 * π * b * M.g * src M.S.s i x +
      KOp μ M.S.s (fun j y => Real.log (1 + Real.exp (l j y))) i x) :
    HasSum (fun j => conv μ (Bk M i (j+1)) (fun y => Real.log (1 + Real.exp (-l (j+1) y))) x)
      (l i x + z * i - 4 * π * b * M.g * M.a i x) := by
  obtain ⟨E, hE, Rm, Rb⟩ := hl.R
  obtain ⟨φ, h0, hφ, fb⟩ := fpot_bound M hl hz b
  have h1 := compare_sup M (g := fun j x => soft (-l j x)) hE Rm Rb (fpot_meas M hl b) h0 hφ fb
    (fun j hj => (h j hj).mono fun y hy => (nn_iff M hl b hj y).2 hy) hi ((nn_iff M hl b hi x).2 hx)
  have e : fpot M z b l i x - soft (-l i x) = l i x + z * i - 4 * π * b * M.g * M.a i x := by
    unfold fpot; rw [← soft_sub]; ring
  rw [e] at h1
  exact h1

/-- **Theorem 7.1**, equivalence for the potentials, Δ ≥ 1: in the class sup_j ‖l_j - l_j⁰‖_∞ < ∞
the equations (7.6) hold if and only if (4.2) holds. -/
theorem potentials_iff (hz : z ≤ 0) (b : ℝ) :
    (∀ i, 1 ≤ i → ∀ᵐ x ∂μ,
      HasSum (fun j => conv μ (Bk M i (j+1)) (fun y => Real.log (1 + Real.exp (-l (j+1) y))) x)
        (l i x + z * i - 4 * π * b * M.g * M.a i x)) ↔
    ∀ i, 1 ≤ i → ∀ᵐ x ∂μ, l i x = 4 * π * b * M.g * src M.S.s i x +
      KOp μ M.S.s (fun j y => Real.log (1 + Real.exp (l j y))) i x := by
  constructor
  · intro h i hi
    obtain ⟨E, hE, Rm, Rb⟩ := hl.R
    have h1 := converse_sup M (g := fun j x => soft (-l j x)) hE Rm Rb (f := fpot M z b l)
      (fun i hi => (h i hi).mono fun x hx => by
        have e : fpot M z b l i x - soft (-l i x) = l i x + z * i - 4 * π * b * M.g * M.a i x := by
          unfold fpot; rw [← soft_sub]; ring
        rw [e]; exact hx) hi
    exact h1.mono fun x hx => (nn_iff M hl b hi x).1 hx
  · intro h i hi
    exact (h i hi).mono fun x hx => pot_forward M hl hz b h hi hx

/-- In the class the sums in (7.6) converge absolutely in L^∞. -/
theorem pot_abs (i : ℕ) : ∃ m : ℕ → ℝ, Summable m ∧ ∀ j x,
    |conv μ (Bk M i (j+1)) (fun y => Real.log (1 + Real.exp (-l (j+1) y))) x| ≤ m j := by
  obtain ⟨E, hE, Rm, Rb⟩ := hl.R
  exact ⟨maj E i, summable_maj hE i, rowB_sup M (g := fun j x => soft (-l j x)) hE Rm Rb i⟩

theorem Ck_one (j : ℕ) : Ck M 1 (j+1) = M.a (j+1) := by
  funext x
  rw [← s_Bk M (show 1 ≤ j+1 by omega), s_first M (show 1 ≤ j+1 by omega)]

/-- (7.7): P = -z/2 + Σ_j ∫ a_j R_j, with absolute convergence. -/
theorem pressure (hz : z ≤ 0) (b : ℝ)
    (h : ∀ i, 1 ≤ i → ∀ᵐ x ∂μ, l i x = 4 * π * b * M.g * src M.S.s i x +
      KOp μ M.S.s (fun j y => Real.log (1 + Real.exp (l j y))) i x) :
    HasSum (fun j => ∫ x, M.a (j+1) x * Real.log (1 + Real.exp (-l (j+1) x)) ∂μ)
      (pressureTBA μ M.S.s M.a M.g b l + z / 2) := by
  obtain ⟨E, hE, Rm, Rb⟩ := hl.R
  set g : ℕ → X → ℝ := fun j x => soft (-l j x) with hg
  have lg := lx_sup (μ := μ) (g := g) hE Rm Rb
  have h1 : ∀ᵐ x ∂μ, HasSum (fun j => rowB M g 1 j x) (fpot M z b l 1 x + (-1) * g 1 x) := by
    filter_upwards [h 1 le_rfl] with x hx
    have h2 := pot_forward M hl hz b h le_rfl hx
    have e : fpot M z b l 1 x + (-1) * g 1 x = l 1 x + z * (1:ℕ) - 4 * π * b * M.g * M.a 1 x := by
      unfold fpot; simp only [hg]; rw [← soft_sub]; ring
    rw [e]; exact h2
  have h3 := (exch_sup M (g := g) hE Rm Rb 1).hasSum h1 0
  -- the diagonal term
  have h4 : HasSum (fun j => if 1 = j + 1 then conv μ M.S.s (g (j+1)) 0 else 0)
      (conv μ M.S.s (g 1) 0) := by
    have h5 := hasSum_ite_eq 0 (conv μ M.S.s (g 1) 0)
    have e : (fun j => if 1 = j + 1 then conv μ M.S.s (g (j+1)) 0 else 0) =
        fun j => if j = 0 then conv μ M.S.s (g 1) 0 else 0 := funext fun j => by
      by_cases h6 : j = 0
      · subst h6; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h6, ite_eq_right (by omega)]
    rw [e]; exact h5
  have h5 := h3.add h4
  have e1 : (fun j => conv μ M.S.s (rowB M g 1 j) 0 +
      if 1 = j + 1 then conv μ M.S.s (g (j+1)) 0 else 0) =
      fun j => ∫ x, M.a (j+1) x * Real.log (1 + Real.exp (-l (j+1) x)) ∂μ := funext fun j => by
    rw [s_rowB M lg 1 j 0, Ck_one M hl, conv_swap]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [zero_sub, M.a_even]
    rfl
  rw [e1] at h5
  have lf : LX μ (fpot M z b l 1) := by
    obtain ⟨φ, _, _, fb⟩ := fpot_bound M hl hz b
    exact LX.of_ae (fpot_meas M hl b 1 le_rfl) (fb 1 le_rfl)
  have e2 : conv μ M.S.s (fun x => fpot M z b l 1 x + (-1) * g 1 x) 0 + conv μ M.S.s (g 1) 0 =
      pressureTBA μ M.S.s M.a M.g b l + z / 2 := by
    rw [conv_add (ker_s M) lf ((lg 1 le_rfl).smul _), conv_smul]
    have e3 : conv μ M.S.s (fpot M z b l 1) 0 = (conv μ M.S.s (fun y => soft (l 1 y)) 0 +
        (z * (1:ℕ)) * (1/2)) + -(4 * π * b * M.g) * conv μ M.S.s (M.a 1) 0 := by
      unfold fpot
      rw [conv_add (ker_s M) ((lx_soft hl 1 le_rfl).add (LX.of_bm (BM.const _)))
        ((lx_a M hl 1 le_rfl).smul _), conv_add (ker_s M) (lx_soft hl 1 le_rfl) (LX.of_bm (BM.const _)),
        conv_smul M.S.s (M.a 1) (-(4 * π * b * M.g)) 0, conv_const, M.S.half]
    rw [e3]
    unfold pressureTBA
    change _ = conv μ M.S.s (fun y => soft (l 1 y)) 0 - _ + _
    push_cast
    ring
  rw [e2] at h5
  exact h5

end Pot

/-! ### Densities -/

/-- **Theorem 7.1**, equivalence for the densities, Δ ≥ 1.  For integrable T_i, ρ_i with
0 ≤ ρ_i ≤ T_i the equations (7.5), with absolute convergence in L¹, hold if and only if (T - ρ, T) is a
competitor of Section 4.1: T = e₁ s + K H with sup_j ∫H_j < ∞. -/
theorem densities_iff {T ρ : ℕ → X → ℝ} (iT : ∀ i, 1 ≤ i → Integrable (T i) μ)
    (iρ : ∀ i, 1 ≤ i → Integrable (ρ i) μ) (h0 : ∀ i, 1 ≤ i → ∀ᵐ x ∂μ, 0 ≤ ρ i x ∧ ρ i x ≤ T i x) :
    (∀ i, 1 ≤ i → (Summable fun j => ∫ x, |conv μ (Bk M i (j+1)) (ρ (j+1)) x| ∂μ) ∧
      ∀ᵐ x ∂μ, HasSum (fun j => conv μ (Bk M i (j+1)) (ρ (j+1)) x) (M.a i x - T i x)) ↔
    Competitor μ M.S.s (fun j x => T j x - ρ j x) T := by
  have ia : ∀ i, 1 ≤ i → Integrable (M.a i) μ := fun j hj => by
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact M.a_int n
  have lT : ∀ i, 1 ≤ i → LX μ (T i) := fun i hi => LX.of_int (iT i hi)
  have lρ : ∀ i, 1 ≤ i → LX μ (ρ i) := fun i hi => LX.of_int (iρ i hi)
  have la : ∀ i, 1 ≤ i → LX μ (M.a i) := fun i hi => LX.of_int (ia i hi)
  constructor
  · intro h
    have hTa : ∀ i, 1 ≤ i → ∀ᵐ x ∂μ, T i x ≤ M.a i x := by
      intro i hi
      filter_upwards [(h i hi).2] with x hx
      have h1 : 0 ≤ M.a i x - T i x := hx.nonneg fun j => by
        rw [conv_swap]
        refine integral_nonneg_of_ae ?_
        filter_upwards [h0 (j+1) (by omega)] with y hy
        exact mul_nonneg ((ker_Bk M i (j+1)).nonneg _) hy.1
      linarith
    refine ⟨fun j hj => (iT j hj).sub (iρ j hj), fun j hj => ?_, fun j hj => ?_, ⟨1, fun j hj => ?_⟩,
      fun j hj => ?_⟩
    · filter_upwards [h0 j hj] with x hx; linarith [hx.2]
    · filter_upwards [h0 j hj] with x hx; linarith [hx.1]
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      rw [← M.a_mass n]
      refine integral_mono_ae ((iT _ hj).sub (iρ _ hj)) (M.a_int n) ?_
      filter_upwards [hTa _ hj, h0 _ hj] with x h1 h2
      change T (n+1) x - ρ (n+1) x ≤ M.a (n+1) x
      linarith [h2.1]
    · have hE : ∀ i, 1 ≤ i → Exch μ M.S.s (rowB M ρ i) := fun i hi =>
        Exch.of_L1 (ker_s M) (rowB_int M iρ i) (h i hi).1
      filter_upwards [(h j hj).2] with x hx
      have h1 := apply_K M lρ hE (fun i hi => (h i hi).2) hj hx
      have e1 : Kf M (fun i x => M.a i x - T i x) j x = Kf M M.a j x + (-1) * Kf M T j x := by
        rw [← Kf_smul, ← Kf_add M la (fun i hi => (lT i hi).smul (-1)) hj]
        congr 1; funext i y; ring
      have e2 : Kf M (fun i x => T i x - ρ i x) j x = Kf M T j x + (-1) * Kf M ρ j x := by
        rw [← Kf_smul, ← Kf_add M lT (fun i hi => (lρ i hi).smul (-1)) hj]
        congr 1; funext i y; ring
      have lH : ∀ i, 1 ≤ i → LX μ (fun x => T i x - ρ i x) := fun i hi =>
        LX.of_int ((iT i hi).sub (iρ i hi))
      have e3 : KOp μ M.S.s (fun j x => T j x - ρ j x) j x = Kf M (fun j x => T j x - ρ j x) j x :=
        KOp_eq M lH hj x
      rw [e3, e2]
      rw [e1, Kf_a M hj] at h1
      linarith
  · intro C
    obtain ⟨c, hc⟩ := C.mass
    -- the weighted masses of ρ
    have gs : Summable fun j : ℕ => ((j:ℝ)+1) * ∫ x, |ρ (j+1) x| ∂μ := by
      obtain ⟨H', T', C', he⟩ := M.exists_comp C
      obtain ⟨c', _, _, hc'⟩ := C'.exists_limit
      have h1 := (C'.hasSum_mass hc').summable
      refine h1.congr fun j => ?_
      have e4 := Model.mass_congr (H := fun j x => T j x - ρ j x) (T := T) he j
      rw [← e4]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [h0 (j+1) (by omega)] with x hx
      rw [abs_of_nonneg hx.1]; ring
    have fi : ∀ j, 1 ≤ j → Integrable (fun x => M.a j x - (T j x - ρ j x)) μ := fun j hj =>
      (ia j hj).sub ((iT j hj).sub (iρ j hj))
    have fb : ∀ j, 1 ≤ j → ∫ x, |M.a j x - (T j x - ρ j x)| ∂μ ≤ 1 + c := by
      intro j hj
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      have iH := (iT _ hj).sub (iρ _ hj)
      have h1 : ∫ x, |M.a (n+1) x - (T (n+1) x - ρ (n+1) x)| ∂μ ≤
          ∫ x, (M.a (n+1) x + (T (n+1) x - ρ (n+1) x)) ∂μ := by
        refine integral_mono_ae (fi _ hj).abs ((M.a_int n).add iH) ?_
        filter_upwards [C.nonneg _ hj] with x hx
        have := (M.a_pos n x).le
        change |M.a (n+1) x - (T (n+1) x - ρ (n+1) x)| ≤ M.a (n+1) x + (T (n+1) x - ρ (n+1) x)
        rw [abs_le]; constructor <;> linarith
      have h2 := integral_add (M.a_int n) iH
      simp only [Pi.sub_apply] at h2
      rw [h2, M.a_mass] at h1
      linarith [hc (n+1) hj]
    have eqx : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, M.a j x - (T j x - ρ j x) =
        Kf M (fun j x => M.a j x - (T j x - ρ j x)) j x + ρ j x := by
      intro j hj
      filter_upwards [C.eq j hj] with x hx
      have lH : ∀ i, 1 ≤ i → LX μ (fun x => T i x - ρ i x) := fun i hi =>
        LX.of_int ((iT i hi).sub (iρ i hi))
      rw [KOp_eq M lH hj] at hx
      have e1 : Kf M (fun j x => M.a j x - (T j x - ρ j x)) j x =
          Kf M M.a j x + (-1) * Kf M (fun j x => T j x - ρ j x) j x := by
        rw [← Kf_smul, ← Kf_add M la (fun i hi => (lH i hi).smul (-1)) hj]
        congr 1; funext i y; ring
      rw [e1, Kf_a M hj]
      linarith
    intro i hi
    refine ⟨summable_rowB M iρ gs i, ?_⟩
    filter_upwards [eqx i hi] with x hx
    have h1 := compare_L1 M iρ gs fi fb eqx hi hx
    have e : M.a i x - (T i x - ρ i x) - ρ i x = M.a i x - T i x := by ring
    rw [e] at h1
    exact h1

#print axioms potentials_iff
#print axioms pressure
#print axioms densities_iff
end XXZ.AnnalsGibbs.TBA.Axis
end
