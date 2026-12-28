import AnnalsGibbs.ClaudeTBAAxCmp
import Mathlib.Analysis.Normed.Group.Tannery

/-!
A solution of f = K f + g on the half-infinite table is g + Σ_j B_{·j} * g_j, and conversely.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Axis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (M : Model X μ)

/-! ### The common step -/

section Step
variable {g f S : ℕ → X → ℝ} (hg : ∀ j, 1 ≤ j → LX μ (g j)) (hf : ∀ j, 1 ≤ j → LX μ (f j))
  (hS : ∀ j, 1 ≤ j → LX μ (S j)) (hE : ∀ i, 1 ≤ i → Exch μ M.S.s (rowB M g i))
  (hs : ∀ i, 1 ≤ i → ∀ x, HasSum (fun j => rowB M g i j x) (S i x))
include hg hf hS hE hs

theorem delta_eq {i : ℕ} (hi : 1 ≤ i) {x : X} (hx : f i x = Kf M f i x + g i x) :
    f i x - g i x - S i x = Kf M (fun j y => f j y - g j y - S j y) i x := by
  have h1 := apply_K M hg hE (fun i hi => Eventually.of_forall (hs i hi)) hi (hs i hi x)
  have e : (fun j y => f j y - g j y - S j y) = fun j y => (f j y + (-1) * g j y) + (-1) * S j y := by
    funext j y; ring
  rw [e, Kf_add M (fun j hj => (hf j hj).add ((hg j hj).smul (-1))) (fun j hj => (hS j hj).smul (-1)) hi,
    Kf_add M hf (fun j hj => (hg j hj).smul (-1)) hi, Kf_smul, Kf_smul, h1]
  linarith

theorem fin_step (h0 : ∀ i, 1 ≤ i → (fun x => f i x - g i x - S i x) =ᵐ[μ] fun _ => 0) {i : ℕ}
    (hi : 1 ≤ i) {x : X} (hx : f i x = Kf M f i x + g i x) :
    HasSum (fun j => rowB M g i j x) (f i x - g i x) := by
  have h1 := delta_eq M hg hf hS hE hs hi hx
  have h2 : Kf M (fun j y => f j y - g j y - S j y) i x = 0 := by
    rw [Kf_congr_ae M (f' := fun _ _ => 0) h0 hi, Kf_zero]
  rw [h2] at h1
  have e : f i x - g i x = S i x := by linarith
  rw [e]
  exact hs i hi x

end Step

/-! ### Bounded data -/

/-- 1/(j(j+2)) for j = n + 1. -/
def wt (n : ℕ) : ℝ := 1 / (((n:ℝ)+1) * ((n:ℝ)+3))

theorem wt_nonneg (n : ℕ) : 0 ≤ wt n := by unfold wt; positivity

theorem summable_wt : Summable wt := by
  have h1 : Summable fun n : ℕ => 1 / ((n+1:ℕ):ℝ)^2 :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine Summable.of_nonneg_of_le wt_nonneg (fun n => ?_) h1
  unfold wt
  push_cast
  have h2 : (0:ℝ) < (n:ℝ)+1 := by positivity
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- The majorant 2 min(i,j) E/(j(j+2)) of the j-th term in row i. -/
def maj (E : ℝ) (i n : ℕ) : ℝ := 2 * (min i (n+1) : ℕ) * (E * wt n)

theorem maj_nonneg {E : ℝ} (hE : 0 ≤ E) (i n : ℕ) : 0 ≤ maj E i n := by
  have := wt_nonneg n
  unfold maj; positivity

theorem summable_maj {E : ℝ} (hE : 0 ≤ E) (i : ℕ) : Summable (maj E i) := by
  refine Summable.of_nonneg_of_le (maj_nonneg hE i) (fun n => ?_) (summable_wt.mul_left (2 * i * E))
  unfold maj
  have h1 : ((min i (n+1) : ℕ):ℝ) ≤ i := by exact_mod_cast min_le_left _ _
  have h2 := mul_nonneg hE (wt_nonneg n)
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

/-- The row norms Σ_j 2 min(i,j) E/(j(j+2)) are o(i). -/
theorem maj_sublinear {E : ℝ} (hE : 0 ≤ E) :
    Tendsto (fun i : ℕ => (∑' n, maj E i n) / i) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i : ℕ => ∑' n, maj E i n / i) atTop (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun n => 2 * E * wt n)
      (summable_wt.mul_left _) (fun n => ?_) (Eventually.of_forall fun i n => ?_)
    · refine squeeze_zero (fun i => div_nonneg (maj_nonneg hE i n) (Nat.cast_nonneg _)) (fun i => ?_)
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := 2 * ((n:ℝ)+1) * (E * wt n)))
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      unfold maj
      have h2 : ((min i (n+1) : ℕ):ℝ) ≤ n + 1 := by exact_mod_cast min_le_right _ _
      have h3 := mul_nonneg hE (wt_nonneg n)
      nlinarith [mul_le_mul_of_nonneg_right h2 h3]
    · rw [Real.norm_of_nonneg (div_nonneg (maj_nonneg hE i n) (Nat.cast_nonneg _))]
      have h3 := mul_nonneg hE (wt_nonneg n)
      refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by nlinarith) ?_
      unfold maj
      have h2 : ((min i (n+1) : ℕ):ℝ) ≤ i := by exact_mod_cast min_le_left _ _
      nlinarith [mul_le_mul_of_nonneg_right h2 h3]
  rw [tsum_zero] at h1
  refine h1.congr fun i => ?_
  rw [tsum_div_const]

theorem rowB_sup {g : ℕ → X → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (gm : ∀ j, 1 ≤ j → AEStronglyMeasurable (g j) μ)
    (gb : ∀ n, ∀ᵐ x ∂μ, |g (n+1) x| ≤ E * wt n) (i j : ℕ) (x : X) :
    |rowB M g i j x| ≤ maj E i j :=
  (conv_sup (ker_Bk M i (j+1)) (gm (j+1) (by omega)) (gb j) x).trans
    (mul_le_mul_of_nonneg_right (mass_Bk_le M i (j+1)) (mul_nonneg hE (wt_nonneg j)))

theorem meas_tsum {F : ℕ → X → ℝ} (hm : ∀ j, AEStronglyMeasurable (F j) μ) {S : X → ℝ}
    (hS : ∀ᵐ x ∂μ, HasSum (fun j => F j x) (S x)) : AEStronglyMeasurable S μ :=
  aestronglyMeasurable_of_tendsto_ae atTop (f := fun n x => ∑ j ∈ Finset.range n, F j x)
    (fun n => Finset.aestronglyMeasurable_fun_sum _ fun j _ => hm j)
    (hS.mono fun x hx => hx.tendsto_sum_nat)

section Sup
variable {g : ℕ → X → ℝ} {E : ℝ} (hE : 0 ≤ E) (gm : ∀ j, 1 ≤ j → AEStronglyMeasurable (g j) μ)
  (gb : ∀ n, ∀ᵐ x ∂μ, |g (n+1) x| ≤ E * wt n)
include hE gm gb

theorem lx_sup : ∀ j, 1 ≤ j → LX μ (g j) := fun j hj => by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  exact LX.of_ae (gm _ hj) (gb n)

theorem rowB_meas (i j : ℕ) : AEStronglyMeasurable (rowB M g i j) μ :=
  ((lx_sup hE gm gb (j+1) (by omega)).conv (ker_Bk M i (j+1))).1

theorem exch_sup (i : ℕ) : Exch μ M.S.s (rowB M g i) :=
  Exch.of_sup (ker_s M) (rowB_meas M hE gm gb i) (summable_maj hE i) (rowB_sup M hE gm gb i)

theorem hasSum_sup (i : ℕ) (x : X) : HasSum (fun j => rowB M g i j x) (∑' j, rowB M g i j x) :=
  (Summable.of_norm_bounded (summable_maj hE i) fun j => rowB_sup M hE gm gb i j x).hasSum

theorem tsum_sup (i : ℕ) (x : X) : |∑' j, rowB M g i j x| ≤ ∑' j, maj E i j := by
  have h := tsum_of_norm_bounded (f := fun j => rowB M g i j x) (summable_maj hE i).hasSum
    fun j => rowB_sup M hE gm gb i j x
  exact h

/-- f = K f + g with ‖g_j‖_∞ ≤ E/(j(j+2)) and ‖f_j‖_∞ = o(j) gives f = g + Σ_j B_{·j} * g_j, at
every point where the equation holds. -/
theorem compare_sup {f : ℕ → X → ℝ} (fm : ∀ j, 1 ≤ j → AEStronglyMeasurable (f j) μ) {φ : ℕ → ℝ}
    (h0 : ∀ j, 1 ≤ j → 0 ≤ φ j) (hφ : Tendsto (fun j : ℕ => φ j / j) atTop (𝓝 0))
    (fb : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, |f j x| ≤ φ j)
    (heq : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, f j x = Kf M f j x + g j x) {i : ℕ} (hi : 1 ≤ i) {x : X}
    (hx : f i x = Kf M f i x + g i x) : HasSum (fun j => rowB M g i j x) (f i x - g i x) := by
  set S : ℕ → X → ℝ := fun i x => ∑' j, rowB M g i j x with hSd
  have lg := lx_sup (μ := μ) hE gm gb
  have lf : ∀ j, 1 ≤ j → LX μ (f j) := fun j hj => LX.of_ae (fm j hj) (fb j hj)
  have hs : ∀ i, 1 ≤ i → ∀ x, HasSum (fun j => rowB M g i j x) (S i x) := fun i _ x =>
    hasSum_sup M hE gm gb i x
  have Sm : ∀ i, 1 ≤ i → AEStronglyMeasurable (S i) μ := fun i hi =>
    meas_tsum (rowB_meas M hE gm gb i) (Eventually.of_forall (hs i hi))
  have lS : ∀ i, 1 ≤ i → LX μ (S i) := fun i hi =>
    LX.of_ae (Sm i hi) (Eventually.of_forall (tsum_sup M hE gm gb i))
  have hE' : ∀ i, 1 ≤ i → Exch μ M.S.s (rowB M g i) := fun i _ => exch_sup M hE gm gb i
  refine fin_step M lg lf lS hE' hs (fun i hi => ?_) hi hx
  have m0 : ∀ i, 0 ≤ ∑' j, maj E i j := fun i => tsum_nonneg (maj_nonneg hE i)
  have hw : ∀ n, wt n ≤ 1 := fun n => by
    unfold wt
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ n := n.cast_nonneg
    nlinarith
  refine zero_sup M (δ := fun i x => f i x - g i x - S i x)
    (φ := fun j => φ j + E + ∑' n, maj E j n)
    (fun j hj => ((fm j hj).sub (gm j hj)).sub (Sm j hj)) ?_ (fun j hj => ?_)
    (fun j hj => add_nonneg (add_nonneg (h0 j hj) hE) (m0 j)) (fun j hj => ?_) hi
  · have h1 : Tendsto (fun j : ℕ => E / (j:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := (hφ.add h1).add (maj_sublinear hE)
    rw [add_zero, add_zero] at h2
    refine h2.congr fun j => ?_
    rw [add_div, add_div]
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    filter_upwards [fb _ hj, gb n] with x h1 h2
    have h3 := tsum_sup M hE gm gb (n+1) x
    have h4 : |g (n+1) x| ≤ E := h2.trans (by nlinarith [hw n])
    change |f (n+1) x - g (n+1) x - ∑' j, rowB M g (n+1) j x| ≤ _
    rw [abs_le] at h1 h3 h4 ⊢
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]
  · filter_upwards [heq j hj] with x h1
    exact delta_eq M lg lf lS hE' hs hj h1

/-- Conversely Σ_j B_ij * g_j = f_i - g_i for all i gives f = K f + g. -/
theorem converse_sup {f : ℕ → X → ℝ}
    (h : ∀ i, 1 ≤ i → ∀ᵐ x ∂μ, HasSum (fun j => rowB M g i j x) (f i x - g i x)) {i : ℕ} (hi : 1 ≤ i) :
    ∀ᵐ x ∂μ, f i x = Kf M f i x + g i x := by
  have lg := lx_sup (μ := μ) hE gm gb
  have lS : ∀ i, 1 ≤ i → LX μ (fun x => f i x - g i x) := fun i hi =>
    LX.of_ae (meas_tsum (rowB_meas M hE gm gb i) (h i hi)) ((h i hi).mono fun x hx => by
      rw [← hx.tsum_eq]; exact tsum_sup M hE gm gb i x)
  filter_upwards [h i hi] with x hx
  have h1 := apply_K M lg (fun i _ => exch_sup M hE gm gb i) h hi hx
  have h2 := Kf_add M lS lg hi x
  have e : (fun j y => (f j y - g j y) + g j y) = f := by funext j y; ring
  rw [e] at h2
  linarith

end Sup

/-! ### Integrable data -/

theorem Bk_bdd : ∃ A, 0 ≤ A ∧ ∀ i j x, Bk M i j x ≤ A * (min i j : ℕ) := by
  obtain ⟨A, hA⟩ := M.a_bdd
  have hA0 : 0 ≤ A := (M.a_pos 0 0).le.trans (hA 0 0)
  have h1 : ∀ n x, a0 M n x ≤ A := fun n x => by
    cases n with
    | zero => rw [a0_zero]; exact hA0
    | succ n => rw [a0_succ]; exact hA n x
  refine ⟨2 * A, by positivity, fun i j x => ?_⟩
  unfold Bk Plane.trap
  refine (Finset.sum_le_card_nsmul _ _ (2*A) fun l _ => ?_).trans (le_of_eq ?_)
  · have := h1 (gap i j + 2*l) x
    have := h1 (gap i j + 2*(l+1)) x
    simp only
    linarith
  · rw [Finset.card_range, nsmul_eq_mul]; ring

theorem conv_L1_sup {k F : X → ℝ} (hk : Ker μ k) {A : ℝ} (hA : ∀ x, k x ≤ A) (hF : Integrable F μ) (x : X) :
    |conv μ k F x| ≤ A * ∫ y, |F y| ∂μ := by
  refine (conv_abs_le hk F x).trans ?_
  rw [conv_swap, ← integral_const_mul]
  exact integral_mono ((LX.of_int hF.abs).int hk x) (hF.abs.const_mul A) fun y =>
    mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _)

section L1
variable {g : ℕ → X → ℝ} (gi : ∀ j, 1 ≤ j → Integrable (g j) μ)
include gi

theorem rowB_int (i j : ℕ) : Integrable (rowB M g i j) μ :=
  conv_int (ker_Bk M i (j+1)) (gi (j+1) (by omega))

theorem rowB_L1 (i j : ℕ) : ∫ x, |rowB M g i j x| ∂μ ≤
    2 * (min i (j+1) : ℕ) * ∫ x, |g (j+1) x| ∂μ :=
  (conv_L1 (ker_Bk M i (j+1)) (gi (j+1) (by omega))).trans
    (mul_le_mul_of_nonneg_right (mass_Bk_le M i (j+1)) (integral_nonneg fun x => abs_nonneg _))

variable (gs : Summable fun j : ℕ => ((j:ℝ)+1) * ∫ x, |g (j+1) x| ∂μ)
include gs

theorem summable_rowB (i : ℕ) : Summable fun j => ∫ x, |rowB M g i j x| ∂μ := by
  refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => abs_nonneg _) (fun j => ?_)
    (gs.mul_left 2)
  refine (rowB_L1 M gi i j).trans ?_
  have h1 : ((min i (j+1) : ℕ):ℝ) ≤ j + 1 := by exact_mod_cast min_le_right _ _
  have h2 : 0 ≤ ∫ x, |g (j+1) x| ∂μ := integral_nonneg fun x => abs_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

theorem hasSum_L1 (i : ℕ) (x : X) : HasSum (fun j => rowB M g i j x) (∑' j, rowB M g i j x) := by
  obtain ⟨A, hA0, hA⟩ := Bk_bdd M
  refine (Summable.of_norm_bounded (gs.mul_left A) fun j => ?_).hasSum
  refine (conv_L1_sup (ker_Bk M i (j+1)) (hA i (j+1)) (gi (j+1) (by omega)) x).trans ?_
  have h1 : ((min i (j+1) : ℕ):ℝ) ≤ j + 1 := by exact_mod_cast min_le_right _ _
  have h2 : 0 ≤ ∫ x, |g (j+1) x| ∂μ := integral_nonneg fun x => abs_nonneg _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h2) hA0

/-- f = K f + g with Σ_j j ‖g_j‖₁ < ∞ and ‖f_j‖₁ bounded gives f = g + Σ_j B_{·j} * g_j, at every
point where the equation holds. -/
theorem compare_L1 {f : ℕ → X → ℝ} (fi : ∀ j, 1 ≤ j → Integrable (f j) μ) {C : ℝ}
    (fb : ∀ j, 1 ≤ j → ∫ x, |f j x| ∂μ ≤ C)
    (heq : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, f j x = Kf M f j x + g j x) {i : ℕ} (hi : 1 ≤ i) {x : X}
    (hx : f i x = Kf M f i x + g i x) : HasSum (fun j => rowB M g i j x) (f i x - g i x) := by
  set S : ℕ → X → ℝ := fun i x => ∑' j, rowB M g i j x with hSd
  have lg : ∀ j, 1 ≤ j → LX μ (g j) := fun j hj => LX.of_int (gi j hj)
  have lf : ∀ j, 1 ≤ j → LX μ (f j) := fun j hj => LX.of_int (fi j hj)
  have hs : ∀ i, 1 ≤ i → ∀ x, HasSum (fun j => rowB M g i j x) (S i x) := fun i _ x =>
    hasSum_L1 M gi gs i x
  have hSi : ∀ i, 1 ≤ i → Integrable (S i) μ ∧ ∫ x, |S i x| ∂μ ≤ ∑' j, ∫ x, |rowB M g i j x| ∂μ :=
    fun i hi => int_tsum (rowB_int M gi i) (summable_rowB M gi gs i) (Eventually.of_forall (hs i hi))
  have lS : ∀ i, 1 ≤ i → LX μ (S i) := fun i hi => LX.of_int (hSi i hi).1
  have hE' : ∀ i, 1 ≤ i → Exch μ M.S.s (rowB M g i) := fun i _ =>
    Exch.of_L1 (ker_s M) (rowB_int M gi i) (summable_rowB M gi gs i)
  refine fin_step M lg lf lS hE' hs (fun i hi => ?_) hi hx
  have gn : ∀ j, 0 ≤ ∫ x, |g (j+1) x| ∂μ := fun j => integral_nonneg fun x => abs_nonneg _
  have b1 : ∀ i, 1 ≤ i → ∫ x, |S i x| ∂μ ≤ 2 * ∑' j : ℕ, ((j:ℝ)+1) * ∫ x, |g (j+1) x| ∂μ := by
    intro i hi
    refine (hSi i hi).2.trans ?_
    rw [← tsum_mul_left]
    refine (summable_rowB M gi gs i).tsum_le_tsum (fun j => ?_) (gs.mul_left 2)
    refine (rowB_L1 M gi i j).trans ?_
    have h1 : ((min i (j+1) : ℕ):ℝ) ≤ j + 1 := by exact_mod_cast min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h1 (gn j)]
  have b2 : ∀ j, 1 ≤ j → ∫ x, |g j x| ∂μ ≤ ∑' j : ℕ, ((j:ℝ)+1) * ∫ x, |g (j+1) x| ∂μ := by
    intro j hj
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    refine le_trans ?_ (gs.le_tsum n fun j _ => mul_nonneg (by positivity) (gn j))
    have : (0:ℝ) ≤ n := n.cast_nonneg
    nlinarith [gn n]
  refine zero_L1 M (δ := fun i x => f i x - g i x - S i x)
    (C := C + 3 * ∑' j : ℕ, ((j:ℝ)+1) * ∫ x, |g (j+1) x| ∂μ)
    (fun j hj => ((fi j hj).sub (gi j hj)).sub (hSi j hj).1) (fun j hj => ?_) (fun j hj => ?_) hi
  · have h1 : ∫ x, |f j x - g j x - S j x| ∂μ ≤ ∫ x, ((|f j x| + |g j x|) + |S j x|) ∂μ :=
      integral_mono (((fi j hj).sub (gi j hj)).sub (hSi j hj).1).abs
        (((fi j hj).abs.add (gi j hj).abs).add (hSi j hj).1.abs) fun x => by
        have h2 := abs_sub (f j x - g j x) (S j x)
        have h3 := abs_sub (f j x) (g j x)
        simp only
        linarith
    have e1 := integral_add ((fi j hj).abs.add (gi j hj).abs) (hSi j hj).1.abs
    have e2 := integral_add (fi j hj).abs (gi j hj).abs
    simp only [Pi.add_apply] at e1
    rw [e1, e2] at h1
    linarith [fb j hj, b1 j hj, b2 j hj]
  · filter_upwards [heq j hj] with x h1
    exact delta_eq M lg lf lS hE' hs hj h1

end L1

#print axioms compare_sup
#print axioms converse_sup
#print axioms compare_L1
end XXZ.AnnalsGibbs.TBA.Axis
end
