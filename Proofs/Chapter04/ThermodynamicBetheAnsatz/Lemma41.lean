import AnnalsGibbs.ClaudeTBAHalfLine

/-!
Lemma 4.1 with the kernels of (4.1) written out, and the facts about K used in
its proof: positivity, the relation with the simple random walk killed at zero,
K^n 1 → 0, Σ K^n e₁ s = a, G e₁ s = T and the norm bound of G K (1-q).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA

/-- The assertion of Lemma 4.1 for a measure space of rapidities, the kernels s
and a_j, the constant g and the field z.  The functions u and t are l - l⁰ and
T as curves in the bounded continuous functions of the row and the rapidity. -/
def HalfLineStatement {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : X → ℝ) (a : ℕ → X → ℝ) (g z : ℝ) : Prop :=
  ∃ (l T : ℝ → ℕ → X → ℝ) (u t : ℝ → (ℕ × X) →ᵇ ℝ),
    (∀ b, NonlinearTBA μ s g b z (l b) ∧
      ∀ l', NonlinearTBA μ s g b z l' → ∀ j, 1 ≤ j → ∀ x, l' j x = l b j x) ∧
    (∀ b, LinearTBA μ s (fun j x => fill (l b j x)) (T b) ∧
      ∀ T', LinearTBA μ s (fun j x => fill (l b j x)) T' →
        ∀ j, 1 ≤ j → ∀ x, T' j x = T b j x) ∧
    (∀ b j, 1 ≤ j → ∀ x, l b j (-x) = l b j x ∧ T b j (-x) = T b j x) ∧
    (∀ b x, u b (0, x) = 0 ∧ t b (0, x) = 0) ∧
    (∀ b j, 1 ≤ j → ∀ x,
      u b (j, x) = l b j x - Real.log (chi z j * chi z (j+2)) ∧ t b (j, x) = T b j x) ∧
    AnalyticOnNhd ℝ u univ ∧ AnalyticOnNhd ℝ t univ ∧
    (∀ b, HasDerivAt u ((4 * π * g) • t b) b) ∧
    ∀ b j, 1 ≤ j → ∀ x,
      0 < fill (l b j x) * T b j x ∧ fill (l b j x) * T b j x < T b j x ∧ T b j x ≤ a j x ∧
      |l b j x - Real.log (chi z j * chi z (j+2))| ≤ 4 * π * |b| * g * a j x ∧
      HasDerivAt (fun b => l b j x) (4 * π * g * T b j x) b

theorem sLine_one (x : ℝ) : sLine 1 x = 1 / (4 * Real.cosh (π * x / 2)) := by
  unfold sLine
  rw [show π / (2 * 1) * x = π * x / 2 by ring, one_div, mul_inv, mul_one, div_eq_mul_inv, mul_comm]

/-- Lemma 4.1 (lem:halfline) at Δ = 1, on the line with g = 1. -/
theorem lemma_4_1_isotropic (z : ℝ) :
    HalfLineStatement (volume : Measure ℝ) (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 z := by
  have h := lineModel.halfline z
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [hs] at h
  exact h

/-- Lemma 4.1 (lem:halfline) for Δ > 1, on the circle ℝ / 2πℤ with t = arcosh Δ
and g = sinh t.  See `sCirc_coe` and `aCirc_coe` for the kernels. -/
theorem lemma_4_1_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (z : ℝ) :
    HalfLineStatement (volume : Measure Circ) (sCirc (Real.arcosh Δ))
      (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) z :=
  (circleModel Δ hΔ).halfline z

section Operator
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- On functions of the row alone K is the simple symmetric random walk killed at zero. -/
theorem KOp_walk (S : HalfKernel X μ) (c : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    KOp μ S.s (fun i _ => c i) j x = ((if j = 1 then 0 else c (j-1)) + c (j+1)) / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  match n with
  | 0 => rw [KOp_one, S.cv_const]; simp
  | n + 1 =>
    rw [KOp_succ S n (BM.const _) (BM.const _), S.cv_const, S.cv_const]
    simp
    ring

theorem KOp_nonneg (S : HalfKernel X μ) {h : ℕ → X → ℝ} (hb : ∀ i, 1 ≤ i → BM (h i))
    (h0 : ∀ i, 1 ≤ i → ∀ y, 0 ≤ h i y) {j : ℕ} (hj : 1 ≤ j) (x : X) : 0 ≤ KOp μ S.s h j x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  match n with
  | 0 => rw [KOp_one]; exact S.cv_nonneg (h0 2 (by norm_num)) x
  | n + 1 =>
    rw [KOp_succ S n (hb _ (by omega)) (hb _ (by omega))]
    exact add_nonneg (S.cv_nonneg (h0 _ (by omega)) x) (S.cv_nonneg (h0 _ (by omega)) x)

theorem KOp_mono (S : HalfKernel X μ) {h h' : ℕ → X → ℝ} (hb : ∀ i, 1 ≤ i → BM (h i))
    (hb' : ∀ i, 1 ≤ i → BM (h' i)) (hh : ∀ i, 1 ≤ i → ∀ y, h i y ≤ h' i y) {j : ℕ} (hj : 1 ≤ j)
    (x : X) : KOp μ S.s h j x ≤ KOp μ S.s h' j x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  match n with
  | 0 =>
    rw [KOp_one, KOp_one]
    exact S.cv_mono (hb 2 (by norm_num)) (hb' 2 (by norm_num)) (hh 2 (by norm_num)) x
  | n + 1 =>
    rw [KOp_succ S n (hb _ (by omega)) (hb _ (by omega)),
      KOp_succ S n (hb' _ (by omega)) (hb' _ (by omega))]
    exact add_le_add (S.cv_mono (hb _ (by omega)) (hb' _ (by omega)) (hh _ (by omega)) x)
      (S.cv_mono (hb _ (by omega)) (hb' _ (by omega)) (hh _ (by omega)) x)

/-- The bound |K h| ≤ sup |h| over all rows. -/
theorem KOp_abs_le (S : HalfKernel X μ) {h : ℕ → X → ℝ} (hb : ∀ i, 1 ≤ i → BM (h i)) {C : ℝ}
    (hC : ∀ i, 1 ≤ i → ∀ y, |h i y| ≤ C) {j : ℕ} (hj : 1 ≤ j) (x : X) : |KOp μ S.s h j x| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 le_rfl x)
  have hw : ∀ c : ℝ, KOp μ S.s (fun _ _ => c) j x = ((if j = 1 then 0 else c) + c) / 2 := fun c =>
    KOp_walk S (fun _ => c) hj x
  have h1 := KOp_mono S hb (fun _ _ => BM.const C) (fun i hi y => (le_abs_self _).trans (hC i hi y))
    hj x
  have h2 := KOp_mono S (fun _ _ => BM.const (-C)) hb
    (fun i hi y => (neg_le_neg (hC i hi y)).trans (neg_abs_le _)) hj x
  rw [hw] at h1 h2
  rw [abs_le]
  split_ifs at h1 h2 <;> constructor <;> linarith

/-- One step of the weighted operator K q. -/
def KqOp (μ : Measure X) (s : X → ℝ) (q h : ℕ → X → ℝ) : ℕ → X → ℝ :=
  KOp μ s fun i y => q i y * h i y

theorem KqOp_one (μ : Measure X) (s : X → ℝ) : KqOp μ s (fun _ _ => 1) = KOp μ s := by
  funext h i y
  unfold KqOp
  simp only [one_mul]

/-- Iterates on ℕ × X in the notation of the paper. -/
theorem iter_eq (S : HalfKernel X μ) {q F : ℕ × X → ℝ} (hq : BM q) (hF : BM F) (n : ℕ) {j : ℕ}
    (hj : 1 ≤ j) (x : X) : iter S.walk q F n (j, x) =
      (KqOp μ S.s fun i y => q (i, y))^[n] (fun i y => F (i, y)) j x := by
  induction n generalizing j x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have hb := hq.mul (BM.iter (κ := S.walk) hq hF n)
    change ∫ p, q p * iter S.walk q F n p ∂S.walk (m+1, x) = _
    rw [S.integral_walk hb.meas (fun n => HalfKernel.bm_row hb _)]
    exact KOp_congr (fun i hi y => by simp only; rw [ih hi]) hj x

/-- (K^n 1)_j → 0 for every row, uniformly in the rapidity by translation invariance. -/
theorem tendsto_KOp_iterate (S : HalfKernel X μ) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    Tendsto (fun n => (KOp μ S.s)^[n] (fun _ _ => 1) j x) atTop (𝓝 0) := by
  have h1 : BM fun _ : ℕ × X => (1:ℝ) := BM.const 1
  have h := tendsto_iter S.walk_absorbs h1 (fun _ => zero_le_one) (fun _ => le_rfl) h1
    (fun _ => zero_le_one) (fun ω => by
      have := norm_kernel_le (κ := S.walk) zero_le_one (f := fun _ : ℕ × X => (1:ℝ) * 1)
        (fun _ => by simp) ω
      exact (le_abs_self _).trans this) (j, x)
  refine h.congr fun n => ?_
  rw [iter_eq S h1 h1 n hj x, KqOp_one]

end Operator

namespace Model
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (M : Model X μ)

theorem row_bm {F : ℕ → X → ℝ} (hm : ∀ i, 1 ≤ i → Measurable (F i)) {C : ℝ}
    (hC : ∀ i, 1 ≤ i → ∀ x, |F i x| ≤ C) {i : ℕ} (hi : 1 ≤ i) : BM (F i) :=
  ⟨hm i hi, C, hC i hi⟩

/-- (I - K) a = e₁ s. -/
theorem green {j : ℕ} (hj : 1 ≤ j) (x : X) : M.a j x = src M.S.s j x + KOp μ M.S.s M.a j x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  match n with
  | 0 => rw [KOp_one, zero_add, M.first]; simp [src]
  | n + 1 => rw [KOp_succ M.S n (M.a_bm _) (M.a_bm _), M.step]; simp [src]

/-- Σ K^n e₁ s = a. -/
theorem hasSum_a {j : ℕ} (hj : 1 ≤ j) (x : X) :
    HasSum (fun n => (KOp μ M.S.s)^[n] (src M.S.s) j x) (M.a j x) := by
  have h1 : BM fun _ : ℕ × X => (1:ℝ) := BM.const 1
  have h := hasSum_iter (M.table 0).absorbs h1 (fun _ => zero_le_one) (fun _ => le_rfl)
    M.aΩ_bm (M.table 0).a_nonneg M.σΩ_bm (M.table 0).σ_nonneg
    (fun ω => by simp only [one_mul]; exact (M.table 0).green ω) (j, x)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [aΩ_succ] at h
  refine h.congr_fun ?_
  intro n
  rw [show iter (M.table 0).κ (fun _ => 1) M.σΩ n (m+1, x) = _ from
    iter_eq M.S h1 M.σΩ_bm n hj x, KqOp_one]
  rfl

theorem KqOp_congr {s : X → ℝ} {q q' h : ℕ → X → ℝ} (hq : ∀ i, 1 ≤ i → ∀ y, q i y = q' i y) (n : ℕ)
    {j : ℕ} (hj : 1 ≤ j) (x : X) : (KqOp μ s q)^[n] h j x = (KqOp μ s q')^[n] h j x := by
  induction n generalizing j x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact KOp_congr (fun i hi y => by rw [hq i hi, ih hi]) hj x

/-- G e₁ s = T for G = Σ (K q)^n at the solution. -/
theorem hasSum_T (z b : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    HasSum (fun n => (KqOp μ M.S.s (M.q z b))^[n] (src M.S.s) j x) (M.T z b j x) := by
  have h := (M.table z).hasSum_dens (M.β b) (j, x)
  refine h.congr_fun ?_
  intro n
  rw [show iter (M.table z).κ ((M.table z).q (M.β b)) (M.table z).σ n (j, x) = _ from
    iter_eq M.S ((M.table z).q_bm _) M.σΩ_bm n hj x]
  refine KqOp_congr (fun i hi y => ?_) n hj x
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact (M.table_q z b m y).symm

/-- |G K (1-q) f| ≤ sup |f|, with absolute convergence of the series.  No norm
of G on all bounded functions is used. -/
theorem defect_bound (z b : ℝ) {f : ℕ → X → ℝ} (hm : ∀ i, 1 ≤ i → Measurable (f i)) {C : ℝ}
    (hC : ∀ i, 1 ≤ i → ∀ x, |f i x| ≤ C) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    Summable (fun n => |(KqOp μ M.S.s (M.q z b))^[n]
      (KOp μ M.S.s fun i y => (1 - M.q z b i y) * f i y) j x|) ∧
    ∑' n, |(KqOp μ M.S.s (M.q z b))^[n]
      (KOp μ M.S.s fun i y => (1 - M.q z b i y) * f i y) j x| ≤ C := by
  set D := M.table z
  set Q := D.q (M.β b)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 le_rfl x)
  let F : ℕ × X → ℝ := fun p => if p.1 = 0 then 0 else f p.1 p.2
  have hFs : ∀ n y, F (n+1, y) = f (n+1) y := fun n y => by simp [F]
  have hF : BM F := by
    refine ⟨measurable_rows fun n => ?_, C, ?_⟩
    · cases n with
      | zero => simpa [F] using measurable_const
      | succ n => simpa only [hFs] using hm (n+1) (by omega)
    · rintro ⟨n, y⟩
      cases n with
      | zero => simpa [F] using hC0
      | succ n => rw [hFs]; exact hC (n+1) (by omega) y
  have hQ : BM Q := D.q_bm _
  have hQ0 : ∀ y, 0 ≤ Q y := fun y => (D.q_pos _ y).le
  have hQ1 : ∀ y, 0 ≤ 1 - Q y := fun y => sub_nonneg.2 (D.q_lt_one _ y).le
  have h1Q : BM fun y => 1 - Q y := (BM.const (1:ℝ)).sub hQ
  have hd := D.defect_le (M.β b) (j, x)
  have hb1 := h1Q.mul hF
  have hb2 : BM fun ω => ∫ y, (1 - Q y) * F y ∂D.κ ω := hb1.kernel
  have hb3 : BM fun ω => ∫ y, (1 - Q y) ∂D.κ ω := h1Q.kernel
  have hle : ∀ n ω, |iter D.κ Q (fun ω => ∫ y, (1 - Q y) * F y ∂D.κ ω) n ω| ≤
      C * iter D.κ Q (fun ω => ∫ y, (1 - Q y) ∂D.κ ω) n ω := by
    intro n
    induction n with
    | zero =>
      intro ω
      change |∫ y, (1 - Q y) * F y ∂D.κ ω| ≤ C * ∫ y, (1 - Q y) ∂D.κ ω
      rw [← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans (kernel_mono (κ := D.κ) hb1.norm
        ((BM.const C).mul h1Q) (fun y => ?_) ω)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hQ1 y), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hQ1 y)
      obtain ⟨M', hM'⟩ := y
      cases M' with
      | zero => simpa [F] using hC0
      | succ m => rw [hFs]; exact hC (m+1) (by omega) _
    | succ n ih =>
      intro ω
      change |∫ y, Q y * iter D.κ Q (fun ω => ∫ y, (1 - Q y) * F y ∂D.κ ω) n y ∂D.κ ω| ≤
        C * ∫ y, Q y * iter D.κ Q (fun ω => ∫ y, (1 - Q y) ∂D.κ ω) n y ∂D.κ ω
      rw [← integral_const_mul]
      have hi1 := hQ.mul (BM.iter (κ := D.κ) hQ hb2 n)
      have hi2 := (BM.const C).mul (hQ.mul (BM.iter (κ := D.κ) hQ hb3 n))
      refine (abs_integral_le_integral_abs).trans (kernel_mono (κ := D.κ) hi1.norm hi2
        (fun y => ?_) ω)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hQ0 y), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih y) (hQ0 y)
  have hid : ∀ n, iter D.κ Q (fun ω => ∫ y, (1 - Q y) * F y ∂D.κ ω) n (j, x) =
      (KqOp μ M.S.s (M.q z b))^[n] (KOp μ M.S.s fun i y => (1 - M.q z b i y) * f i y) j x := by
    intro n
    have hrow : ∀ i, 1 ≤ i → ∀ y, ∫ p, (1 - Q p) * F p ∂D.κ (i, y) =
        KOp μ M.S.s (fun i y => (1 - M.q z b i y) * f i y) i y := by
      intro i hi y
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [M.table_rows z hb1.meas (fun n => HalfKernel.bm_row hb1 _)]
      refine KOp_congr (fun i hi y => ?_) hi y
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [hFs, show Q (m+1, y) = _ from M.table_q z b m y]
    rw [show iter D.κ Q (fun ω => ∫ y, (1 - Q y) * F y ∂D.κ ω) n (j, x) = _ from
      iter_eq M.S hQ hb2 n hj x]
    have hq' : ∀ i, 1 ≤ i → ∀ y, Q (i, y) = M.q z b i y := fun i hi y => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact M.table_q z b m y
    rw [KqOp_congr hq' n hj x]
    -- the inputs agree on the rows that enter
    have hin : ∀ (n : ℕ) {j : ℕ}, 1 ≤ j → ∀ x, (KqOp μ M.S.s (M.q z b))^[n]
        (fun i y => ∫ p, (1 - Q p) * F p ∂D.κ (i, y)) j x = (KqOp μ M.S.s (M.q z b))^[n]
        (KOp μ M.S.s fun i y => (1 - M.q z b i y) * f i y) j x := by
      intro n
      induction n with
      | zero => exact fun hj x => hrow _ hj x
      | succ n ih =>
        intro j hj x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact KOp_congr (fun i hi y => by rw [ih hi]) hj x
    exact hin n hj x
  have hsum := hd.1.mul_left C
  have hle' := fun n => hle n (j, x)
  simp only [hid] at hle'
  refine ⟨Summable.of_nonneg_of_le (fun n => abs_nonneg _) hle' hsum, ?_⟩
  refine (Summable.tsum_le_tsum hle' (Summable.of_nonneg_of_le (fun n => abs_nonneg _) hle' hsum)
    hsum).trans ?_
  rw [tsum_mul_left]
  exact mul_le_of_le_one_right hC0 hd.2

end Model

#print axioms lemma_4_1_isotropic
#print axioms lemma_4_1_easyAxis
#print axioms KOp_walk
#print axioms tendsto_KOp_iterate
#print axioms Model.hasSum_a
#print axioms Model.hasSum_T
#print axioms Model.defect_bound
end XXZ.AnnalsGibbs.TBA
end
