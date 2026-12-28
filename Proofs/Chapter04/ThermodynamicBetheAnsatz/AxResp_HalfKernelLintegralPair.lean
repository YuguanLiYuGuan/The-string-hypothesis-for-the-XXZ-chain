import AnnalsGibbs.ClaudeTBAAxSrc
import AnnalsGibbs.ClaudeTBAAxKer
import AnnalsGibbs.ClaudeTBAPot

/-!
Section 4.2 (07_thermal.tex), one additional pair of dimension k + 1, for Δ ≥ 1:
u = K q u + f with f = -2 e_k s(x₀ - ·).  The free potential of e_k s is the kernel C_{jk}, which
gives existence and |u_j| ≤ 2 C_{jk}.  The reciprocity ⟨e₁ s, q G f⟩ = ⟨H, f⟩ follows from the
symmetry of K, and u is real analytic in b in the uniform norm.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology Real ENNReal BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- ∫ F · (s * G) = ∫ G · (s * F) for nonnegative functions. -/
theorem HalfKernel.lintegral_pair (S : HalfKernel X μ) {F G : X → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) :
    ∫⁻ x, F x * ∫⁻ y, G (x - y) ∂S.ν ∂μ = ∫⁻ x, G x * ∫⁻ y, F (x - y) ∂S.ν ∂μ := by
  have hs : Measurable fun p : X × X => ENNReal.ofReal (S.s (p.1 - p.2)) :=
    (S.cont.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have key : ∀ {F G : X → ℝ≥0∞}, Measurable F → Measurable G →
      ∫⁻ x, F x * ∫⁻ y, G (x - y) ∂S.ν ∂μ =
        ∫⁻ x, ∫⁻ y, F x * (ENNReal.ofReal (S.s (x - y)) * G y) ∂μ ∂μ := by
    intro F G hF hG
    refine lintegral_congr fun x => ?_
    have hm : Measurable fun y => ENNReal.ofReal (S.s (x - y)) * G y :=
      (hs.comp (measurable_prodMk_left (x := x))).mul hG
    rw [lintegral_const_mul _ hm]
    congr 1
    have hm2 : Measurable fun y => G (x - y) := hG.comp (measurable_const.sub measurable_id)
    rw [HalfKernel.ν, lintegral_withDensity_eq_lintegral_mul _ S.cont.measurable.ennreal_ofReal hm2,
      ← lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (S.s (x - y)) * G y) x]
    exact lintegral_congr fun y => by simp only [Pi.mul_apply, sub_sub_cancel]
  rw [key hF hG, key hG hF, lintegral_lintegral_swap]
  · refine lintegral_congr fun y => lintegral_congr fun x => ?_
    rw [← S.even (x - y), neg_sub]; ring
  · exact ((hF.comp measurable_fst).mul (hs.mul (hG.comp measurable_snd))).aemeasurable

theorem HalfKernel.lintegral_hop (S : HalfKernel X μ) {G : ℕ × X → ℝ≥0∞} (hG : Measurable G)
    (m : ℕ) (x : X) : ∫⁻ p, G p ∂S.hop m x = ∫⁻ y, G (m, x - y) ∂S.ν := by
  rw [HalfKernel.hop_apply, lintegral_map hG (HalfKernel.hop_meas m x)]

theorem HalfKernel.walk_pairing (S : HalfKernel X μ) {F G : ℕ × X → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) :
    ∫⁻ ω, F ω * ∫⁻ p, G p ∂S.walk ω ∂((Measure.count : Measure ℕ).prod μ) =
      ∑' n, (∫⁻ x, F (n+1, x) * ∫⁻ y, G (n+2, x - y) ∂S.ν ∂μ) +
        ∑' n, (∫⁻ x, F (n+2, x) * ∫⁻ y, G (n+1, x - y) ∂S.ν ∂μ) := by
  have hrow : ∀ {G : ℕ × X → ℝ≥0∞}, Measurable G → ∀ n, Measurable fun y => G (n, y) :=
    fun hG n => hG.comp measurable_prodMk_left
  have hm : Measurable fun ω => F ω * ∫⁻ p, G p ∂S.walk ω :=
    hF.mul (Measurable.lintegral_kernel hG)
  rw [lintegral_prod _ hm.aemeasurable, lintegral_count,
    tsum_eq_zero_add' CompleteLattice.summable, tsum_eq_zero_add' CompleteLattice.summable]
  have h0 : ∫⁻ x, F (0, x) * ∫⁻ p, G p ∂S.walk (0, x) ∂μ = 0 := by
    simp only [HalfKernel.walk_zero, lintegral_zero_measure, mul_zero, lintegral_zero]
  have h1 : ∫⁻ x, F (0+1, x) * ∫⁻ p, G p ∂S.walk (0+1, x) ∂μ =
      ∫⁻ x, F (0+1, x) * ∫⁻ y, G (0+2, x - y) ∂S.ν ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [zero_add, HalfKernel.walk_one, S.lintegral_hop hG]
  have h2 : ∀ n : ℕ, ∫⁻ x, F (n+1+1, x) * ∫⁻ p, G p ∂S.walk (n+1+1, x) ∂μ =
      (∫⁻ x, F (n+2, x) * ∫⁻ y, G (n+1, x - y) ∂S.ν ∂μ) +
        ∫⁻ x, F (n+1+1, x) * ∫⁻ y, G (n+1+2, x - y) ∂S.ν ∂μ := by
    intro n
    have hm : Measurable fun x => ∫⁻ y, G (n+1, x - y) ∂S.ν :=
      Measurable.lintegral_prod_right' (f := fun p : X × X => G (n+1, p.1 - p.2))
        ((hrow hG (n+1)).comp (measurable_fst.sub measurable_snd))
    have hm' : Measurable fun x => F (n+2, x) * ∫⁻ y, G (n+1, x - y) ∂S.ν := (hrow hF (n+2)).mul hm
    rw [← lintegral_add_left hm']
    refine lintegral_congr fun x => ?_
    rw [show n + 1 + 1 = n + 2 from rfl, HalfKernel.walk_succ, lintegral_add_measure,
      S.lintegral_hop hG, S.lintegral_hop hG, mul_add]
  rw [h0, zero_add, h1, tsum_congr h2, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
    tsum_eq_zero_add' (f := fun n : ℕ => ∫⁻ x, F (n+1, x) * ∫⁻ y, G (n+2, x - y) ∂S.ν ∂μ)
      CompleteLattice.summable]
  ring

/-- The operator K is symmetric for the product of counting measure and μ. -/
theorem HalfKernel.walk_symm_pair (S : HalfKernel X μ) {F G : ℕ × X → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) :
    ∫⁻ ω, F ω * ∫⁻ p, G p ∂S.walk ω ∂((Measure.count : Measure ℕ).prod μ) =
      ∫⁻ ω, G ω * ∫⁻ p, F p ∂S.walk ω ∂((Measure.count : Measure ℕ).prod μ) := by
  refine (S.walk_pairing hF hG).trans (Eq.trans ?_ (S.walk_pairing hG hF).symm)
  rw [add_comm]
  have e : ∀ n m : ℕ, ∫⁻ x, F (n, x) * ∫⁻ y, G (m, x - y) ∂S.ν ∂μ =
      ∫⁻ x, G (m, x) * ∫⁻ y, F (n, x - y) ∂S.ν ∂μ := fun n m =>
    S.lintegral_pair (F := fun x => F (n, x)) (G := fun x => G (m, x))
      (hF.comp measurable_prodMk_left) (hG.comp measurable_prodMk_left)
  exact congrArg₂ (· + ·) (tsum_congr fun n => e _ _) (tsum_congr fun n => e _ _)

theorem HalfKernel.walk_symmK (S : HalfKernel X μ) :
    SymmK S.walk ((Measure.count : Measure ℕ).prod μ) :=
  fun _ _ hF hG => S.walk_symm_pair hF hG


namespace Model
open Axis
variable (M : Model X μ)

theorem bm_Ck (i j : ℕ) : BM (Ck M i j) := by
  obtain ⟨N, hN⟩ := (ker_Ck M i j).bdd
  exact ⟨(ker_Ck M i j).cont.measurable, N, fun x => by
    rw [Real.norm_of_nonneg ((ker_Ck M i j).nonneg x)]; exact hN x⟩

theorem cv_shift (f : X → ℝ) (x₀ x : X) :
    M.S.cv (fun y => f (y - x₀)) x = M.S.cv f (x - x₀) := by
  unfold HalfKernel.cv
  congr 1; funext y; exact congrArg f (sub_right_comm x y x₀)

/-- C_{·k} = e_k s + K C_{·k}, translated by x₀. -/
theorem Ck_green (k n : ℕ) (x₀ x : X) : Ck M (n+1) k (x - x₀) =
    (if n + 1 = k then M.S.s (x - x₀) else 0) + KOp μ M.S.s (fun i y => Ck M i k (y - x₀)) (n+1) x := by
  have hc : ∀ f y, conv μ M.S.s f y = M.S.cv f y := fun f y => (M.S.cv_eq_convolution f y).symm
  have hb : ∀ i, BM fun y => Ck M i k (y - x₀) := fun i =>
    ⟨(M.bm_Ck i k).meas.comp (measurable_id.sub measurable_const), (M.bm_Ck i k).bdd.imp
      fun N h y => h _⟩
  have h := s_Bk M (i := k) (j := n+1) (by omega) (x - x₀)
  rw [Ck_symm M (n+1) k, ← h, hc, add_comm]
  simp only [eq_comm (a := k)]
  congr 1
  cases n with
  | zero =>
    rw [KOp_one, M.cv_shift]
    congr 1; funext y
    rw [Bk_C, Ck_symm M 2 k]
    simp [Ck]
  | succ n =>
    rw [KOp_succ M.S n (hb (n+1)) (hb (n+3)), M.cv_shift, M.cv_shift,
      ← M.S.cv_add (M.bm_Ck _ _) (M.bm_Ck _ _)]
    congr 1; funext y
    rw [Bk_C, Ck_symm M (n+1) k, Ck_symm M (n+3) k]

/-- The source e_k s(· - x₀) on the rows. -/
def srcΩ (k : ℕ) (x₀ : X) (p : ℕ × X) : ℝ := if p.1 = k then M.S.s (p.2 - x₀) else 0
/-- Its potential for the free walk. -/
def potΩ (k : ℕ) (x₀ : X) (p : ℕ × X) : ℝ := Ck M p.1 k (p.2 - x₀)

theorem srcΩ_nonneg (k : ℕ) (x₀ : X) (p : ℕ × X) : 0 ≤ M.srcΩ k x₀ p := by
  unfold srcΩ; split_ifs
  · exact (M.S.pos _).le
  · exact le_rfl

theorem srcΩ_cont (k : ℕ) (x₀ : X) : Continuous (M.srcΩ k x₀) := by
  rw [continuous_prod_of_discrete_left]
  intro n
  change Continuous fun y => if n = k then M.S.s (y - x₀) else 0
  split_ifs
  · exact M.S.cont.comp (continuous_id.sub continuous_const)
  · exact continuous_const

theorem srcΩ_bm (k : ℕ) (x₀ : X) : BM (M.srcΩ k x₀) := by
  obtain ⟨N, hN0, hN⟩ := M.s_bm.exists_nonneg
  refine ⟨(M.srcΩ_cont k x₀).measurable, N, fun p => ?_⟩
  unfold srcΩ; split_ifs
  · exact hN _
  · simpa using hN0

theorem potΩ_nonneg (k : ℕ) (x₀ : X) (p : ℕ × X) : 0 ≤ M.potΩ k x₀ p := (ker_Ck M _ _).nonneg _

theorem potΩ_bm (k : ℕ) (x₀ : X) : BM (M.potΩ k x₀) := by
  obtain ⟨N, hN⟩ := M.a_bdd
  refine ⟨measurable_rows fun n => (M.bm_Ck n k).meas.comp (measurable_id.sub measurable_const),
    k * max N 0, fun p => ?_⟩
  rw [Real.norm_of_nonneg (M.potΩ_nonneg k x₀ p)]
  unfold potΩ Ck
  calc _ ≤ ∑ l ∈ Finset.range (min p.1 k), max N 0 :=
        Finset.sum_le_sum fun l _ => (hN _ _).trans (le_max_left _ _)
    _ = (min p.1 k : ℕ) * max N 0 := by simp
    _ ≤ k * max N 0 := mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right _ _)
        (le_max_right _ _)

theorem potΩ_eq {k : ℕ} (hk : 1 ≤ k) (x₀ : X) (p : ℕ × X) :
    M.potΩ k x₀ p = M.srcΩ k x₀ p + ∫ y, M.potΩ k x₀ y ∂M.S.walk p := by
  obtain ⟨n, x⟩ := p
  cases n with
  | zero =>
    rw [M.S.integral_walk_zero]
    simp [potΩ, srcΩ, Ck, show ¬(0 = k) by omega]
  | succ n =>
    rw [M.S.integral_walk (M.potΩ_bm k x₀).meas fun n => HalfKernel.bm_row (M.potΩ_bm k x₀) (n+1)]
    exact M.Ck_green k n x₀ x

/-- A function supported in one row. -/
theorem lintegral_row {F : ℕ × X → ℝ≥0∞} (hF : Measurable F) (k : ℕ)
    (h : ∀ n, n ≠ k → ∀ x, F (n, x) = 0) :
    ∫⁻ p, F p ∂((Measure.count : Measure ℕ).prod μ) = ∫⁻ x, F (k, x) ∂μ := by
  rw [lintegral_prod _ hF.aemeasurable, lintegral_count, tsum_eq_single k fun n hn => by
    simp only [h n hn, lintegral_zero]]

/-- ⟨e₁ s, q V⟩ = ⟨H, e_k s(· - x₀)⟩ for the potential V of e_k s(· - x₀). -/
theorem reciprocity {k : ℕ} (hk : 1 ≤ k) (z b : ℝ) (x₀ : X) {V : ℕ × X → ℝ} (hV : BM V)
    (hs : ∀ ω, HasSum (fun n => iter M.S.walk ((M.table z).q (M.β b)) (M.srcΩ k x₀) n ω) (V ω)) :
    M.S.cv (fun y => M.q z b 1 y * V (1, y)) 0 = M.S.cv (M.H z b k) x₀ := by
  set q := (M.table z).q (M.β b)
  have hq : BM q := (M.table z).q_bm (M.β b)
  have hq0 : ∀ y, 0 ≤ q y := fun y => ((M.table z).q_pos (M.β b) y).le
  have hV0 : ∀ ω, 0 ≤ V ω := fun ω =>
    (hs ω).nonneg fun n => iter_nonneg hq0 (M.srcΩ_nonneg k x₀) n ω
  have hσ0 : ∀ ω, 0 ≤ M.σΩ ω := (M.table z).σ_nonneg
  have hT : BM ((M.table z).dens (M.β b)) := Table.bm_of_bcf _
  have h := green_pair M.S.walk_symmK hq hq0 (M.srcΩ_bm k x₀) (M.srcΩ_nonneg k x₀) M.σΩ_bm hσ0 hs
    ((M.table z).hasSum_dens (M.β b))
  rw [lintegral_row ((M.σΩ_bm.mul hq).mul hV).meas.ennreal_ofReal 1 fun n hn x => by
      simp [σΩ, src, hn],
    lintegral_row (((M.srcΩ_bm k x₀).mul hq).mul hT).meas.ennreal_ofReal k fun n hn x => by
      simp [srcΩ, hn]] at h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e1 : ∀ x, M.σΩ (1, x) * q (1, x) * V (1, x) = M.S.s (0 - x) * (M.q z b 1 x * V (1, x)) := by
    intro x
    rw [M.σΩ_one, zero_sub, M.S.even, show q (1, x) = M.q z b 1 x from M.table_q z b 0 x]; ring
  have e2 : ∀ x, M.srcΩ (n+1) x₀ (n+1, x) * q (n+1, x) * (M.table z).dens (M.β b) (n+1, x) =
      M.S.s (x₀ - x) * M.H z b (n+1) x := by
    intro x
    have h1 : M.srcΩ (n+1) x₀ (n+1, x) = M.S.s (x₀ - x) := by
      rw [← M.S.even (x₀ - x), neg_sub]; simp [srcΩ]
    rw [h1, show q (n+1, x) = M.q z b (n+1) x from M.table_q z b n x, H, T]; ring
  simp only [e1, e2] at h
  have b1 : BM fun x => M.q z b 1 x * V (1, x) := (M.q_bm z b 1).mul (HalfKernel.bm_row hV 1)
  have i1 : Integrable (fun x => M.S.s (0 - x) * (M.q z b 1 x * V (1, x))) μ :=
    LX.int (ker_s M) (LX.of_bm b1) 0
  have i2 : Integrable (fun x => M.S.s (x₀ - x) * M.H z b (n+1) x) μ :=
    LX.int (ker_s M) (LX.of_bm (M.H_bm z b (n+1))) x₀
  have p1 : ∀ x, 0 ≤ M.S.s (0 - x) * (M.q z b 1 x * V (1, x)) := fun x =>
    mul_nonneg (M.S.pos _).le (mul_nonneg (M.q_pos z b 1 x).le (hV0 _))
  have p2 : ∀ x, 0 ≤ M.S.s (x₀ - x) * M.H z b (n+1) x := fun x =>
    mul_nonneg (M.S.pos _).le (M.H_pos z b n x).le
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall p1),
    ← ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall p2),
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg p1) (integral_nonneg p2)] at h
  rw [M.S.cv_swap, M.S.cv_swap]
  simpa only [smul_eq_mul] using h

/-- Bounded solutions of u = f + K (q u) are unique. -/
theorem response_unique (z b : ℝ) {f u u' : ℕ → X → ℝ}
    (hm : ∀ j, 1 ≤ j → Measurable (u j)) (hb : ∃ C, ∀ j, 1 ≤ j → ∀ x, |u j x| ≤ C)
    (hm' : ∀ j, 1 ≤ j → Measurable (u' j)) (hb' : ∃ C, ∀ j, 1 ≤ j → ∀ x, |u' j x| ≤ C)
    (h : ∀ j, 1 ≤ j → ∀ x, u j x = KOp μ M.S.s (fun i y => M.q z b i y * u i y) j x + f j x)
    (h' : ∀ j, 1 ≤ j → ∀ x, u' j x = KOp μ M.S.s (fun i y => M.q z b i y * u' i y) j x + f j x)
    {j : ℕ} (hj : 1 ≤ j) (x : X) : u j x = u' j x := by
  have key : ∀ {u u' : ℕ → X → ℝ}, (∀ j, 1 ≤ j → Measurable (u j)) →
      (∃ C, ∀ j, 1 ≤ j → ∀ x, |u j x| ≤ C) → (∀ j, 1 ≤ j → Measurable (u' j)) →
      (∃ C, ∀ j, 1 ≤ j → ∀ x, |u' j x| ≤ C) →
      (∀ j, 1 ≤ j → ∀ x, u j x = KOp μ M.S.s (fun i y => M.q z b i y * u i y) j x + f j x) →
      (∀ j, 1 ≤ j → ∀ x, u' j x = KOp μ M.S.s (fun i y => M.q z b i y * u' i y) j x + f j x) →
      ∀ n x, u (n+1) x - u' (n+1) x ≤ 0 := by
    intro u u' hm hb hm' hb' h h'
    obtain ⟨C, hC⟩ := hb
    obtain ⟨C', hC'⟩ := hb'
    have b1 : ∀ n, BM (u (n+1)) := fun n => ⟨hm _ (by omega), C, hC _ (by omega)⟩
    have b2 : ∀ n, BM (u' (n+1)) := fun n => ⟨hm' _ (by omega), C', hC' _ (by omega)⟩
    have c1 : ∀ n, BM fun y => M.q z b (n+1) y * u (n+1) y := fun n => (M.q_bm z b _).mul (b1 n)
    have c2 : ∀ n, BM fun y => M.q z b (n+1) y * u' (n+1) y := fun n => (M.q_bm z b _).mul (b2 n)
    have hle : ∀ n x, M.S.cv (fun y => M.q z b (n+1) y * u (n+1) y) x -
        M.S.cv (fun y => M.q z b (n+1) y * u' (n+1) y) x ≤
          M.S.cv (fun y => max (u (n+1) y - u' (n+1) y) 0) x := by
      intro n x
      rw [← M.S.cv_sub (c1 n) (c2 n)]
      refine M.S.cv_mono ((c1 n).sub (c2 n)) ((b1 n).sub (b2 n)).max_zero (fun y => ?_) x
      rw [← mul_sub]
      have q0 := (M.q_pos z b (n+1) y).le
      have q1 := (M.q_lt_one z b (n+1) y).le
      calc M.q z b (n+1) y * (u (n+1) y - u' (n+1) y)
          ≤ M.q z b (n+1) y * max (u (n+1) y - u' (n+1) y) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) q0
        _ ≤ _ := mul_le_of_le_one_left (le_max_right _ _) q1
    refine M.compare (v := fun j x => u j x - u' j x) (C := C + C')
      (fun n => (b1 n).meas.sub (b2 n).meas) (fun n x => ?_) (fun x => ?_) fun n x => ?_
    · have h1 := (abs_le.1 (hC (n+1) (by omega) x)).2
      have h2 := (abs_le.1 (hC' (n+1) (by omega) x)).1
      linarith
    · change u 1 x - u' 1 x ≤ _
      rw [h 1 le_rfl x, h' 1 le_rfl x, KOp_one, KOp_one]
      linarith [hle 1 x]
    · change u (n+2) x - u' (n+2) x ≤ _
      rw [h (n+2) (by omega) x, h' (n+2) (by omega) x, KOp_succ M.S n (c1 n) (c1 (n+2)),
        KOp_succ M.S n (c2 n) (c2 (n+2))]
      linarith [hle n x, hle (n+2) x]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h1 := key hm hb hm' hb' h h' n x
  have h2 := key hm' hb' hm hb h' h n x
  linarith

/-- The response to one additional pair of dimension k + 1 (07_thermal.tex).  For every k ≥ 1,
x₀, z the equation u = K q u + f with f = -2 e_k s(x₀ - ·) has exactly one bounded solution
u = u(b).  It satisfies |u_j| ≤ 2 C_{jk}, is real analytic in b in the uniform norm over all rows
and rapidities, and s*(a_k - a_{k+2}) + ⟨e₁ s, q u⟩ = f_{k+1} = s*(a_k - a_{k+2}) - 2 s*H_k
at x₀. -/
theorem pair_response {k : ℕ} (hk : 1 ≤ k) (z : ℝ) (x₀ : X) :
    ∃ (u : ℝ → ℕ → X → ℝ) (U : ℝ → (ℕ × X) →ᵇ ℝ),
      AnalyticOnNhd ℝ U univ ∧ (∀ b j x, U b (j, x) = u b j x) ∧
      ∀ b, (∀ j, 1 ≤ j → ∀ x, |u b j x| ≤ 2 * Ck M j k (x₀ - x)) ∧
        (∀ j, 1 ≤ j → ∀ x, u b j x = KOp μ M.S.s (fun i y => M.q z b i y * u b i y) j x +
          if j = k then -(2 * M.S.s (x₀ - x)) else 0) ∧
        (∀ u' : ℕ → X → ℝ, (∀ j, 1 ≤ j → Measurable (u' j)) →
          (∃ C, ∀ j, 1 ≤ j → ∀ x, |u' j x| ≤ C) →
          (∀ j, 1 ≤ j → ∀ x, u' j x = KOp μ M.S.s (fun i y => M.q z b i y * u' i y) j x +
            if j = k then -(2 * M.S.s (x₀ - x)) else 0) →
          ∀ j, 1 ≤ j → ∀ x, u' j x = u b j x) ∧
        conv μ M.S.s (fun y => M.a k y - M.a (k+2) y) x₀ +
          conv μ M.S.s (fun y => M.q z b 1 y * u b 1 y) 0 = M.fAx (M.H z b) k x₀ := by
  obtain ⟨V, hVa, hV⟩ := (M.table z).analytic_potential (M.srcΩ_bm k x₀) (M.srcΩ_cont k x₀)
    (M.srcΩ_nonneg k x₀) (M.potΩ_bm k x₀) (M.potΩ_nonneg k x₀) (M.potΩ_eq hk x₀)
  have hc : ∀ f y, conv μ M.S.s f y = M.S.cv f y := fun f y => (M.S.cv_eq_convolution f y).symm
  have hsrc : ∀ x, M.S.s (x - x₀) = M.S.s (x₀ - x) := fun x => by
    rw [← M.S.even (x₀ - x), neg_sub]
  have hbd : ∀ b n x, |-(2 * V (M.β b) (n, x))| ≤ 2 * Ck M n k (x₀ - x) := by
    intro b n x
    have h1 := (hV (M.β b)).2.1 (n, x)
    have h2 : M.potΩ k x₀ (n, x) = Ck M n k (x₀ - x) := by
      unfold potΩ Ck
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← M.a_even _ (x₀ - x), neg_sub]
    rw [h2] at h1
    rw [abs_neg, abs_of_nonneg (by linarith [h1.1])]
    linarith [h1.2]
  have heq : ∀ b j, 1 ≤ j → ∀ x, -(2 * V (M.β b) (j, x)) =
      KOp μ M.S.s (fun i y => M.q z b i y * -(2 * V (M.β b) (i, y))) j x +
        if j = k then -(2 * M.S.s (x₀ - x)) else 0 := by
    intro b j hj x
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have hB : BM (V (M.β b)) := Table.bm_of_bcf _
    have hF : BM fun p => (M.table z).q (M.β b) p * V (M.β b) p := ((M.table z).q_bm _).mul hB
    have h1 := (hV (M.β b)).1 (n+1, x)
    have h2 : ∫ y, (M.table z).q (M.β b) y * V (M.β b) y ∂(M.table z).κ (n+1, x) =
        KOp μ M.S.s (fun i y => (M.table z).q (M.β b) (i, y) * V (M.β b) (i, y)) (n+1) x :=
      M.S.integral_walk hF.meas (fun n => HalfKernel.bm_row hF (n+1)) n x
    have h3 : KOp μ M.S.s (fun i y => (M.table z).q (M.β b) (i, y) * V (M.β b) (i, y)) (n+1) x =
        KOp μ M.S.s (fun i y => M.q z b i y * V (M.β b) (i, y)) (n+1) x :=
      KOp_congr (fun i hi y => by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
        rw [M.table_q]) hj x
    have h4 : KOp μ M.S.s (fun i y => M.q z b i y * -(2 * V (M.β b) (i, y))) (n+1) x =
        -2 * KOp μ M.S.s (fun i y => M.q z b i y * V (M.β b) (i, y)) (n+1) x := by
      have hr : ∀ i, BM fun y => M.q z b (i+1) y * V (M.β b) (i+1, y) := fun i =>
        (M.q_bm z b _).mul (HalfKernel.bm_row hB _)
      have hr' : ∀ i, BM fun y => M.q z b (i+1) y * -(2 * V (M.β b) (i+1, y)) := fun i => by
        have e : (fun y => M.q z b (i+1) y * -(2 * V (M.β b) (i+1, y))) =
            fun y => -2 * (M.q z b (i+1) y * V (M.β b) (i+1, y)) := by funext y; ring
        rw [e]
        exact (BM.const (-2:ℝ)).mul (hr i)
      have e : ∀ i x, M.S.cv (fun y => M.q z b i y * -(2 * V (M.β b) (i, y))) x =
          -2 * M.S.cv (fun y => M.q z b i y * V (M.β b) (i, y)) x := fun i x => by
        rw [← M.S.cv_mul_left]; congr 1; funext y; ring
      cases n with
      | zero => rw [KOp_one, KOp_one, e]
      | succ n => rw [KOp_succ M.S n (hr' n) (hr' (n+2)), KOp_succ M.S n (hr n) (hr (n+2)), e, e]; ring
    rw [h4, ← h3, ← h2, h1]
    unfold srcΩ
    simp only [hsrc]
    split_ifs <;> ring
  refine ⟨fun b j x => -(2 * V (M.β b) (j, x)), fun b => (-2:ℝ) • V (M.β b), ?_, fun b j x => ?_,
    fun b => ⟨fun j _ x => hbd b j x, heq b, fun u' hm hb he j hj x => ?_, ?_⟩⟩
  · exact analyticOnNhd_const.smul (hVa.comp M.analytic_β fun _ _ => mem_univ _)
  · simp
  · have hB : BM (V (M.β b)) := Table.bm_of_bcf _
    obtain ⟨N, hN⟩ := hB.bdd
    refine M.response_unique z b (f := fun j x => if j = k then -(2 * M.S.s (x₀ - x)) else 0) hm hb
      (fun j _ => ((HalfKernel.bm_row hB j).meas.const_mul 2).neg) ⟨2 * N, fun j _ x => ?_⟩ he
      (heq b) hj x
    change |-(2 * V (M.β b) (j, x))| ≤ 2 * N
    rw [abs_neg, abs_mul, abs_two]
    have := hN (j, x)
    rw [Real.norm_eq_abs] at this
    linarith
  · have h1 := M.reciprocity hk z b x₀ (Table.bm_of_bcf _) (hV (M.β b)).2.2
    have h2 : M.S.cv (fun y => M.q z b 1 y * -(2 * V (M.β b) (1, y))) 0 =
        -2 * M.S.cv (fun y => M.q z b 1 y * V (M.β b) (1, y)) 0 := by
      rw [← M.S.cv_mul_left]; congr 1; funext y; ring
    rw [hc, hc, h2, h1]
    unfold fAx
    ring
end Model
#print axioms HalfKernel.walk_symmK
#print axioms Model.pair_response
end XXZ.AnnalsGibbs.TBA
end
