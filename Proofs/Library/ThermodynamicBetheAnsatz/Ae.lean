import AnnalsGibbs.ClaudeTBAProp43

/-!
Uniqueness in Lemma 4.1 for classes modulo null sets: a solution of (4.2), (4.4) or of (4.3)
that holds only almost everywhere, with essential bounds, agrees almost everywhere with the
solution of Lemma 4.1.  The right sides of the equations are continuous.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

section Statement
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]

/-- (4.2) and (4.4) almost everywhere. -/
structure NonlinearAE (μ : Measure X) (s : X → ℝ) (g b z : ℝ) (l : ℕ → X → ℝ) : Prop where
  meas : ∀ j, 1 ≤ j → AEStronglyMeasurable (l j) μ
  bdd : ∃ C, ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, |l j x - Real.log (chi z j * chi z (j+2))| ≤ C
  eq : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ,
    l j x = 4 * π * b * g * src s j x + KOp μ s (fun i y => Real.log (1 + Real.exp (l i y))) j x

/-- (4.3) almost everywhere, in the essentially bounded functions. -/
structure LinearAE (μ : Measure X) (s : X → ℝ) (q T : ℕ → X → ℝ) : Prop where
  meas : ∀ j, 1 ≤ j → AEStronglyMeasurable (T j) μ
  bdd : ∃ C, ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, |T j x| ≤ C
  eq : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, T j x = src s j x + KOp μ s (fun i y => q i y * T i y) j x

end Statement

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- An essentially bounded function has a bounded measurable representative. -/
theorem exists_clip {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {c C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ x ∂μ, |f x - c| ≤ C) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, |g x - c| ≤ C) ∧ f =ᵐ[μ] g := by
  refine ⟨fun x => max (c - C) (min (c + C) (hf.mk f x)),
    measurable_const.max (measurable_const.min hf.stronglyMeasurable_mk.measurable),
    fun x => ?_, ?_⟩
  · have h1 := le_max_left (c - C) (min (c + C) (hf.mk f x))
    have h2 : max (c - C) (min (c + C) (hf.mk f x)) ≤ c + C :=
      max_le (by linarith) (min_le_left _ _)
    rw [abs_le]
    constructor <;> linarith
  · filter_upwards [hf.ae_eq_mk, hC] with x h1 h2
    rw [abs_le] at h2
    rw [← h1, min_eq_right (by linarith), max_eq_right (by linarith)]

namespace Model
variable (M : Model X μ)

/-- KOp only depends on the classes of the rows. -/
theorem KOp_congr_ae {h h' : ℕ → X → ℝ} (hh : ∀ i, 1 ≤ i → h i =ᵐ[μ] h' i) {j : ℕ} (hj : 1 ≤ j)
    (x : X) : KOp μ M.S.s h j x = KOp μ M.S.s h' j x := by
  unfold KOp
  rw [← M.S.cv_eq_convolution, ← M.S.cv_eq_convolution]
  refine M.cv_congr_ae ?_ x
  by_cases h1 : j = 1
  · filter_upwards [hh (j+1) (by omega)] with y h2
    rw [ite_eq_left h1, ite_eq_left h1, h2]
  · filter_upwards [hh (j+1) (by omega), hh (j-1) (by omega)] with y h2 h3
    rw [ite_eq_right h1, ite_eq_right h1, h2, h3]

theorem KOp_meas {h : ℕ → X → ℝ} (hb : ∀ i, 1 ≤ i → BM (h i)) {j : ℕ} (hj : 1 ≤ j) :
    Measurable (KOp μ M.S.s h j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  cases n with
  | zero =>
    rw [show KOp μ M.S.s h (0+1) = M.S.cv (h 2) from funext fun x => KOp_one M.S h x]
    exact (M.S.cv_continuous (hb 2 (by omega))).measurable
  | succ n =>
    rw [show KOp μ M.S.s h (n+1+1) = fun x => M.S.cv (h (n+1)) x + M.S.cv (h (n+3)) x from
      funext fun x => KOp_succ M.S n (hb _ (by omega)) (hb _ (by omega)) x]
    exact ((M.S.cv_continuous (hb _ (by omega))).add (M.S.cv_continuous (hb _ (by omega)))).measurable

theorem src_meas (j : ℕ) : Measurable (src M.S.s j) := by
  by_cases h : j = 1
  · rw [show src M.S.s j = M.S.s from funext fun x => ite_eq_left h]; exact M.S.cont.measurable
  · rw [show src M.S.s j = fun _ => 0 from funext fun x => ite_eq_right h]; exact measurable_const

theorem src_abs {N : ℝ} (hN0 : 0 ≤ N) (hN : ∀ x, ‖M.S.s x‖ ≤ N) (j : ℕ) (x : X) :
    |src M.S.s j x| ≤ N := by
  by_cases h : j = 1
  · rw [show src M.S.s j x = M.S.s x from ite_eq_left h]; exact hN x
  · rw [show src M.S.s j x = 0 from ite_eq_right h, abs_zero]; exact hN0

theorem KOp_ref (z : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    KOp μ M.S.s (fun i _ => soft (lref z i)) j x = lref z j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  cases n with
  | zero => rw [KOp_one, M.S.cv_const, zero_add, lref_one]
  | succ n => rw [KOp_succ M.S n (BM.const _) (BM.const _), M.S.cv_const, M.S.cv_const, lref_succ z n]; ring

theorem KOp_sub {h h' : ℕ → X → ℝ} (hb : ∀ i, 1 ≤ i → BM (h i)) (hb' : ∀ i, 1 ≤ i → BM (h' i))
    {j : ℕ} (hj : 1 ≤ j) (x : X) :
    KOp μ M.S.s (fun i y => h i y - h' i y) j x = KOp μ M.S.s h j x - KOp μ M.S.s h' j x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  cases n with
  | zero => rw [KOp_one, KOp_one, KOp_one, M.S.cv_sub (hb 2 (by omega)) (hb' 2 (by omega))]
  | succ n =>
    rw [KOp_succ M.S n (hb _ (by omega)) (hb _ (by omega)),
      KOp_succ M.S n (hb' _ (by omega)) (hb' _ (by omega)),
      KOp_succ M.S n ((hb _ (by omega)).sub (hb' _ (by omega)))
        ((hb _ (by omega)).sub (hb' _ (by omega))),
      M.S.cv_sub (hb _ (by omega)) (hb' _ (by omega)),
      M.S.cv_sub (hb _ (by omega)) (hb' _ (by omega))]
    ring

theorem soft_bm {f : X → ℝ} (hf : Measurable f) {c C : ℝ} (h : ∀ x, |f x - c| ≤ C) :
    BM fun y => soft (f y) := by
  refine ⟨continuous_soft.measurable.comp hf, C + |soft c|, fun y => ?_⟩
  have h1 := soft_lipschitz (f y) c
  have h2 := h y
  have h3 := abs_sub_abs_le_abs_sub (soft (f y)) (soft c)
  rw [Real.norm_eq_abs]
  linarith

/-- The right side of (4.2) is a solution in the sense of Lemma 4.1. -/
theorem nonlinear_regular {z b C : ℝ} {k : ℕ → X → ℝ} (hm : ∀ i, 1 ≤ i → Measurable (k i))
    (hC : ∀ i, 1 ≤ i → ∀ x, |k i x - lref z i| ≤ C)
    (hk : ∀ i, 1 ≤ i → k i =ᵐ[μ] fun x => 4 * π * b * M.g * src M.S.s i x +
      KOp μ M.S.s (fun i y => soft (k i y)) i x) :
    NonlinearTBA μ M.S.s M.g b z fun i x => 4 * π * b * M.g * src M.S.s i x +
      KOp μ M.S.s (fun i y => soft (k i y)) i x := by
  have hkb : ∀ i, 1 ≤ i → BM fun y => soft (k i y) := fun i hi => soft_bm (hm i hi) (hC i hi)
  obtain ⟨N, hN0, hN⟩ := M.s_bm.exists_nonneg
  refine ⟨fun i hi => ((M.src_meas i).const_mul _).add (M.KOp_meas hkb hi),
    ⟨|4 * π * b * M.g| * N + C, fun i hi x => ?_⟩, fun i hi x => ?_⟩
  · have h3 : |KOp μ M.S.s (fun i y => soft (k i y)) i x - lref z i| ≤ C := by
      rw [← M.KOp_ref z hi x, ← M.KOp_sub hkb (fun _ _ => BM.const _) hi x]
      exact KOp_abs_le M.S (fun i hi => (hkb i hi).sub (BM.const _))
        (fun i hi y => (soft_lipschitz _ _).trans (hC i hi y)) hi x
    change |4 * π * b * M.g * src M.S.s i x + KOp μ M.S.s (fun i y => soft (k i y)) i x -
      lref z i| ≤ _
    rw [add_sub_assoc]
    refine (abs_add_le _ _).trans (add_le_add ?_ h3)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (M.src_abs hN0 hN i x) (abs_nonneg _)
  · set L : ℕ → X → ℝ := fun i x => 4 * π * b * M.g * src M.S.s i x +
      KOp μ M.S.s (fun i y => soft (k i y)) i x with hL
    have h5 : ∀ i, 1 ≤ i → (fun y => soft (k i y)) =ᵐ[μ] fun y => soft (L i y) := fun i hi =>
      (hk i hi).fun_comp soft
    change 4 * π * b * M.g * src M.S.s i x + KOp μ M.S.s (fun i y => soft (k i y)) i x =
      4 * π * b * M.g * src M.S.s i x + KOp μ M.S.s (fun i y => soft (L i y)) i x
    rw [M.KOp_congr_ae h5 hi x]

/-- A solution of (4.2), (4.4) almost everywhere is the one of Lemma 4.1. -/
theorem nonlinear_ae {z b : ℝ} {l : ℕ → X → ℝ} (h : NonlinearAE μ M.S.s M.g b z l) {j : ℕ}
    (hj : 1 ≤ j) : l j =ᵐ[μ] M.l z b j := by
  obtain ⟨C, hC⟩ := h.bdd
  have hex : ∀ i, ∃ g : X → ℝ, 1 ≤ i → Measurable g ∧ (∀ x, |g x - lref z i| ≤ max C 0) ∧
      l i =ᵐ[μ] g := fun i => by
    by_cases hi : 1 ≤ i
    · obtain ⟨g, hg⟩ := exists_clip (h.meas i hi) (le_max_right C 0)
        ((hC i hi).mono fun x hx => hx.trans (le_max_left _ _))
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose k hk using hex
  have hsoft : ∀ i, 1 ≤ i → (fun y => Real.log (1 + Real.exp (l i y))) =ᵐ[μ]
      fun y => soft (k i y) := fun i hi => (hk i hi).2.2.fun_comp soft
  have hle : ∀ i, 1 ≤ i → l i =ᵐ[μ] fun x => 4 * π * b * M.g * src M.S.s i x +
      KOp μ M.S.s (fun i y => soft (k i y)) i x := fun i hi => by
    filter_upwards [h.eq i hi] with x hx
    rw [hx, M.KOp_congr_ae hsoft hi x]
  have hL := M.nonlinear_regular (b := b) (fun i hi => (hk i hi).1) (fun i hi => (hk i hi).2.1)
    fun i hi => (hk i hi).2.2.symm.trans (hle i hi)
  filter_upwards [hle j hj] with x hx
  rw [hx]
  exact M.nonlinear_unique hL hj x

/-- An essentially bounded solution of (4.3) almost everywhere is the one of Lemma 4.1. -/
theorem linear_ae {z b : ℝ} {q T : ℕ → X → ℝ} (hq : ∀ j, 1 ≤ j → q j =ᵐ[μ] M.q z b j)
    (h : LinearAE μ M.S.s q T) {j : ℕ} (hj : 1 ≤ j) : T j =ᵐ[μ] M.T z b j := by
  obtain ⟨C, hC⟩ := h.bdd
  have hex : ∀ i, ∃ g : X → ℝ, 1 ≤ i → Measurable g ∧ (∀ x, |g x - 0| ≤ max C 0) ∧
      T i =ᵐ[μ] g := fun i => by
    by_cases hi : 1 ≤ i
    · obtain ⟨g, hg⟩ := exists_clip (c := 0) (h.meas i hi) (le_max_right C 0)
        ((hC i hi).mono fun x hx => by rw [sub_zero]; exact hx.trans (le_max_left _ _))
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose k hk using hex
  have hq1 : ∀ i, 1 ≤ i → ∀ y, 0 ≤ M.q z b i y ∧ M.q z b i y ≤ 1 := fun i hi y => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact ⟨(fill_pos _).le, (fill_lt_one _).le⟩
  have hle1 : ∀ i, 1 ≤ i → ∀ y, |M.q z b i y * k i y| ≤ max C 0 := fun i hi y => by
    have h1 := (hk i hi).2.1 y
    rw [sub_zero] at h1
    rw [abs_mul, abs_of_nonneg (hq1 i hi y).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hq1 i hi y).2).trans h1
  have hkb : ∀ i, 1 ≤ i → BM fun y => M.q z b i y * k i y := fun i hi =>
    ⟨(M.q_bm z b i).meas.mul (hk i hi).1, max C 0, hle1 i hi⟩
  have hle : ∀ i, 1 ≤ i → T i =ᵐ[μ] fun x => src M.S.s i x +
      KOp μ M.S.s (fun i y => M.q z b i y * k i y) i x := fun i hi => by
    have h2 : ∀ i, 1 ≤ i → (fun y => q i y * T i y) =ᵐ[μ] fun y => M.q z b i y * k i y :=
      fun i hi => by
        filter_upwards [(hk i hi).2.2, hq i hi] with y h1 h2
        rw [h1, h2]
    filter_upwards [h.eq i hi] with x hx
    rw [hx, M.KOp_congr_ae h2 hi x]
  obtain ⟨N, hN0, hN⟩ := M.s_bm.exists_nonneg
  have hL : LinearTBA μ M.S.s (M.q z b) fun i x => src M.S.s i x +
      KOp μ M.S.s (fun i y => M.q z b i y * k i y) i x := by
    refine ⟨fun i hi => (M.src_meas i).add (M.KOp_meas hkb hi), ⟨N + max C 0, fun i hi x => ?_⟩,
      fun i hi x => ?_⟩
    · exact (abs_add_le _ _).trans (add_le_add (M.src_abs hN0 hN i x)
        (KOp_abs_le M.S hkb hle1 hi x))
    · congr 1
      refine M.KOp_congr_ae (fun i hi => ?_) hi x
      filter_upwards [(hk i hi).2.2.symm.trans (hle i hi)] with y hy
      rw [← hy]
  filter_upwards [hle j hj] with x hx
  rw [hx]
  exact M.linear_unique hL hj x

end Model

/-- Lemma 4.1 at Δ = 1: uniqueness of l and T among the classes modulo null sets. -/
theorem unique_ae_isotropic {z b : ℝ} {l T l' T' : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    (hl' : NonlinearAE volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l')
    (hT' : LinearAE volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l' j x)) T')
    {j : ℕ} (hj : 1 ≤ j) : l' j =ᵐ[volume] l j ∧ T' j =ᵐ[volume] T j := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT hl' hT'
  have h1 := fun j hj => lineModel.nonlinear_ae hl' (j := j) hj
  have h2 := lineModel.linear_ae (fun j hj => (h1 j hj).mono fun x hx => by
    change fill (l' j x) = fill _; rw [hx]) hT' hj
  have h3 := fun x => lineModel.solution_eq hl hT hj x
  exact ⟨(h1 j hj).mono fun x hx => by rw [hx, (h3 x).1], h2.mono fun x hx => by rw [hx, (h3 x).2]⟩

/-- Lemma 4.1 for Δ > 1: uniqueness of l and T among the classes modulo null sets. -/
theorem unique_ae_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {z b : ℝ} {l T l' T' : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    (hl' : NonlinearAE volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l')
    (hT' : LinearAE volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l' j x)) T')
    {j : ℕ} (hj : 1 ≤ j) : l' j =ᵐ[volume] l j ∧ T' j =ᵐ[volume] T j := by
  have h1 := fun j hj => (circleModel Δ hΔ).nonlinear_ae hl' (j := j) hj
  have h2 := (circleModel Δ hΔ).linear_ae (fun j hj => (h1 j hj).mono fun x hx => by
    change fill (l' j x) = fill _; rw [hx]) hT' hj
  have h3 := fun x => (circleModel Δ hΔ).solution_eq hl hT hj x
  exact ⟨(h1 j hj).mono fun x hx => by rw [hx, (h3 x).1], h2.mono fun x hx => by rw [hx, (h3 x).2]⟩

#print axioms unique_ae_isotropic
#print axioms unique_ae_easyAxis
end XXZ.AnnalsGibbs.TBA
end
