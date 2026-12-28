import AnnalsGibbs.ClaudeTBAHoles
import AnnalsGibbs.ClaudeTBALemma41

/-!
Lemma 4.2 (lem:lower).  At Δ = 1 the holes satisfy H_j ≥ c_K / j² on a compact
set K of rapidities, and at Δ > 1 they satisfy H_j ≥ c / j on the whole circle,
in each case for all large j.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

theorem LinearTBA.congr {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {s : X → ℝ} {q q' T : ℕ → X → ℝ} (h : LinearTBA μ s q T)
    (hq : ∀ i, 1 ≤ i → ∀ y, q i y = q' i y) : LinearTBA μ s q' T :=
  ⟨h.meas, h.bdd, fun j hj x => by
    rw [h.eq j hj x, KOp_congr (fun i hi y => by rw [hq i hi y]) hj x]⟩

namespace Model
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (M : Model X μ)

/-- Any solution of the two equations is the one constructed above. -/
theorem solution_eq {z b : ℝ} {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    l j x = M.l z b j x ∧ T j x = M.T z b j x := by
  have h1 : ∀ i, 1 ≤ i → ∀ y, l i y = M.l z b i y := fun i hi y => M.nonlinear_unique hl hi y
  refine ⟨h1 j hj x, M.linear_unique (hT.congr fun i hi y => ?_) hj x⟩
  rw [h1 i hi y]
  rfl

end Model

section Line

/-- B_k(x) = 2k(k+2) / [π (x² + k²)(x² + (k+2)²)] on the line. -/
theorem line_B {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : lineModel.B k x =
    2 * k * (k + 2) / (π * (x ^ 2 + (k:ℝ) ^ 2) * (x ^ 2 + ((k:ℝ) + 2) ^ 2)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp := Real.pi_pos
  have h1 : 0 < x ^ 2 + (k:ℝ) ^ 2 := by positivity
  have h2 : 0 < x ^ 2 + ((k:ℝ) + 2) ^ 2 := by positivity
  change ((k + 2) * aLine k x - k * aLine ((k+2 : ℕ):ℝ) x) / (2 * (k + 1)) = _
  unfold aLine
  push_cast
  field_simp
  ring

theorem line_B_lower {r : ℝ} {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| ≤ r) :
    2 / (3 * π * (1 + r ^ 2) ^ 2) / (k:ℝ) ^ 2 ≤ lineModel.B k x := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp := Real.pi_pos
  have hx2 : x ^ 2 ≤ r ^ 2 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
  have hr : 0 ≤ r ^ 2 := sq_nonneg r
  have h1 : x ^ 2 + (k:ℝ) ^ 2 ≤ (1 + r ^ 2) * (k:ℝ) ^ 2 := by
    nlinarith [mul_nonneg hr (show 0 ≤ (k:ℝ) ^ 2 - 1 by nlinarith)]
  have h2 : x ^ 2 + ((k:ℝ) + 2) ^ 2 ≤ (1 + r ^ 2) * ((k:ℝ) + 2) ^ 2 := by
    nlinarith [mul_nonneg hr (show 0 ≤ ((k:ℝ) + 2) ^ 2 - 1 by nlinarith)]
  rw [line_B hk]
  calc 2 / (3 * π * (1 + r ^ 2) ^ 2) / (k:ℝ) ^ 2
      ≤ 2 * k * (k + 2) / (π * ((1 + r ^ 2) * (k:ℝ) ^ 2) * ((1 + r ^ 2) * ((k:ℝ) + 2) ^ 2)) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : 0 ≤ 2 * π * (1 + r ^ 2) ^ 2 * (k:ℝ) ^ 2 * ((k:ℝ) + 2) := by positivity
        nlinarith [mul_nonneg h3 (show 0 ≤ (k:ℝ) - 1 by linarith)]
    _ ≤ _ := by gcongr

/-- Lemma 4.2 at Δ = 1. -/
theorem line_lower (z b : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x ∈ K, c / (j:ℝ) ^ 2 ≤ lineModel.H z b j x := by
  obtain ⟨m, hm, h3⟩ := lineModel.exists_row z b
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hm
  set H := lineModel.H z b (p+1)
  have hHpos : ∀ x, 0 < H x := lineModel.H_pos z b p
  have hHb : BM H := lineModel.H_bm z b (p+1)
  have hHi : Integrable ((Icc (-1:ℝ) 1).indicator H) :=
    ((lineModel.H_cont z b (p+1)).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hI : 0 < ∫ u, (Icc (-1:ℝ) 1).indicator H u := by
    rw [integral_pos_iff_support_of_nonneg (indicator_nonneg fun x _ => (hHpos x).le) hHi]
    have : Function.support ((Icc (-1:ℝ) 1).indicator H) = Icc (-1) 1 := by
      rw [support_indicator]
      ext x
      simp [(hHpos x).ne']
    rw [this, Real.volume_Icc]
    norm_num
  set I := ∫ u, (Icc (-1:ℝ) 1).indicator H u
  set c := 2 / (3 * π * (1 + (R+1) ^ 2) ^ 2)
  have hp := Real.pi_pos
  have hc : 0 < c := by positivity
  refine ⟨c * I, mul_pos hc hI, p+2, fun j hj x hx => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hk : 1 ≤ n + 1 := by omega
  have hkR : (0:ℝ) < ((n+1 : ℕ):ℝ) := by positivity
  have h1 := lineModel.H_lower hm h3 (n+1) hk x
  rw [show p + 1 + (n+1) = p + 2 + n by ring] at h1
  refine le_trans ?_ h1
  have h2 : c / ((n+1 : ℕ):ℝ) ^ 2 * I ≤ cnv volume (lineModel.B (n+1)) H x := by
    have e : I = ∫ t, (Icc (-1:ℝ) 1).indicator H (x - t) :=
      (integral_sub_left_eq_self ((Icc (-1:ℝ) 1).indicator H) volume x).symm
    rw [e, ← integral_const_mul, cnv_apply]
    refine integral_mono ((hHi.comp_sub_left x).const_mul _) (cnv_int (lineModel.B_int n) hHb x)
      fun t => ?_
    simp only
    by_cases ht : x - t ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem ht]
      refine mul_le_mul_of_nonneg_right (line_B_lower hk ?_) (hHpos _).le
      have h5 := hR x hx
      rw [Real.norm_eq_abs, abs_le] at h5
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · rw [indicator_of_notMem ht, mul_zero]
      exact mul_nonneg (lineModel.B_pos n t).le (hHpos _).le
  refine le_trans ?_ h2
  have e5 : c / ((n+1 : ℕ):ℝ) ^ 2 * I = c * I / ((n+1 : ℕ):ℝ) ^ 2 := by ring
  rw [e5]
  refine div_le_div_of_nonneg_left (mul_pos hc hI).le (by positivity) ?_
  refine pow_le_pow_left₀ hkR.le ?_ 2
  push_cast
  linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]

/-- Lemma 4.2 (lem:lower) at Δ = 1, for any solution of (4.2)-(4.4). -/
theorem lemma_4_2_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x ∈ K, c / (j:ℝ) ^ 2 ≤ fill (l j x) * T j x := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  obtain ⟨c, hc, j₀, h⟩ := line_lower z b hK
  refine ⟨c, hc, max j₀ 1, fun j hj x hx => ?_⟩
  obtain ⟨e1, e2⟩ := lineModel.solution_eq hl hT ((le_max_right _ _).trans hj) x
  rw [e1, e2]
  exact h j ((le_max_left _ _).trans hj) x hx

end Line

section Circle

/-- a_j = 1/(2π) + O(exp(-j t)) on the circle, uniformly in the rapidity. -/
theorem aCirc_asymp {t : ℝ} (ht : 0 < t) {j : ℕ} (hj : 1 ≤ j) (u : Circ) :
    |aCirc (j * t) u - 1 / (2 * π)| ≤ Real.exp (-t) ^ j / (π * (1 - Real.exp (-t))) := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hy : 0 < (j:ℝ) * t := by positivity
  have hp := Real.pi_pos
  set r := Real.exp (-(j * t)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hrt : r ≤ Real.exp (-t) := Real.exp_le_exp.2 (by nlinarith)
  have ht1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hr1 : r < 1 := hrt.trans_lt ht1
  have hpow : Real.exp (-t) ^ j = r := by rw [← Real.exp_nat_mul, hr]; ring_nf
  have hE : Real.exp (j * t / 2) ^ 2 * r = 1 := by
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
    simp
    ring
  have hE0 := Real.exp_pos (j * t / 2)
  have hinv : (Real.exp (j * t / 2))⁻¹ = Real.exp (j * t / 2) * r :=
    inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← sq]; exact hE)
  have hsinh : Real.sinh (j * t / 2) = Real.exp (j * t / 2) * (1 - r) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
    rw [hinv]; ring
  have hcosh : Real.cosh (j * t / 2) = Real.exp (j * t / 2) * (1 + r) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
    rw [hinv]; ring
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    have h1 := aPer_le hy x
    have h2 := le_aPer hy x
    rw [hsinh, hcosh] at h1 h2
    have e1 : Real.exp (j * t / 2) * (1 + r) / 2 / (Real.exp (j * t / 2) * (1 - r) / 2) =
        1 + 2 * r / (1 - r) := by
      have : 1 - r ≠ 0 := by linarith
      field_simp
      ring
    have e2 : Real.exp (j * t / 2) * (1 - r) / 2 / (Real.exp (j * t / 2) * (1 + r) / 2) =
        1 - 2 * r / (1 + r) := by
      have : 1 + r ≠ 0 := by linarith
      field_simp
      ring
    rw [e1] at h1
    rw [e2] at h2
    have h3 : 2 * r / (1 - r) ≤ 2 * r / (1 - Real.exp (-t)) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have h4 : 2 * r / (1 + r) ≤ 2 * r / (1 - Real.exp (-t)) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith [Real.exp_pos (-t)])
    have e3 : r / (π * (1 - Real.exp (-t))) = 2 * r / (1 - Real.exp (-t)) / (2 * π) := by
      have : 1 - Real.exp (-t) ≠ 0 := by linarith
      field_simp
    change |aPer (j * t) x - 1 / (2 * π)| ≤ _
    rw [hpow, e3, abs_le]
    constructor
    · have : (1 - 2 * r / (1 - Real.exp (-t))) / (2 * π) ≤ aPer (j * t) x := by
        refine le_trans ?_ h2
        gcongr
      rw [sub_div] at this
      linarith
    · have : aPer (j * t) x ≤ (1 + 2 * r / (1 - Real.exp (-t))) / (2 * π) := by
        refine h1.trans ?_
        gcongr
      rw [add_div] at this
      linarith

/-- B_k ≥ 1 / (4π(k+1)) on the whole circle for large k. -/
theorem circ_B_lower {Δ : ℝ} (hΔ : 1 < Δ) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ u, 1 / (4 * π * ((k:ℝ) + 1)) ≤ (circleModel Δ hΔ).B k u := by
  set t := Real.arcosh Δ
  have ht : 0 < t := Real.arcosh_pos hΔ
  have hp := Real.pi_pos
  have ht1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set r := Real.exp (-t)
  have hr0 : 0 < r := Real.exp_pos _
  have habs : |r| < 1 := by rwa [abs_of_pos hr0]
  have hlim : Tendsto (fun k : ℕ => ((k:ℝ) ^ 1 * r ^ k + r ^ k) * (1 / (π * (1 - r)))) atTop
      (𝓝 ((0 + 0) * (1 / (π * (1 - r))))) :=
    ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 habs).add
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs)).mul_const _
  rw [add_zero, zero_mul] at hlim
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds
    (show (0:ℝ) < 1 / (4 * π) by positivity)))
  refine ⟨max k₀ 1, fun k hk u => ?_⟩
  have h1 := hk₀ k ((le_max_left _ _).trans hk)
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have a1 := (abs_le.1 (aCirc_asymp ht hk1 u)).1
  have a2 := (abs_le.1 (aCirc_asymp ht (show 1 ≤ k + 2 by omega) u)).2
  have hpow : r ^ (k+2) ≤ r ^ k := pow_le_pow_of_le_one hr0.le ht1.le (by omega)
  have hq : 0 < π * (1 - r) := mul_pos hp (by linarith)
  have hpow' : r ^ (k+2) / (π * (1 - r)) ≤ r ^ k / (π * (1 - r)) := by gcongr
  have hkR : (0:ℝ) < k := by exact_mod_cast hk1
  set δ := r ^ k / (π * (1 - r))
  have hδ : ((k:ℝ) + 1) * δ ≤ 1 / (4 * π) := by
    refine le_trans (le_of_eq ?_) h1.le
    simp only [δ, pow_one]
    ring
  change _ ≤ (((k:ℝ) + 2) * aCirc (k * t) u - k * aCirc (((k+2 : ℕ):ℝ) * t) u) / (2 * (k + 1))
  rw [le_div_iff₀ (by positivity)]
  have e : 1 / (4 * π * ((k:ℝ) + 1)) * (2 * (k + 1)) = 1 / (2 * π) := by field_simp; norm_num
  rw [e]
  have b1 : ((k:ℝ) + 2) * (1 / (2 * π) - δ) ≤ ((k:ℝ) + 2) * aCirc (k * t) u :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have b2 : (k:ℝ) * aCirc (((k+2 : ℕ):ℝ) * t) u ≤ k * (1 / (2 * π) + δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hkR.le
  have b3 : 1 / (4 * π) = 1 / (2 * π) / 2 := by field_simp; norm_num
  rw [b3] at hδ
  nlinarith

/-- Lemma 4.2 at Δ > 1. -/
theorem circle_lower {Δ : ℝ} (hΔ : 1 < Δ) (z b : ℝ) :
    ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ u, c / (j:ℝ) ≤ (circleModel Δ hΔ).H z b j u := by
  set M := circleModel Δ hΔ
  obtain ⟨m, hm, h3⟩ := M.exists_row z b
  obtain ⟨k₀, hk₀⟩ := circ_B_lower hΔ
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hHpos : ∀ x, 0 < M.H z b (p+1) x := M.H_pos z b p
  have hHb : BM (M.H z b (p+1)) := M.H_bm z b (p+1)
  have hHi : Integrable (M.H z b (p+1)) := hHb.integrable _
  have hI : 0 < ∫ u, M.H z b (p+1) u := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hHpos x).le) hHi]
    have : Function.support (M.H z b (p+1)) = univ := by
      ext x
      simp [(hHpos x).ne']
    rw [this, AddCircle.measure_univ]
    exact ENNReal.ofReal_pos.2 Real.two_pi_pos
  set I := ∫ u, M.H z b (p+1) u
  have hp := Real.pi_pos
  refine ⟨I / (4 * π), by positivity, p + 1 + (k₀ + 1), fun j hj u => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 := M.H_lower hm h3 (k₀ + 1 + n) (by omega) u
  rw [← add_assoc (p+1)] at h1
  refine le_trans ?_ h1
  have h2 : 1 / (4 * π * (((k₀ + 1 + n : ℕ):ℝ) + 1)) * I ≤
      cnv volume (M.B (k₀ + 1 + n)) (M.H z b (p+1)) u := by
    have e : I = ∫ t, M.H z b (p+1) (u - t) :=
      (integral_sub_left_eq_self (M.H z b (p+1)) volume u).symm
    rw [e, ← integral_const_mul, cnv_apply]
    have hB : Integrable (M.B (k₀ + 1 + n)) := by
      rw [show k₀ + 1 + n = k₀ + n + 1 by ring]; exact M.B_int _
    refine integral_mono ((hHi.comp_sub_left u).const_mul _) (cnv_int hB hHb u) fun t => ?_
    exact mul_le_mul_of_nonneg_right (hk₀ _ (by omega) t) (hHpos _).le
  refine le_trans ?_ h2
  rw [div_div, div_mul_eq_mul_div, one_mul]
  refine div_le_div_of_nonneg_left hI.le (by positivity) ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  push_cast
  linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]

/-- Lemma 4.2 (lem:lower) at Δ > 1, for any solution of (4.2)-(4.4).  The bound
holds on the whole circle, hence on every compact set of rapidities. -/
theorem lemma_4_2_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) :
    ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x, c / (j:ℝ) ≤ fill (l j x) * T j x := by
  obtain ⟨c, hc, j₀, h⟩ := circle_lower hΔ z b
  refine ⟨c, hc, max j₀ 1, fun j hj x => ?_⟩
  obtain ⟨e1, e2⟩ := (circleModel Δ hΔ).solution_eq hl hT ((le_max_right _ _).trans hj) x
  rw [e1, e2]
  exact h j ((le_max_left _ _).trans hj) x

end Circle

#print axioms lemma_4_2_isotropic
#print axioms lemma_4_2_easyAxis
#print axioms aCirc_asymp
end XXZ.AnnalsGibbs.TBA
end
