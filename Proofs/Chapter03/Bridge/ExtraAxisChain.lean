import Bridge.ExtraAxisData
import AnnalsGibbs.ClaudeTBATayR3

/-!
All fields of `Column.ChainData` for the column with n temperature pairs and one extra pair, for every weight of the model.

`GrowthR` is the growth of the weight that gives the upper bound of 07_thermal.tex:26 for shifts of modulus at most R; it holds
for the weights u (Δ = 1) and sin u (Δ > 1).  `chainData_pair` gives (3.20)-(3.23), the holomorphy in the displacements and the
upper bound on a ball of displacements.  `pairT_period` is the period of the fused eigenvalues, `LamV_pair` identifies the
function Λ of (3.18) with the leading eigenvalue, and `mixed_pair` its mixed derivative with the one in the displacements of
`AxisPair.shiftDir`.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.ExtraAxis
open StringsIX StringsIX.QtmClose
open Distinct (phi)
open Distinct.ColumnTrace
open XXZ.Bethe
open StringsIX.QtmClose.Expansion
open AxisPair
open Column (Qs two remP)
open ExtraPair (lastFirst lastFirst_last lastFirst_castSucc)

local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

/-! ### Growth of the weight -/

section Growth
variable {W : Q.Weights} {t R : ℝ}

/-- The growth of the weight for shifts of modulus at most R; `Bridge.Growth` is the case R = |η| + 1. -/
def GrowthR (W : Q.Weights) (t : ℝ) (U : ℕ → ℂ → ℝ) (C₀ R : ℝ) : Prop :=
  ∀ (m : ℕ) (y : ℂ), |y.im| ≤ t → 0 ≤ C₀ * U (m+1) y ∧ ∃ g : ℕ → ℝ, (∀ l, 0 < g l) ∧
    (∀ ξ : ℂ, ‖ξ‖ ≤ R → ∀ l : ℕ, l ≤ m → ‖W.s ((ξ - y - m*W.η)/2 + l*W.η)‖ ≤ C₀ * U (m+1) y / 2) ∧
    (∀ l, l < m → ‖W.s ((m-l:ℕ)*W.η)‖ * g l ≤ C₀ * U (m+1) y / 2 * g (l+1)) ∧
    (∀ l, 0 < l → l ≤ m → ‖W.s (l*W.η)‖ * g l ≤ C₀ * U (m+1) y / 2 * g (l-1))

theorem growth_radius {U : ℕ → ℂ → ℝ} {C₀ C : ℝ} (h : Growth W t U C₀) (hU : ∀ D y, 0 ≤ U D y) (hC : C₀ ≤ C)
    (h1 : ∀ (m : ℕ) (y : ℂ), |y.im| ≤ t → ∀ ξ : ℂ, ‖ξ‖ ≤ R → ∀ l : ℕ, l ≤ m →
      ‖W.s ((ξ - y - m*W.η)/2 + l*W.η)‖ ≤ C * U (m+1) y / 2) : GrowthR W t U C R := by
  intro m y hy
  obtain ⟨h0, g, g0, -, g2, g3⟩ := h m y hy
  have hm : C₀ * U (m+1) y ≤ C * U (m+1) y := mul_le_mul_of_nonneg_right hC (hU _ _)
  have hb : ∀ r : ℝ, 0 < r → C₀ * U (m+1) y / 2 * r ≤ C * U (m+1) y / 2 * r := fun r hr =>
    mul_le_mul_of_nonneg_right (by linarith) hr.le
  exact ⟨h0.trans hm, g, g0, h1 m y hy, fun l hl => (g2 l hl).trans (hb _ (g0 _)),
    fun l h2 hl => (g3 l h2 hl).trans (hb _ (g0 _))⟩

theorem growthR_line (hR : 0 ≤ R) : GrowthR Q.rational 1 (fun D y => D + |y.re|) (R+3) R := by
  refine growth_radius growth_line (fun D y => by positivity) (by linarith) fun m y hy ξ hξ l hl => ?_
  have h0 := abs_nonneg y.re
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have e1 : (ξ - y - m * Complex.I)/2 + l * Complex.I = (ξ - y + ((2*l - m : ℝ) : ℂ) * Complex.I)/2 := by push_cast; ring
  have h1 : ‖y‖ ≤ |y.re| + 1 := (Complex.norm_le_abs_re_add_abs_im y).trans (by linarith)
  have hl' : (l:ℝ) ≤ m := by exact_mod_cast hl
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have h2 : ‖((2*l - m : ℝ) : ℂ) * Complex.I‖ ≤ m := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h3 := (norm_add_le (ξ - y) (((2*l - m : ℝ) : ℂ) * Complex.I)).trans (add_le_add (norm_sub_le ξ y) le_rfl)
  change ‖(ξ - y - m * Complex.I)/2 + l * Complex.I‖ ≤ _
  rw [e1, norm_div, Complex.norm_two]
  simp only [Nat.cast_add, Nat.cast_one]
  nlinarith [mul_nonneg hR hm, mul_nonneg hR h0]

theorem growthR_circle (ht : 0 < t) (hR : 0 ≤ R) :
    GrowthR (Q.trigonometric t) t (fun D _ => Real.exp (D * t / 2)) (2 * Real.exp (R+t+1)) R := by
  refine growth_radius (growth_circle ht) (fun D y => (Real.exp_pos _).le) ?_ fun m y hy ξ hξ l hl => ?_
  · have := Real.exp_le_exp.2 (show t + 1 ≤ R + t + 1 by linarith)
    linarith
  have hη : (Q.trigonometric t).η = t * Complex.I := mul_comm _ _
  have e : 2 * Real.exp (R+t+1) * Real.exp (((m+1:ℕ):ℝ) * t / 2) / 2 = Real.exp (R + t + 1 + (m+1) * t / 2) := by
    rw [Real.exp_add (R+t+1)]; push_cast; ring
  rw [hη, e]
  change ‖Complex.sin _‖ ≤ _
  refine (norm_sin_le _).trans (Real.exp_le_exp.2 ?_)
  have hl' : (l:ℝ) ≤ m := by exact_mod_cast hl
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have him : ∀ (r : ℝ), ((r:ℂ) * (t * Complex.I)).im = r * t := fun r => by simp
  have e1 : ((ξ - y - m * (t * Complex.I))/2 + l * (t * Complex.I)).im = (ξ.im - y.im + (2*l - m) * t)/2 := by
    have : (ξ - y - m * (t * Complex.I))/2 + l * (t * Complex.I) = (ξ - y + ((2*l - m : ℝ) : ℂ) * (t * Complex.I))/2 := by
      push_cast; ring
    rw [this, Complex.div_ofNat_im, Complex.add_im, him, Complex.sub_im]
  have h2 := abs_le.1 ((Complex.abs_im_le_norm ξ).trans hξ)
  have h3 := abs_le.1 hy
  have h4 : (2*(l:ℝ) - m) * t ≤ m * t := mul_le_mul_of_nonneg_right (by linarith) ht.le
  have h5 : -(m * t) ≤ (2*(l:ℝ) - m) * t := by nlinarith
  rw [e1, abs_le]
  constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]

end Growth

/-! ### The eigenline on a ball of displacements -/

section Ball
variable {W : Q.Weights} {n m : ℕ} {z x₀ : ℝ} (A : PairLine W n m z x₀)

theorem shift_bound (hm : 0 < m) (η : ℂ) (x₀ : ℝ) {lam : Fin (n+1) → ℂ} (hl : ‖lam‖ < 1) (i : Points (mult (Extra.size n m))) :
    ‖expand (mult (Extra.size n m)) η (centers η (Extra.center n x₀) (lastFirst n lam)) i‖ ≤ |x₀| + (m+1)*‖η‖ + 1 := by
  have h1 : ∀ k, ‖lastFirst n lam k‖ < 1 := fun k => by
    induction k using Fin.lastCases with
    | last => rw [lastFirst_last]; exact (norm_le_pi_norm lam 0).trans_lt hl
    | cast k => rw [lastFirst_castSucc]; exact (norm_le_pi_norm lam k.succ).trans_lt hl
  have h2 : ∀ k, ‖Extra.center n (x₀:ℂ) k‖ ≤ |x₀| := fun k => by
    induction k using Fin.lastCases with
    | last => rw [AxisPair.center_last, Complex.norm_real, Real.norm_eq_abs]
    | cast k => rw [center_cast, norm_zero]; exact abs_nonneg _
  have h3 : ∀ k, Extra.size n m k ≤ m := fun k => by
    induction k using Fin.lastCases with
    | last => rw [AxisPair.size_last]
    | cast k => rw [size_cast]; exact hm
  obtain ⟨⟨k, b⟩, r⟩ := i
  have hr : (r.val:ℝ) + 1 ≤ (Extra.size n m k : ℝ) := by exact_mod_cast r.isLt
  have hs : (Extra.size n m k : ℝ) ≤ m := by exact_mod_cast h3 k
  have hr0 : (0:ℝ) ≤ r.val := Nat.cast_nonneg _
  have h4 : ‖centers η (Extra.center n (x₀:ℂ)) (lastFirst n lam) (k, b)‖ ≤ |x₀| + (‖η‖ + 1) := by
    have h5 : ‖η + lastFirst n lam k / 2‖ ≤ ‖η‖ + 1 := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_div, Complex.norm_two]
      linarith [h1 k]
    refine (norm_add_le _ _).trans (add_le_add (h2 k) ?_)
    split_ifs
    · rwa [norm_neg]
    · exact h5
  have h6 : ‖(2*(r.val:ℂ) + 1 - (Extra.size n m k : ℂ)) * η‖ ≤ m * ‖η‖ := by
    have e : (2*(r.val:ℂ) + 1 - (Extra.size n m k : ℂ)) = ((2*(r.val:ℝ) + 1 - (Extra.size n m k : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [norm_mul, e, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  refine (norm_add_le _ _).trans ((add_le_add h4 h6).trans (le_of_eq ?_))
  ring

theorem pair_ball (hW : Physical W) (hw : W.s W.η ≠ 0) (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > 0, ∃ M : ℝ, 1 ≤ M ∧
    ∀ lam ∈ Metric.ball (0 : Fin (n+1) → ℂ) ρ, ‖lam‖ < δ ∧ ‖lam‖ < 1 ∧ (pairB A lam).Line W z ∧
      (∀ u, AnalyticAt ℂ (fun b => A.w b u) (lastFirst n lam)) ∧ ∀ u, ‖A.w (lastFirst n lam) u‖ ≤ M := by
  have hs : Tendsto (lastFirst n) (𝓝 0) (𝓝 0) := (lastFirst n).continuous.tendsto' 0 0 (map_zero _)
  have hn : Tendsto (fun lam : Fin (n+1) → ℂ => ‖lam‖) (𝓝 0) (𝓝 0) := continuous_norm.tendsto' 0 0 norm_zero
  have h1 : ∀ᶠ lam in 𝓝 0, (pairB A lam).Line W z :=
    hs.eventually (A.simple.mono fun b hb => col_line hW hw (Extra.positive n hm) hb)
  have h2 : ∀ᶠ lam in 𝓝 0, ∀ u, AnalyticAt ℂ (fun b => A.w b u) (lastFirst n lam) :=
    hs.eventually (eventually_all.2 fun u => (analyticAt_pi_iff.1 A.analytic u).eventually_analyticAt)
  have h3 : ∀ᶠ lam in 𝓝 0, ∀ u, ‖A.w (lastFirst n lam) u‖ ≤ 1 + ∑ u, ‖A.w 0 u‖ :=
    hs.eventually (eventually_all.2 fun u => by
      have h : ∀ᶠ b in 𝓝 (0 : Variables (n+1)), ‖A.w b u‖ < ‖A.w 0 u‖ + 1 :=
        (analyticAt_pi_iff.1 A.analytic u).continuousAt.norm.eventually_lt continuousAt_const (by simp)
      filter_upwards [h] with b hb
      have h' : ‖A.w 0 u‖ ≤ ∑ u, ‖A.w 0 u‖ :=
        Finset.single_le_sum (f := fun u => ‖A.w 0 u‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ u)
      change ‖A.w b u‖ ≤ 1 + ∑ u, ‖A.w 0 u‖
      linarith)
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1
    ((hn.eventually_lt_const hδ).and ((hn.eventually_lt_const one_pos).and (h1.and (h2.and h3))))
  refine ⟨ρ, hρ, 1 + ∑ u, ‖A.w 0 u‖, ?_, h⟩
  have := Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) => norm_nonneg (A.w 0 u)
  linarith

theorem pairT_succ (r : ℕ) (lam : Fin (n+1) → ℂ) (y : ℂ) : pairT A (r+1) lam y = column W z
    (expand (mult (Extra.size n m)) W.η (centers W.η (Extra.center n x₀) (lastFirst n lam)))
    (blocks (mult (Extra.size n m)) (pairs (n+1))) r y (lift (mult (Extra.size n m)) (A.w (lastFirst n lam)))
    (unpack (mult (Extra.size n m)) (distinguished (Extra.size n m))) := Frame.succ _ W z r y

theorem pairT_analytic (D : ℕ) {lam : Fin (n+1) → ℂ} (h : ∀ u, AnalyticAt ℂ (fun b => A.w b u) (lastFirst n lam)) (y : ℂ) :
    AnalyticAt ℂ (fun p : (Fin (n+1) → ℂ) × ℂ => pairT A D p.1 p.2) (lam, y) := by
  match D with
  | 0 =>
    have : (fun p : (Fin (n+1) → ℂ) × ℂ => pairT A 0 p.1 p.2) = fun _ => 0 := funext fun p => Frame.zero _ _ _ _
    rw [this]; exact analyticAt_const
  | r+1 =>
    have h1 : AnalyticAt ℂ (fun p : (Fin (n+1) → ℂ) × ℂ => lastFirst n p.1) (lam, y) :=
      ((lastFirst n).analyticAt lam).comp (f := Prod.fst) (x := (lam, y)) analyticAt_fst
    have h2 := column_analytic W z (blocks (mult (Extra.size n m)) (pairs (n+1))) r
      (ξ := fun p : (Fin (n+1) → ℂ) × ℂ =>
        expand (mult (Extra.size n m)) W.η (centers W.η (Extra.center n x₀) (lastFirst n p.1)))
      (y := Prod.snd) (w := fun p => lift (mult (Extra.size n m)) (A.w (lastFirst n p.1)))
      (fun i => (AnalyticAt.comp (g := fun b => centers W.η (Extra.center n x₀) b i.1)
        (f := fun p : (Fin (n+1) → ℂ) × ℂ => lastFirst n p.1) (x := (lam, y))
        (centers_analytic W.η (Extra.center n x₀) (lastFirst n lam) i.1) h1).add analyticAt_const) analyticAt_snd
      (fun u => AnalyticAt.comp (g := fun b => A.w b (coords (mult (Extra.size n m)) u))
        (f := fun p : (Fin (n+1) → ℂ) × ℂ => lastFirst n p.1) (x := (lam, y)) (h _) h1)
      (unpack (mult (Extra.size n m)) (distinguished (Extra.size n m)))
    exact h2.congr (Eventually.of_forall fun p => (pairT_succ A r p.1 p.2).symm)

/-- If s(u - c) = -s(u), then every 𝒯_D has the period 2c. -/
theorem pairT_period {c : ℂ} (hc : ∀ u, W.s (u - c) = - W.s u) (D : ℕ) (lam : Fin (n+1) → ℂ) (y : ℂ) :
    pairT A D lam (y + 2*c) = pairT A D lam y := by
  match D with
  | 0 => exact (Frame.zero _ _ _ _).trans (Frame.zero _ _ _ _).symm
  | r+1 =>
    rw [pairT_succ, pairT_succ, column_flip hc, line_length, pow_mul, neg_one_sq, one_pow, one_mul]

end Ball

/-! ### The chain data -/

section Chain
variable {W : Q.Weights} {n m : ℕ} {z x₀ : ℝ} (A : PairLine W n m z x₀)

theorem pairB_zero : pairB A 0 =
    pairFrame (Extra.size n m) W.η (Extra.center n x₀) 0 (tensorF W.s (Extra.size n m) W.η) := by
  unfold pairB
  rw [map_zero, A.init]

/-- **(3.20)-(3.23) for n temperature pairs and one extra pair**: every field of `Column.ChainData`, for a weight with the growth
`GrowthR` and an extra pair whose zeros are apart from those of the temperature pairs. -/
theorem chainData_pair {ϕ : ℂ → ℂ} {t : ℝ} (hϕ : ϕ = phi W) (hη : t * Complex.I = W.η) {U : ℕ → ℂ → ℝ} {C₀ : ℝ}
    (hW : Physical W) (hw : W.s W.η ≠ 0) (hm : 0 < m) (hr : ∀ j, j < m → W.s (((m-j:ℕ):ℂ)*W.η) ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (ha : Apart (phi W) x₀ δ) (hU : GrowthR W t U C₀ (|x₀| + (m+1)*‖W.η‖ + 1)) : ∃ ρ : ℝ,
      Column.ChainData ϕ t z (Fin.cons m fun _ => 1 : Fin (n+1) → ℕ) (Fin.cons x₀ fun _ => 0) U ρ (pairT A) (pairR A) := by
  obtain ⟨ρ, hρ, M, hM, h⟩ := pair_ball A hW hw hm hδ
  have spec := fun lam hl D hD => pairR_spec (D := D) hW hw hm ha (h lam hl).1 (h lam hl).2.2.1 hD
  subst hϕ
  refine ⟨ρ, hρ, fun lam hl y => ?_, fun lam hl D hD y => ?_, fun lam hl D hD y => ?_, fun lam hl D hD => (spec lam hl D hD).1,
    fun D hD y => ?_, fun D hD y lam hl => ?_, fun D hD p hp => ?_, M * C₀, fun D hD lam hl y hy => ?_⟩
  · rw [hη, remP_pair, pairT_one (h lam hl).2.2.1]
    rfl
  · rw [hη]
    exact fusion_one (h lam hl).2.2.1 hW hw D (by omega) y
  · rw [hη]
    exact (spec lam hl D hD).2 y
  · have h1 := (h 0 (Metric.mem_ball_self hρ)).2.2.1
    have h2 : pairT A D 0 y = (pairFrame (Extra.size n m) W.η (Extra.center n x₀) 0
        (tensorF W.s (Extra.size n m) W.η)).q W z D y := by unfold pairT; rw [pairB_zero]
    rw [pairB_zero] at h1
    rw [h2, line_vacuum hW hw (Extra.positive n hm) (size_regular hw hr) h1 hD y, hη]
    refine congrArg _ (Eq.symm ?_)
    exact ExtraPair.extra_prod (n := n) (m := m) (k := m) (u := x₀) (x₀ := x₀)
      (fun d ζ _ => Qs (phi W) W.η d (ζ - y + D * W.η) * Qs (phi W) W.η d (ζ - y - D * W.η))
      (fun k x _ => Qs (phi W) W.η k (x - y + D * W.η) * Qs (phi W) W.η k (x - y - D * W.η)) 0 rfl
      (fun c => by rw [Complex.ofReal_zero])
  · exact ((pairT_analytic A D (h lam hl).2.2.2.1 y).comp (f := fun l => (l, y))
      (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
  · exact (pairT_analytic A D (h p.1 hp.1).2.2.2.1 p.2).continuousAt.continuousWithinAt
  · obtain ⟨r, rfl⟩ : ∃ r, D = r+1 := ⟨D-1, by omega⟩
    obtain ⟨h0, g, g0, g1, g2, g3⟩ := hU r y hy
    have h2 := column_bound (W := W) (z := z)
      (ξ := expand (mult (Extra.size n m)) W.η (centers W.η (Extra.center n x₀) (lastFirst n lam)))
      (a := blocks (mult (Extra.size n m)) (pairs (n+1))) (y := y) h0 (zero_le_one.trans hM) g0
      (w := lift (mult (Extra.size n m)) (A.w (lastFirst n lam))) (fun u => (h lam hl).2.2.2.2 _)
      (fun i _ l hl' => g1 _ (shift_bound hm W.η x₀ (h lam hl).2.1 i) l hl') g2 g3
      (unpack (mult (Extra.size n m)) (distinguished (Extra.size n m)))
    rw [pairT_succ]
    refine h2.trans ?_
    rw [trace_chi, line_length, Extra.mass_eq]
    refine mul_le_mul_of_nonneg_left ?_ (chi_pos z hD).le
    have e : ∑ ν, (Fin.cons m fun _ => 1 : Fin (n+1) → ℕ) ν = n + m := by
      rw [Fin.sum_univ_succ]; simp [add_comm]
    rw [e, mul_assoc, mul_pow M, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hM (by omega)) (pow_nonneg h0 _)

/-! ### The leading eigenvalue -/

/-- The function Λ of (3.18), as defined in `Column.LamV`, is the leading eigenvalue. -/
theorem LamV_pair (lam : Fin (n+1) → ℂ) : Column.LamV (phi W) W.η (Fin.cons m fun _ => 1 : Fin (n+1) → ℕ) (Fin.cons x₀ fun _ => 0)
    (pairR A) lam = A.value (lastFirst n lam) := by
  have h2 : pairR A 2 lam = fun y => rawF W.s (mult (Extra.size n m)) W.η z
      (centers W.η (Extra.center n x₀) (lastFirst n lam)) (pairs (n+1)) y (A.w (lastFirst n lam))
      (distinguished (Extra.size n m)) := ite_eq_left rfl
  unfold Column.LamV
  rw [h2, PairLine.value, colF, Pi.smul_apply, smul_eq_mul, denF_prod, div_eq_inv_mul]
  refine congrArg (·⁻¹ * _) ?_
  exact ExtraPair.extra_prod (n := n) (m := m) (k := m) (u := x₀) (x₀ := x₀)
    (fun d ζ _ => phi W (ζ + (d + 1 : ℕ) * W.η) * phi W (ζ - (d + 1 : ℕ) * W.η))
    (fun k x _ => phi W (x + (k + 1 : ℕ) * W.η) * phi W (x - (k + 1 : ℕ) * W.η)) 0 rfl
    (fun c => by rw [Complex.ofReal_zero])

theorem shiftDir_eq {η' : ℂ} (h : Complex.sinh η' = W.s W.η) (n : ℕ) : Extra.displacement η' n = shiftDir W n := by
  funext i
  unfold Extra.displacement shiftDir
  rw [h]

/-- **∂_{β_1}⋯∂_{β_n}∂_λ log Λ at zero**: the mixed derivative of (3.19) in the displacements `Column.disp` is the one of the
leading eigenvalue in the displacements `shiftDir`. -/
theorem mixed_pair (hW : Physical W) (hA : A.value 0 = character z) {g : ℝ} (hg : Complex.I * g = W.s W.η) :
    Taylor.mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (Column.LamV (phi W) W.η (Fin.cons m fun _ => 1)
      (Fin.cons x₀ fun _ => 0) (pairR A) (Column.disp g w))) =
        Jets.mixed (shiftDir W n) Finset.univ (fun l => Complex.log (A.value l)) 0 := by
  obtain ⟨v, hv⟩ := Complex.sin_surjective (g:ℂ)
  have hs : Complex.sinh (v * Complex.I) = W.s W.η := by rw [Complex.sinh_mul_I, hv, mul_comm, hg]
  have h1 : A.value 0 ∈ Complex.slitPlane := by
    have e : A.value 0 = ((2 * Real.cosh (z/2) : ℝ) : ℂ) := by rw [hA]; unfold character; push_cast; rfl
    rw [e]
    exact Complex.ofReal_mem_slitPlane.2 (by have := Real.cosh_pos (z/2); positivity)
  have h2 := ExtraPair.mixed_extra (v * Complex.I) ((A.value_analytic hW).clog h1)
  rw [shiftDir_eq hs, hs] at h2
  rw [← h2]
  refine congrArg _ (funext fun w => ?_)
  have e : Column.disp g w = ExtraPair.scaleL (2 * W.s W.η) n w := by
    rw [ExtraPair.scaleL_apply, ← hg, ← mul_assoc]
    rfl
  rw [LamV_pair, e]

end Chain

#print axioms growthR_line
#print axioms growthR_circle
#print axioms pairT_period
#print axioms chainData_pair
#print axioms LamV_pair
#print axioms mixed_pair
end XXZ.AnnalsGibbs.TBA.Bridge.ExtraAxis
end
