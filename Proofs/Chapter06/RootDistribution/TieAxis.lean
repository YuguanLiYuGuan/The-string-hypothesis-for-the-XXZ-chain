import Original56.Corner
import Original56.AxisLaw
import AnnalsGibbs.ClaudeTBATie
import AnnalsGibbs.ClaudeTBAMomEx

/-!
The edges near a tie for Δ ≥ 1 (13b_precision.tex:91-99, 121-146).

`vertex_eq`, `vertex_zero`: V((j-1)t+y) - V((j+1)t+y) by the functions I_j, from (5.3) and V(-y) = V(y).  `psA_eq`: the
difference of the edges ∓jt+y is the exponent of |Ψ_U|.  `vertex_corner_isotropic`, `vertex_corner_easyAxis`: the difference of
the potentials at the two vertices of the edge j is harmonic off the line y = 0, and its normal derivative jumps by 2πρ_j.
`flat_isotropic`, `flat_easyAxis`: the difference of the edges ±jt+y is harmonic, zero for y = 0, and has the normal derivative
2πT_j. Both regimes are treated together: `TieData` lists what the proofs use, `tieData_line` and `tieData_circ` prove it at the
solution of (4.2)-(4.4).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Axis LogQuad
open scoped LogQuad

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {𝓜 : Model X μ} {Γ : Chars X μ} {h : Heights 𝓜 Γ} {H T : ℕ → X → ℝ} {V : X → ℝ → ℝ} {c : ℝ → X}

/-- (5.3) with the functions I_{m+1}: V(mt+y) - V(mt-y) = I_{m+1}(x,y) for |y| < t, m ≥ 0. -/
theorem pot_IM (P : h.Pot H V) (hH : ∀ n, BM (H (n+1))) (m : ℕ) (x : X) {y : ℝ} (hy : |y| < h.t) :
    V x ((m:ℝ) * h.t + y) - V x ((m:ℝ) * h.t - y) = h.IM H (m+1) x y := by
  rcases m with _ | n
  · show _ = (0:ℝ)
    rw [Nat.cast_zero, zero_mul, zero_add, zero_sub, P.even x y, sub_self]
  · rw [P.diff n hy x]
    show _ = π * conv μ (h.Ki y) (fun u => 𝓜.a (n+1) u - H (n+1) u) x
    rw [Heights.conv_sub (h.Ki_reg hy) (𝓜.a_bm n) (hH n)]

theorem IM_odd (P : h.Pot H V) (hH : ∀ n, BM (H (n+1))) (m : ℕ) (x : X) {y : ℝ} (hy : |y| < h.t) :
    h.IM H (m+1) x (-y) = -h.IM H (m+1) x y := by
  rw [← pot_IM P hH m x (show |-y| < h.t by rwa [abs_neg]), ← pot_IM P hH m x hy, sub_neg_eq_add, ← sub_eq_add_neg, neg_sub]

/-- 10_axisroots.tex:146-152 at every point of the strip 0 < |y| < t, from (5.3) by the substitutions y, t+y and y, t-y. -/
theorem vertex_eq (P : h.Pot H V) (hH : ∀ n, BM (H (n+1))) {j : ℕ} (hj : 1 ≤ j) (x : X) {y : ℝ} (h0 : y ≠ 0) (hy : |y| < h.t) :
    V x (((j:ℝ) - 1) * h.t + y) - V x (((j:ℝ) + 1) * h.t + y) =
      if y < 0 then h.IM H j x y - h.IM H (j+1) x (h.t + y) else -h.IM H (j+2) x y - h.IM H (j+1) x (h.t - y) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  rw [show (((n+1:ℕ):ℝ) - 1) * h.t + y = (n:ℝ) * h.t + y by push_cast; ring]
  rcases lt_or_gt_of_ne h0 with h3 | h3
  · have k1 := pot_IM P hH n x hy
    have k2 := pot_IM P hH (n+1) x (y := h.t + y) (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [show ((n+1:ℕ):ℝ) * h.t + (h.t + y) = (((n+1:ℕ):ℝ) + 1) * h.t + y by ring,
      show ((n+1:ℕ):ℝ) * h.t - (h.t + y) = (n:ℝ) * h.t - y by push_cast; ring] at k2
    rw [ite_eq_left h3, ← k1, ← k2]
    ring
  · have k1 : _ = h.IM H (n+1+2) x y := pot_IM P hH (n+2) x hy
    have k2 := pot_IM P hH (n+1) x (y := h.t - y) (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [show ((n+2:ℕ):ℝ) * h.t + y = (((n+1:ℕ):ℝ) + 1) * h.t + y by push_cast; ring] at k1
    rw [show ((n+1:ℕ):ℝ) * h.t + (h.t - y) = ((n+2:ℕ):ℝ) * h.t - y by push_cast; ring,
      show ((n+1:ℕ):ℝ) * h.t - (h.t - y) = (n:ℝ) * h.t + y by push_cast; ring] at k2
    rw [ite_eq_right (not_lt.2 h3.le), ← k1, ← k2]
    ring

/-- 13b_precision.tex:99: at height zero use -I_2. -/
theorem vertex_zero (P : h.Pot H V) (hH : ∀ n, BM (H (n+1))) (x : X) {y : ℝ} (hy : |y| < h.t) :
    V x (y - h.t) - V x (y + h.t) = -h.IM H 2 x y := by
  have k1 : _ = h.IM H 2 x y := pot_IM P hH 1 x hy
  rw [Nat.cast_one, one_mul] at k1
  rw [← k1, show y - h.t = -(h.t - y) by ring, P.even, add_comm y]
  ring

/-- 13b_precision.tex:136-142 for Δ ≥ 1: 𝓛_{-jt+y} - 𝓛_{jt+y} is the exponent of |Ψ_U|, j = n+1. -/
theorem psA_eq (P : h.Pot H V) (hH : ∀ n, BM (H (n+1))) (hev : ∀ x u, h.U x (-u) = h.U x u) (n : ℕ) (x : X) {y : ℝ}
    (hy : |y| < h.t) :
    h.edgeL V x (-(((n+1:ℕ):ℝ) * h.t) + y) - h.edgeL V x (((n+1:ℕ):ℝ) * h.t + y) = psA h (h.IM H) (n+1) x y := by
  have k1 := pot_IM P hH n x hy
  have k2 : _ = h.IM H (n+1+2) x y := pot_IM P hH (n+2) x hy
  rw [show -(((n+1:ℕ):ℝ) * h.t) + y = -(((n+1:ℕ):ℝ) * h.t - y) by ring, Heights.edgeL_even P hev]
  unfold psA Heights.edgeL
  rw [← k1, ← k2, show ((n+1:ℕ):ℝ) * h.t - y - h.t = (n:ℝ) * h.t - y by push_cast; ring,
    show ((n+1:ℕ):ℝ) * h.t - y + h.t = ((n+2:ℕ):ℝ) * h.t - y by push_cast; ring,
    show ((n+1:ℕ):ℝ) * h.t + y - h.t = (n:ℝ) * h.t + y by push_cast; ring,
    show ((n+1:ℕ):ℝ) * h.t + y + h.t = ((n+2:ℕ):ℝ) * h.t + y by push_cast; ring]
  ring

/-- What the comparison at a tie uses, for the covering c of X by the real line (the identity at Δ = 1, the projection on the
circle for Δ > 1): the potential V satisfies (5.3) and is continuous and even; the functions I_{n+2} are harmonic for |y| < t
with the normal derivatives πX_{n+2} at 0 and π(a_{n+1} - H_{n+1}) at t; log|φ(x+iu+iy)| is harmonic near (x₀,0) if x₀+iu is not
a zero of φ; T_j and H_j are positive, solve the linear equations, and (5.13) has the jump ρ_j = T_j - H_j. -/
structure TieData (h : Heights 𝓜 Γ) (H T : ℕ → X → ℝ) (V : X → ℝ → ℝ) (c : ℝ → X) : Prop where
  pot : h.Pot H V
  bm : ∀ n, BM (H (n+1))
  cover : Continuous c
  wall : ∀ n, Wall h.t (fun x => h.IM H (n+2) (c x)) (fun x => 𝓜.XAx H (n+2) (c x)) (fun x => 𝓜.a (n+1) (c x) - H (n+1) (c x))
  log : ∀ x₀ u : ℝ, u ≠ 0 ∨ c x₀ ≠ 0 → HarmonicAt (fun w : ℂ => h.U (c w.re) (u + w.im)) (x₀ : ℂ)
  even : ∀ x u, h.U x (-u) = h.U x u
  comp : Comp 𝓜.S H T
  T_pos : ∀ n x, 0 < T (n+1) x
  H_pos : ∀ n x, 0 < H (n+1) x
  jump : ∀ {j : ℕ}, 1 ≤ j → ∀ x, jumpX 𝓜 H j x = T j x - H j x

namespace TieData
variable (D : TieData h H T V c)
include D

theorem harm_IM (n : ℕ) (x₀ : ℝ) : HarmonicAt (fun w : ℂ => h.IM H (n+1) (c w.re) w.im) (x₀ : ℂ) := by
  rcases n with _ | n
  · exact harmonicAt_const (0:ℝ)
  · exact (D.wall n).harm _ (by simpa using h.t_pos)

theorem cont_V (s : ℝ) : Continuous fun w : ℂ => V (c w.re) (s + w.im) :=
  D.pot.cont.comp ((D.cover.comp Complex.continuous_re).prodMk (continuous_const.add Complex.continuous_im))

/-- 13b_precision.tex:97-99, 151-159: V((j-1)t+y) - V((j+1)t+y), j ≥ 1, is continuous, harmonic for y ≠ 0, and its normal
derivative jumps by 2πρ_j. -/
theorem vertex_corner {j : ℕ} (hj : 1 ≤ j) (x₀ : ℝ) :
    ∃ p m : ℝ, Corner (fun w => V (c w.re) (((j:ℝ) - 1) * h.t + w.im) - V (c w.re) (((j:ℝ) + 1) * h.t + w.im)) x₀ p m ∧
      p - m = 2 * π * (T j (c x₀) - H j (c x₀)) := by
  rw [← D.jump hj]
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hw : ∃ Y, Wall h.t (fun x => h.IM H (n+1) (c x)) (fun x => 𝓜.XAx H (n+1) (c x)) Y := by
    rcases n with _ | n
    · exact ⟨_, wall_zero h.t⟩
    · exact ⟨_, D.wall n⟩
  obtain ⟨Y, hY⟩ := hw
  obtain ⟨f, hK, hf⟩ := edge_kink h.t_pos le_rfl hY.toMid (D.wall n) (D.wall (n+1)).toMid fun x y hy =>
    IM_odd D.pot D.bm (n+1) (c x) hy
  obtain ⟨p, m, hC, hpm⟩ := hK.corner h.t_pos x₀
  refine ⟨p, m, hC.congr ?_, hpm⟩
  have hc : Continuous fun w : ℂ => V (c w.re) ((((n+1:ℕ):ℝ) - 1) * h.t + w.im) - V (c w.re) ((((n+1:ℕ):ℝ) + 1) * h.t + w.im) :=
    (D.cont_V _).sub (D.cont_V _)
  have ho : IsOpen {w : ℂ | |w.im| < h.t} := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have off : ∀ x y : ℝ, y ≠ 0 → |y| < h.t →
      V (c x) ((((n+1:ℕ):ℝ) - 1) * h.t + y) - V (c x) ((((n+1:ℕ):ℝ) + 1) * h.t + y) = f (pt x y) := fun x y h1 h2 => by
    rw [hf x y (abs_pos.2 h1) h2]
    exact vertex_eq D.pot D.bm hj (c x) h1 h2
  have h0 : {w : ℂ | |w.im| < h.t} ∈ 𝓝 (x₀ : ℂ) := ho.mem_nhds (by simpa using h.t_pos)
  filter_upwards [h0] with w hw
  by_cases h1 : w.im = 0
  · have h2 : pt w.re 0 = w := by rw [← h1]; exact pt_eta w
    have h3 : Tendsto (fun y : ℝ => pt w.re y) (𝓝[>] 0) (𝓝 w) := by
      have h4 := (pt_tendsto w.re).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [← pt_zero, h2] at h4
    refine tendsto_nhds_unique ((hc.tendsto w).comp h3) (((hK.cont.continuousAt (ho.mem_nhds hw)).tendsto.comp h3).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT h.t_pos] with y hy
    have h5 := off w.re y hy.1.ne' (abs_lt.2 ⟨by linarith [hy.1, h.t_pos], hy.2⟩)
    simp only [Function.comp_apply, pt_re, pt_im]
    exact h5.symm
  · have h5 := off w.re w.im h1 hw
    rwa [pt_eta] at h5

/-- 13b_precision.tex:136-146: 𝓛_{jt+y} - 𝓛_{-jt+y}, j ≥ 1, is harmonic, zero for y = 0, with the normal derivative 2πT_j. -/
theorem flat {j : ℕ} (hj : 1 ≤ j) (x₀ : ℝ) :
    Flat (fun w => h.edgeL V (c w.re) ((j:ℝ) * h.t + w.im) - h.edgeL V (c w.re) (-((j:ℝ) * h.t) + w.im)) x₀
      (2 * π * T j (c x₀)) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hN : ((n+1:ℕ):ℝ) * h.t ≠ 0 := mul_ne_zero (by positivity) h.t_pos.ne'
  have refl : ∀ x y, h.edgeL V x (-(((n+1:ℕ):ℝ) * h.t) + y) = h.edgeL V x (((n+1:ℕ):ℝ) * h.t - y) := fun x y => by
    rw [show -(((n+1:ℕ):ℝ) * h.t) + y = -(((n+1:ℕ):ℝ) * h.t - y) by ring, Heights.edgeL_even D.pot D.even]
  refine ⟨?_, Eventually.of_forall fun x => ?_, ?_, Or.inl (mul_pos (by positivity) (D.T_pos n _)).ne'⟩
  · have h1 := ((D.log x₀ _ (Or.inl hN)).sub (D.log x₀ _ (Or.inl (neg_ne_zero.2 hN)))).sub
      ((D.harm_IM n x₀).add (D.harm_IM (n+2) x₀))
    refine (harmonicAt_congr_nhds ?_).2 h1
    have ho : IsOpen {w : ℂ | |w.im| < h.t} := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have h0 : {w : ℂ | |w.im| < h.t} ∈ 𝓝 (x₀ : ℂ) := ho.mem_nhds (by simpa using h.t_pos)
    filter_upwards [h0] with w hw
    have h2 := psA_eq D.pot D.bm D.even n (c w.re) hw
    unfold psA at h2
    have h3 := D.even (c w.re) (((n+1:ℕ):ℝ) * h.t - w.im)
    rw [neg_sub, sub_eq_add_neg, add_comm] at h3
    show _ = (h.U (c w.re) (((n+1:ℕ):ℝ) * h.t + w.im) - h.U (c w.re) (-(((n+1:ℕ):ℝ) * h.t) + w.im)) -
      (h.IM H (n+1) (c w.re) w.im + h.IM H (n+1+2) (c w.re) w.im)
    rw [h3]
    linarith
  · show h.edgeL V (c (x:ℂ).re) (_ + (x:ℂ).im) - h.edgeL V (c (x:ℂ).re) (_ + (x:ℂ).im) = 0
    rw [refl, Complex.ofReal_im, add_zero, sub_zero, sub_self]
  · have h1 := Heights.edgeL_deriv D.pot D.comp n (c x₀)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [pt_re, pt_im, refl]

end TieData
end General

/-- The point w + iu. -/
theorem shift_eq (w : ℂ) (u : ℝ) : ((w.re : ℝ) : ℂ) + ((u + w.im : ℝ) : ℂ) * Complex.I = w + u * Complex.I := by
  apply Complex.ext <;> simp [add_comm]

section Isotropic
variable {b z : ℝ} {l T : ℕ → ℝ → ℝ} (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
  (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) {V : ℝ → ℝ → ℝ}
  (hV : V = VL (target volume 1 (fun j x => T j x - holes l T j x) fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))
include hl hT hV

theorem tieData_line : TieData lineHeights (holes l T) T V fun x : ℝ => x := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hl' := hl
  have hT' := hT
  rw [← hs] at hl' hT'
  refine ⟨by rw [hV]; exact pot_isotropic hl' hT', fun n => (line_holes hl hT n).2, continuous_id,
    fun n => wall_line hl hT (second_identity_isotropic hl hT).1 n, fun x₀ u hu => ?_, ULine_even,
    comp_solution lineModel hl' hT', (string_data hl' hT').2.1, (holes_data lineModel hl' hT').2,
    fun hj x => jumpX_eq lineModel hl' hT' hj x⟩
  have e : (fun w : ℂ => lineHeights.U w.re (u + w.im)) = fun w : ℂ => Real.log ‖(w + u * Complex.I) / 2‖ := funext fun w => by
    show Real.log ‖(((w.re : ℝ) : ℂ) + ((u + w.im : ℝ) : ℂ) * Complex.I) / 2‖ = _
    rw [shift_eq]
  rw [e]
  refine AnalyticAt.harmonicAt_log_norm (by fun_prop) fun h1 => ?_
  have h2 : (x₀ : ℂ) + u * Complex.I = 0 := by
    rcases div_eq_zero_iff.1 h1 with h3 | h3
    exacts [h3, absurd h3 two_ne_zero]
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp at h3 h4
  rcases hu with h5 | h5
  exacts [h5 h4, h5 h3]

/-- The difference of the potentials at the vertices j-1 and j+1, Δ = 1: the normal derivative jumps by 2πρ_j. -/
theorem vertex_corner_isotropic {j : ℕ} (hj : 1 ≤ j) (x₀ : ℝ) :
    ∃ P M : ℝ, Corner (fun w => V w.re ((j:ℝ) - 1 + w.im) - V w.re ((j:ℝ) + 1 + w.im)) x₀ P M ∧
      P - M = 2 * π * (T j x₀ - holes l T j x₀) := by
  obtain ⟨p, m, h1, h2⟩ := (tieData_line hl hT hV).vertex_corner hj x₀
  refine ⟨p, m, ?_, h2⟩
  simpa only [show lineHeights.t = 1 from rfl, mul_one] using h1

/-- 𝓛_{j+y} - 𝓛_{-j+y} at Δ = 1 has the normal derivative 2πT_j (13b_precision.tex:144-146). -/
theorem flat_isotropic {j : ℕ} (hj : 1 ≤ j) (x₀ : ℝ) :
    Flat (fun w => edgeLine V w.re ((j:ℝ) + w.im) - edgeLine V w.re (-(j:ℝ) + w.im)) x₀ (2 * π * T j x₀) := by
  have h1 : Flat (fun w => edgeLine V w.re ((j:ℝ) * 1 + w.im) - edgeLine V w.re (-((j:ℝ) * 1) + w.im)) x₀ (2 * π * T j x₀) :=
    (tieData_line hl hT hV).flat hj x₀
  simpa only [mul_one] using h1

end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
  (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
  (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) {V : Circ → ℝ → ℝ} {t : ℝ}
  (ht : t = Real.arcosh Δ) (hV : V = VC (target volume t (fun j x => T j x - holes l T j x) fun x v => (Sum.inl (x, v) : Cyl)))
include hΔ hl hT ht hV

theorem tieData_circ : TieData (circHeights Δ hΔ) (holes l T) T V fun x : ℝ => (x : Circ) := by
  subst ht
  refine ⟨by rw [hV]; exact pot_easyAxis hΔ hl hT, fun n => (Reg.of_circ (circ_holes hΔ hl hT n)).bm, AddCircle.continuous_mk' _,
    fun n => wall_circ hΔ hl hT (second_identity_easyAxis hΔ hl hT).1 n, fun x₀ u hu => ?_, UCirc_even,
    comp_solution (circleModel Δ hΔ) hl hT, (string_data (M := circleModel Δ hΔ) hl hT).2.1,
    (holes_data (circleModel Δ hΔ) hl hT).2, fun hj x => jumpX_eq (circleModel Δ hΔ) hl hT hj x⟩
  have e : (fun w : ℂ => (circHeights Δ hΔ).U (w.re : Circ) (u + w.im)) =
      fun w : ℂ => Real.log ‖Complex.sin ((w + u * Complex.I) / 2)‖ := funext fun w => by
    show Real.log ‖Complex.sin ((((w.re : ℝ) : ℂ) + ((u + w.im : ℝ) : ℂ) * Complex.I) / 2)‖ = _
    rw [shift_eq]
  rw [e]
  refine AnalyticAt.harmonicAt_log_norm (by fun_prop) fun h1 => ?_
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h1
  have h2 : (x₀ : ℂ) + u * Complex.I = ((k * (2 * π) : ℝ) : ℂ) := by push_cast; linear_combination 2 * hk
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  rw [Complex.ofReal_re] at h3
  rw [Complex.ofReal_im] at h4
  simp at h3 h4
  rcases hu with h5 | h5
  · exact h5 h4
  · exact h5 ((AddCircle.coe_eq_zero_iff _).2 ⟨k, by rw [zsmul_eq_mul, h3]⟩)

/-- The difference of the potentials at the vertices (j-1)t and (j+1)t, Δ > 1: the normal derivative jumps by 2πρ_j. -/
theorem vertex_corner_easyAxis {j : ℕ} (hj : 1 ≤ j) (x₀ : ℝ) :
    ∃ P M : ℝ, Corner (fun w => V w.re (((j:ℝ) - 1) * t + w.im) - V w.re (((j:ℝ) + 1) * t + w.im)) x₀ P M ∧
      P - M = 2 * π * (T j (x₀ : Circ) - holes l T j (x₀ : Circ)) := by
  have D := tieData_circ hΔ hl hT ht hV
  subst ht
  exact D.vertex_corner hj x₀

/-- 𝓛_{jt+y} - 𝓛_{-jt+y} for Δ > 1 has the normal derivative 2πT_j (13b_precision.tex:144-146). -/
theorem flat_easyAxis {j : ℕ} (hj : 1 ≤ j) (x₀ : ℝ) :
    Flat (fun w => edgeCirc t V w.re (j * t + w.im) - edgeCirc t V w.re (-(j * t) + w.im)) x₀ (2 * π * T j (x₀ : Circ)) := by
  have D := tieData_circ hΔ hl hT ht hV
  subst ht
  exact D.flat hj x₀

end EasyAxis

#print axioms psA_eq
#print axioms vertex_corner_isotropic
#print axioms flat_isotropic
#print axioms vertex_corner_easyAxis
#print axioms flat_easyAxis

end XXZ.AnnalsGibbs.TBA.Original
