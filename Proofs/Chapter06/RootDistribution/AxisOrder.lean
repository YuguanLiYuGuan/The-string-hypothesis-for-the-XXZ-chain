import Original56.TieAxisThm
import Original56.Hopf

/-!
Δ ≥ 1: the differences of the edges and their order off ties (13b_precision.tex:91-99, 104-119; 10_axisroots.tex:13-19).

`five_three`, `five_low`: (5.3) at the heights mt, m ≥ 0.  `edge_G`: 𝓛_{(n-1)t+y} - 𝓛_{(n-1)t-y} = G_n(x,y), n ≥ 2.  `tie_off`,
`tieB_off`: if G_n > 0, then B(x,y) > 0 for 0 < |y| < t.  `pos_of_ae`: a harmonic function that is positive almost everywhere is
positive (Harnack).  `edge_piecewise_axis`: the differences of finitely many edges at distance 2t are continuous and harmonic
off the heights mt, away from the zeros of φ; `edge_piecewise_isotropic` (Δ = 1) and `edge_piecewise_easyAxis` (Δ > 1) are the
two cases. The strict bound G_n > 0 is a premise here; it is proved in `Original56.AxisGap`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original
open Axis
open scoped LogQuad
section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {𝓜 : Model X μ} {Γ : Chars X μ} {h : Heights 𝓜 Γ} {H : ℕ → X → ℝ} {V : X → ℝ → ℝ} {I : ℕ → X → ℝ → ℝ}
  (P : h.Pot H V) (hH : ∀ n, BM (H (n+1))) (hI : h.Momentum H I)
include P hH hI

theorem five_three (n : ℕ) (x : X) {y : ℝ} (hy : |y| < h.t) :
    V x (((n:ℝ) + 1) * h.t + y) - V x (((n:ℝ) + 1) * h.t - y) = I (n+2) x y := by
  have h1 := P.diff n hy x
  push_cast at h1
  rw [hI.eq h hH n x hy]; exact h1

theorem five_low (n : ℕ) (x : X) {y : ℝ} (hy : |y| < h.t) :
    V x ((n:ℝ) * h.t + y) - V x ((n:ℝ) * h.t - y) = I (n+1) x y := by
  rcases n with _ | n
  · have h1 := P.even x y
    have h2 : I (0+1) x y = 0 := hI.one x y
    rw [h2]; simp [h1]
  · have h1 := five_three P hH hI n x hy
    push_cast; exact h1

/-- 𝓛_{(n-1)t+y} - 𝓛_{(n-1)t-y} = G_n(x,y), n ≥ 2. -/
theorem edge_G {n : ℕ} (hn : 2 ≤ n) (x : X) {y : ℝ} (hy : |y| < h.t) :
    h.edgeL V x (((n:ℝ) - 1) * h.t + y) - h.edgeL V x (((n:ℝ) - 1) * h.t - y) = h.G I n x y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have a1 := five_low P hH hI k x hy
  have a2 : V x ((((k+1:ℕ):ℝ) + 1) * h.t + y) - V x ((((k+1:ℕ):ℝ) + 1) * h.t - y) = I (k+2+1) x y :=
    five_three P hH hI (k+1) x hy
  have e : I (k+2-1) x y = I (k+1) x y := rfl
  unfold Heights.edgeL Heights.G
  rw [e, show (((k+2:ℕ):ℝ) - 1) * h.t + y - h.t = (k:ℝ) * h.t + y by push_cast; ring,
    show (((k+2:ℕ):ℝ) - 1) * h.t - y - h.t = (k:ℝ) * h.t - y by push_cast; ring,
    show (((k+2:ℕ):ℝ) - 1) * h.t + y + h.t = (((k+1:ℕ):ℝ) + 1) * h.t + y by push_cast; ring,
    show (((k+2:ℕ):ℝ) - 1) * h.t - y + h.t = (((k+1:ℕ):ℝ) + 1) * h.t - y by push_cast; ring]
  linarith

/-- The order of the edges off ties from G_n > 0 (10_axisroots.tex:13-19): it - y ≤ it + y < (i+2)t - y < (i+2)t + y in 𝓛. -/
theorem tie_off (hev : ∀ x u, h.U x (-u) = h.U x u) (x : X)
    (hG : ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < h.t → 0 < h.G I n x y) (i : ℕ) {y : ℝ} (h0 : y ≠ 0) (hy : |y| < h.t) :
    max (h.edgeL V x ((i:ℝ) * h.t + y)) (h.edgeL V x (-((i:ℝ) * h.t) + y)) <
      min (h.edgeL V x (((i:ℝ) + 2) * h.t + y)) (h.edgeL V x (-(((i:ℝ) + 2) * h.t) + y)) := by
  have key : ∀ z : ℝ, 0 < z → z < h.t → h.edgeL V x ((i:ℝ) * h.t - z) ≤ h.edgeL V x ((i:ℝ) * h.t + z) ∧
      h.edgeL V x ((i:ℝ) * h.t + z) < h.edgeL V x (((i:ℝ) + 2) * h.t - z) ∧
      h.edgeL V x (((i:ℝ) + 2) * h.t - z) < h.edgeL V x (((i:ℝ) + 2) * h.t + z) := fun z z0 z1 => by
    have hz : |z| < h.t := abs_lt.2 ⟨by linarith [h.t_pos], z1⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact le_of_eq (by rw [Nat.cast_zero, zero_mul, zero_sub, zero_add, Heights.edgeL_even P hev])
      · have g := hG (i+1) (by omega) z z0 z1
        have e := edge_G P hH hI (show 2 ≤ i+1 by omega) x hz
        rw [show (((i+1:ℕ):ℝ) - 1) * h.t = (i:ℝ) * h.t by push_cast; ring] at e
        linarith
    · have g := hG (i+2) (by omega) (h.t - z) (by linarith) (by linarith)
      have e := edge_G P hH hI (show 2 ≤ i+2 by omega) x (y := h.t - z) (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [show (((i+2:ℕ):ℝ) - 1) * h.t + (h.t - z) = ((i:ℝ) + 2) * h.t - z by push_cast; ring,
        show (((i+2:ℕ):ℝ) - 1) * h.t - (h.t - z) = (i:ℝ) * h.t + z by push_cast; ring] at e
      linarith
    · have g := hG (i+3) (by omega) z z0 z1
      have e := edge_G P hH hI (show 2 ≤ i+3 by omega) x hz
      rw [show (((i+3:ℕ):ℝ) - 1) * h.t = ((i:ℝ) + 2) * h.t by push_cast; ring] at e
      linarith
  obtain ⟨k1, k2, k3⟩ := key |y| (abs_pos.2 h0) hy
  have e1 : ∀ c : ℝ, h.edgeL V x (-c + y) = h.edgeL V x (c - y) := fun c => by
    rw [show -c + y = -(c - y) by ring, Heights.edgeL_even P hev]
  rw [e1, e1]
  rcases le_total 0 y with h2 | h2
  · rw [abs_of_nonneg h2] at k1 k2 k3
    exact max_lt (lt_min (k2.trans k3) k2) (lt_min (k1.trans_lt (k2.trans k3)) (k1.trans_lt k2))
  · rw [abs_of_nonpos h2] at k1 k2 k3
    simp only [sub_neg_eq_add, ← sub_eq_add_neg] at k1 k2 k3
    exact max_lt (lt_min (k1.trans_lt k2) (k1.trans_lt (k2.trans k3))) (lt_min k2 (k2.trans k3))
end General

/-- A harmonic function that is positive at almost every point of an open set is positive at every point (Harnack). -/
theorem pos_of_ae {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hf : HarmonicOnNhd f U) (h : ∀ᵐ w : ℂ, w ∈ U → 0 < f w) {w : ℂ}
    (hw : w ∈ U) : 0 < f w := by
  have key : ∀ V : Set ℂ, IsOpen V → V.Nonempty → V ⊆ U → ∃ c ∈ V, 0 < f c := fun V hV hne hVU => by
    by_contra h1
    have h2 : ∀ᵐ c : ℂ, c ∉ V := h.mono fun c h3 h4 => h1 ⟨c, h4, h3 (hVU h4)⟩
    exact (hV.measure_pos volume hne).ne' (measure_eq_zero_iff_ae_notMem.2 h2)
  have h0 : ∀ c ∈ U, 0 ≤ f c := fun c hc => by
    by_contra h1
    rw [not_le] at h1
    have c1 : Tendsto f (𝓝 c) (𝓝 (f c)) := hf.continuousOn.continuousAt (hU.mem_nhds hc)
    have h2 : ∀ᶠ c' in 𝓝 c, f c' < 0 ∧ c' ∈ U := (c1.eventually_lt_const h1).and (hU.eventually_mem hc)
    obtain ⟨V, h3, h4, h5⟩ := eventually_nhds_iff.1 h2
    obtain ⟨c', h6, h7⟩ := key V h4 ⟨c, h5⟩ fun a ha => (h3 a ha).2
    exact absurd h7 (not_lt.2 (h3 c' h6).1.le)
  obtain ⟨ε, h1, h2⟩ := Metric.isOpen_iff.1 hU w hw
  have hε : 0 < ε/3 := by positivity
  obtain ⟨c, h3, h4⟩ := key (Metric.ball w (ε/3)) Metric.isOpen_ball ⟨w, Metric.mem_ball_self hε⟩
    ((Metric.ball_subset_ball (by linarith)).trans h2)
  rw [Metric.mem_ball] at h3
  have h5 : ‖w - c‖ < ε/3 := by rwa [← dist_eq_norm, dist_comm]
  have h6 : Metric.closedBall c (ε/3) ⊆ U := fun a ha => h2 (by
    rw [Metric.mem_closedBall] at ha
    rw [Metric.mem_ball]
    linarith [dist_triangle a c w])
  have h7 : HarmonicContOnCl f (Metric.ball c (ε/3)) :=
    (hf.mono (Metric.closure_ball_subset_closedBall.trans h6)).harmonicContOnCl
  have h8 := harnack_lower h7 (fun a ha => h0 a (h6 (Metric.sphere_subset_closedBall ha))) (w := w)
    (by rw [Metric.mem_ball, dist_comm]; exact h3)
  exact (mul_pos (div_pos (sub_pos.2 h5) (by positivity)) h4).trans_le h8

section Regimes
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {𝓜 : Model X μ} {Γ : Chars X μ} {h : Heights 𝓜 Γ} {H T : ℕ → X → ℝ} {V : X → ℝ → ℝ} {c : ℝ → X}


namespace TieData
variable (D : TieData h H T V c)
include D

/-- I_{n+1}(x, y+C) is harmonic for |y+C| < t. -/
theorem harm_IM_shift (n : ℕ) (C : ℝ) :
    HarmonicOnNhd (fun w : ℂ => h.IM H (n+1) (c w.re) (w.im + C)) {w | |w.im + C| < h.t} := by
  rcases n with _ | n
  · exact fun w _ => harmonicAt_const (0:ℝ)
  · exact Har.harm_height (G := fun x y => h.IM H (n+2) (c x) y) (D.wall n).harm C

/-- log|φ(x+i(β+y))| is harmonic away from the zeros of φ. -/
theorem harm_U (β : ℝ) {w : ℂ} (hw : β + w.im ≠ 0 ∨ c w.re ≠ 0) : HarmonicAt (fun w : ℂ => h.U (c w.re) (β + w.im)) w := by
  have h1 : HarmonicOnNhd (fun v : ℂ => h.U (c v.re) (β + w.im + v.im)) {((w.re : ℝ) : ℂ)} := by
    rintro v rfl
    exact D.log w.re (β + w.im) hw
  have h2 := Har.harm_shift h1 (-(w.im * Complex.I)) w
    (by show _ ∈ ({_} : Set ℂ); rw [mem_singleton_iff]; apply Complex.ext <;> simp)
  have e : (fun v : ℂ => h.U (c (v + -(w.im * Complex.I)).re) (β + w.im + (v + -(w.im * Complex.I)).im)) =
      fun v : ℂ => h.U (c v.re) (β + v.im) := funext fun v => by
    rw [show (v + -(w.im * Complex.I)).re = v.re by simp,
      show (v + -(w.im * Complex.I)).im = v.im - w.im by simp [sub_eq_add_neg]]
    congr 1
    ring
  exact e ▸ h2

theorem vertex_neg (n : ℕ) (x : X) (y : ℝ) :
    V x ((-((n+1:ℕ):ℝ) - 1) * h.t + y) - V x ((-((n+1:ℕ):ℝ) + 1) * h.t + y) =
      -(V x ((((n+1:ℕ):ℝ) - 1) * h.t + -y) - V x ((((n+1:ℕ):ℝ) + 1) * h.t + -y)) := by
  rw [show (-((n+1:ℕ):ℝ) - 1) * h.t + y = -((((n+1:ℕ):ℝ) + 1) * h.t + -y) by ring,
    show (-((n+1:ℕ):ℝ) + 1) * h.t + y = -((((n+1:ℕ):ℝ) - 1) * h.t + -y) by ring, D.pot.even, D.pot.even]
  ring

/-- 13b_precision.tex:97-99: V((m-1)t+y) - V((m+1)t+y), m ∈ ℤ, is harmonic for 0 < y < t and for -t < y < 0. -/
theorem vertex_harm (m : ℤ) :
    HarmonicOnNhd (fun w : ℂ => V (c w.re) (((m:ℝ) - 1) * h.t + w.im) - V (c w.re) (((m:ℝ) + 1) * h.t + w.im))
      {w | 0 < w.im ∧ w.im < h.t} ∧
    HarmonicOnNhd (fun w : ℂ => V (c w.re) (((m:ℝ) - 1) * h.t + w.im) - V (c w.re) (((m:ℝ) + 1) * h.t + w.im))
      {w | -h.t < w.im ∧ w.im < 0} := by
  have o1 : IsOpen {w : ℂ | 0 < w.im ∧ w.im < h.t} :=
    (isOpen_lt continuous_const Complex.continuous_im).and (isOpen_lt Complex.continuous_im continuous_const)
  have o2 : IsOpen {w : ℂ | -h.t < w.im ∧ w.im < 0} :=
    (isOpen_lt continuous_const Complex.continuous_im).and (isOpen_lt Complex.continuous_im continuous_const)
  have go : ∀ {S : Set ℂ} {f g : ℂ → ℝ}, IsOpen S → (∀ w ∈ S, HarmonicAt g w) → (∀ w ∈ S, f w = g w) → HarmonicOnNhd f S :=
    fun hS hg he w hw => (harmonicAt_congr_nhds (eventually_of_mem (hS.mem_nhds hw) he)).2 (hg w hw)
  have a0 : ∀ n, ∀ w : ℂ, |w.im| < h.t → HarmonicAt (fun w : ℂ => h.IM H (n+1) (c w.re) w.im) w := fun n w hw => by
    simpa only [add_zero] using D.harm_IM_shift n 0 w (by simpa using hw)
  have a1 : ∀ n, ∀ w : ℂ, |w.im + -h.t| < h.t → HarmonicAt (fun w : ℂ => h.IM H (n+1) (c w.re) (w.im + -h.t)) w := fun n w hw =>
    D.harm_IM_shift n (-h.t) w hw
  have a2 : ∀ n, ∀ w : ℂ, |w.im + h.t| < h.t → HarmonicAt (fun w : ℂ => h.IM H (n+1) (c w.re) (w.im + h.t)) w := fun n w hw =>
    D.harm_IM_shift n h.t w hw
  have b1 : ∀ w ∈ {w : ℂ | 0 < w.im ∧ w.im < h.t}, |w.im| < h.t ∧ |w.im + -h.t| < h.t := fun w hw =>
    ⟨abs_lt.2 ⟨by linarith [hw.1, h.t_pos], hw.2⟩, abs_lt.2 ⟨by linarith [hw.1], by linarith [hw.2, h.t_pos]⟩⟩
  have b2 : ∀ w ∈ {w : ℂ | -h.t < w.im ∧ w.im < 0}, |w.im| < h.t ∧ |w.im + h.t| < h.t := fun w hw =>
    ⟨abs_lt.2 ⟨hw.1, by linarith [hw.2, h.t_pos]⟩, abs_lt.2 ⟨by linarith [hw.1, h.t_pos], by linarith [hw.2]⟩⟩
  have odd := fun n x y (hy : |y| < h.t) => IM_odd D.pot D.bm n x hy
  obtain ⟨j, rfl | rfl⟩ := m.eq_nat_or_neg
  · rcases j with _ | n
    · have e : ∀ w : ℂ, |w.im| < h.t → V (c w.re) (((((0:ℕ):ℤ):ℝ) - 1) * h.t + w.im) -
          V (c w.re) (((((0:ℕ):ℤ):ℝ) + 1) * h.t + w.im) = -h.IM H 2 (c w.re) w.im := fun w hw => by
        rw [← vertex_zero D.pot D.bm (c w.re) hw]
        congr 2 <;> (push_cast; ring)
      exact ⟨go o1 (fun w hw => (a0 1 w (b1 w hw).1).neg) fun w hw => e w (b1 w hw).1,
        go o2 (fun w hw => (a0 1 w (b2 w hw).1).neg) fun w hw => e w (b2 w hw).1⟩
    · constructor
      · refine go o1 (fun w hw => (a0 (n+2) w (b1 w hw).1).neg.add (a1 (n+1) w (b1 w hw).2)) fun w hw => ?_
        have k := vertex_eq D.pot D.bm (j := n+1) (by omega) (c w.re) hw.1.ne' (b1 w hw).1
        rw [ite_eq_right (not_lt.2 hw.1.le), show h.t - w.im = -(w.im + -h.t) by ring, odd (n+1) _ _ (b1 w hw).2] at k
        rw [Int.cast_natCast, k]
        show _ = -h.IM H (n+2+1) (c w.re) w.im + h.IM H (n+1+1) (c w.re) (w.im + -h.t)
        ring
      · refine go o2 (fun w hw => (a0 n w (b2 w hw).1).sub (a2 (n+1) w (b2 w hw).2)) fun w hw => ?_
        have k := vertex_eq D.pot D.bm (j := n+1) (by omega) (c w.re) hw.2.ne (b2 w hw).1
        rw [ite_eq_left hw.2, add_comm h.t] at k
        rw [Int.cast_natCast, k]
        rfl
  · rcases j with _ | n
    · have e : ∀ w : ℂ, |w.im| < h.t → V (c w.re) ((((-((0:ℕ):ℤ) : ℤ):ℝ) - 1) * h.t + w.im) -
          V (c w.re) ((((-((0:ℕ):ℤ) : ℤ):ℝ) + 1) * h.t + w.im) = -h.IM H 2 (c w.re) w.im := fun w hw => by
        rw [← vertex_zero D.pot D.bm (c w.re) hw]
        congr 2 <;> (push_cast; ring)
      exact ⟨go o1 (fun w hw => (a0 1 w (b1 w hw).1).neg) fun w hw => e w (b1 w hw).1,
        go o2 (fun w hw => (a0 1 w (b2 w hw).1).neg) fun w hw => e w (b2 w hw).1⟩
    · constructor
      · refine go o1 (fun w hw => (a0 n w (b1 w hw).1).sub (a1 (n+1) w (b1 w hw).2)) fun w hw => ?_
        have k := vertex_eq D.pot D.bm (j := n+1) (by omega) (c w.re) (neg_lt_zero.2 hw.1).ne
          (show |-w.im| < h.t by rw [abs_neg]; exact (b1 w hw).1)
        rw [ite_eq_left (neg_lt_zero.2 hw.1), show h.t + -w.im = -(w.im + -h.t) by ring, odd (n+1) _ _ (b1 w hw).2,
          show h.IM H (n+1) (c w.re) (-w.im) = _ from odd n _ _ (b1 w hw).1] at k
        rw [Int.cast_neg, Int.cast_natCast, D.vertex_neg, k]
        show _ = h.IM H (n+1) (c w.re) w.im - h.IM H (n+1+1) (c w.re) (w.im + -h.t)
        ring
      · refine go o2 (fun w hw => (a0 (n+2) w (b2 w hw).1).neg.add (a2 (n+1) w (b2 w hw).2)) fun w hw => ?_
        have k := vertex_eq D.pot D.bm (j := n+1) (by omega) (c w.re) (neg_pos.2 hw.2).ne'
          (show |-w.im| < h.t by rw [abs_neg]; exact (b2 w hw).1)
        rw [ite_eq_right (not_lt.2 (neg_pos.2 hw.2).le), sub_neg_eq_add, add_comm h.t,
          show h.IM H (n+1+2) (c w.re) (-w.im) = _ from odd (n+2) _ _ (b2 w hw).1] at k
        rw [Int.cast_neg, Int.cast_natCast, D.vertex_neg, k]
        show _ = -h.IM H (n+2+1) (c w.re) w.im + h.IM H (n+1+1) (c w.re) (w.im + h.t)
        ring

/-- V(u-t) - V(u+t) for u = β₀+y+2it is harmonic for 0 < |y| < δ, with the same δ for all i. -/
theorem vertex_strip (β₀ : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ i : ℕ,
    HarmonicOnNhd (fun w : ℂ => V (c w.re) (β₀ + w.im + 2 * i * h.t - h.t) - V (c w.re) (β₀ + w.im + 2 * i * h.t + h.t))
      {w | 0 < w.im ∧ w.im < δ} ∧
    HarmonicOnNhd (fun w : ℂ => V (c w.re) (β₀ + w.im + 2 * i * h.t - h.t) - V (c w.re) (β₀ + w.im + 2 * i * h.t + h.t))
      {w | -δ < w.im ∧ w.im < 0} := by
  have ht := h.t_pos
  set m : ℤ := ⌊β₀ / h.t⌋ with hm
  set r : ℝ := β₀ - m * h.t with hr
  have r0 : 0 ≤ r := sub_nonneg.2 ((le_div_iff₀ ht).1 (Int.floor_le _))
  have r1 : r < h.t := by
    have h1 := (div_lt_iff₀ ht).1 (Int.lt_floor_add_one (β₀ / h.t))
    rw [← hm] at h1
    rw [hr]; linarith
  rcases r0.eq_or_lt with h0 | h0
  · refine ⟨h.t, ht, fun i => ?_⟩
    have e : (fun w : ℂ => V (c w.re) (β₀ + w.im + 2 * i * h.t - h.t) - V (c w.re) (β₀ + w.im + 2 * i * h.t + h.t)) =
        fun w : ℂ => V (c w.re) ((((m + 2 * i : ℤ):ℝ) - 1) * h.t + w.im) - V (c w.re) ((((m + 2 * i : ℤ):ℝ) + 1) * h.t + w.im) :=
      funext fun w => by
        have h1 : β₀ = m * h.t := by linarith
        rw [h1]
        congr 2 <;> (push_cast; ring)
    rw [e]
    exact D.vertex_harm _
  · refine ⟨min r (h.t - r), lt_min h0 (by linarith), fun i => ?_⟩
    have h1 := Har.harm_shift (D.vertex_harm (m + 2 * i)).1 (r * Complex.I)
    have e : (fun w : ℂ => V (c w.re) (β₀ + w.im + 2 * i * h.t - h.t) - V (c w.re) (β₀ + w.im + 2 * i * h.t + h.t)) =
        fun w : ℂ => V (c (w + r * Complex.I).re) ((((m + 2 * i : ℤ):ℝ) - 1) * h.t + (w + r * Complex.I).im) -
          V (c (w + r * Complex.I).re) ((((m + 2 * i : ℤ):ℝ) + 1) * h.t + (w + r * Complex.I).im) := funext fun w => by
      rw [show (w + r * Complex.I).re = w.re by simp, show (w + r * Complex.I).im = w.im + r by simp, hr]
      congr 2 <;> (push_cast; ring)
    rw [e]
    have k : ∀ w : ℂ, |w.im| < min r (h.t - r) → w ∈ {w : ℂ | w + r * Complex.I ∈ {w : ℂ | 0 < w.im ∧ w.im < h.t}} :=
      fun w hw => by
      have h2 := abs_lt.1 (hw.trans_le (min_le_left _ _))
      have h3 := abs_lt.1 (hw.trans_le (min_le_right _ _))
      show 0 < (w + r * Complex.I).im ∧ (w + r * Complex.I).im < h.t
      rw [show (w + r * Complex.I).im = w.im + r by simp]
      exact ⟨by linarith [h2.1], by linarith [h3.2]⟩
    exact ⟨h1.mono fun w hw => k w (abs_lt.2 ⟨by linarith [hw.1, hw.2], hw.2⟩),
      h1.mono fun w hw => k w (abs_lt.2 ⟨hw.1, by linarith [hw.1, hw.2]⟩)⟩

/-- The sum of the adjacent differences. -/
theorem edge_sum {β₀ : ℝ} {S : Set ℂ} (h0 : ∀ w ∈ S, c w.re ≠ 0) (h1 : ∀ i : ℕ, HarmonicOnNhd
    (fun w : ℂ => V (c w.re) (β₀ + w.im + 2 * i * h.t - h.t) - V (c w.re) (β₀ + w.im + 2 * i * h.t + h.t)) S) (k : ℕ) :
    HarmonicOnNhd (fun w : ℂ => h.edgeL V (c w.re) (β₀ + w.im + 2 * k * h.t) - h.edgeL V (c w.re) (β₀ + w.im)) S := by
  induction k with
  | zero =>
    have e : (fun w : ℂ => h.edgeL V (c w.re) (β₀ + w.im + 2 * (0:ℕ) * h.t) - h.edgeL V (c w.re) (β₀ + w.im)) = fun _ => 0 :=
      funext fun w => by rw [show β₀ + w.im + 2 * (0:ℕ) * h.t = β₀ + w.im by simp, sub_self]
    rw [e]
    exact fun w _ => harmonicAt_const 0
  | succ k ih =>
    have u : ∀ i : ℕ, HarmonicOnNhd (fun w : ℂ => h.U (c w.re) (β₀ + 2 * i * h.t + w.im)) S := fun i w hw =>
      D.harm_U _ (Or.inr (h0 w hw))
    intro v hv
    refine (harmonicAt_congr_nhds (Eventually.of_forall fun w => ?_)).2
      ((((ih v hv).add (u (k+1) v hv)).sub (u k v hv)).add ((h1 k v hv).add (h1 (k+1) v hv)))
    show h.edgeL V (c w.re) (β₀ + w.im + 2 * (k+1:ℕ) * h.t) - h.edgeL V (c w.re) (β₀ + w.im) =
      (h.edgeL V (c w.re) (β₀ + w.im + 2 * k * h.t) - h.edgeL V (c w.re) (β₀ + w.im) +
      h.U (c w.re) (β₀ + 2 * (k+1:ℕ) * h.t + w.im) - h.U (c w.re) (β₀ + 2 * k * h.t + w.im)) +
      ((V (c w.re) (β₀ + w.im + 2 * k * h.t - h.t) - V (c w.re) (β₀ + w.im + 2 * k * h.t + h.t)) +
        (V (c w.re) (β₀ + w.im + 2 * (k+1:ℕ) * h.t - h.t) - V (c w.re) (β₀ + w.im + 2 * (k+1:ℕ) * h.t + h.t)))
    unfold Heights.edgeL
    rw [show β₀ + 2 * (k+1:ℕ) * h.t + w.im = β₀ + w.im + 2 * (k+1:ℕ) * h.t by ring,
      show β₀ + 2 * k * h.t + w.im = β₀ + w.im + 2 * k * h.t by ring,
      show β₀ + w.im + 2 * (k+1:ℕ) * h.t - h.t = β₀ + w.im + 2 * k * h.t + h.t by push_cast; ring]
    ring

/-- (x,y) ↦ 𝓛_{β+y}(x) is continuous away from the zeros of φ. -/
theorem edge_contOn (β : ℝ) : ContinuousOn (fun p : ℝ × ℝ => h.edgeL V (c p.1) (β + p.2)) {p | c p.1 ≠ 0} := fun p hp => by
  have h1 := D.edge_cont (x₀ := p.1) (β := β + p.2) (Or.inr hp)
  have h2 : ContinuousAt (fun q : ℝ × ℝ => (q.2 - p.2, q.1)) p := by fun_prop
  have h3 := ContinuousAt.comp (g := fun q : ℝ × ℝ => h.edgeL V (c q.2) (β + p.2 + q.1)) (x := p)
    (by simpa only [sub_self] using h1) h2
  refine (h3.congr (Eventually.of_forall fun q => ?_)).continuousWithinAt
  show h.edgeL V (c q.1) (β + p.2 + (q.2 - p.2)) = _
  rw [show β + p.2 + (q.2 - p.2) = β + q.2 by ring]

end TieData

/-- **13b_precision.tex:95-99 for both regimes Δ ≥ 1**: on a strip around every height β₀ the differences of n+1 successive edges
are continuous, and harmonic for y ≠ 0. -/
theorem edge_piecewise_axis (D : TieData h H T V c) (β₀ : ℝ) (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ k ≤ n,
    ContinuousOn (fun p : ℝ × ℝ => h.edgeL V (c p.1) (β₀ + p.2 + 2 * k * h.t) - h.edgeL V (c p.1) (β₀ + p.2))
      {p | c p.1 ≠ 0 ∧ |p.2| < δ} ∧
    HarmonicOnNhd (fun w : ℂ => h.edgeL V (c w.re) (β₀ + w.im + 2 * k * h.t) - h.edgeL V (c w.re) (β₀ + w.im))
      {w | c w.re ≠ 0 ∧ 0 < w.im ∧ w.im < δ} ∧
    HarmonicOnNhd (fun w : ℂ => h.edgeL V (c w.re) (β₀ + w.im + 2 * k * h.t) - h.edgeL V (c w.re) (β₀ + w.im))
      {w | c w.re ≠ 0 ∧ -δ < w.im ∧ w.im < 0} := by
  obtain ⟨δ, h1, h2⟩ := D.vertex_strip β₀
  refine ⟨δ, h1, fun k _ => ⟨?_, D.edge_sum (S := {w | c w.re ≠ 0 ∧ 0 < w.im ∧ w.im < δ}) (fun w hw => hw.1)
    (fun i => (h2 i).1.mono fun w hw => hw.2) k,
    D.edge_sum (S := {w | c w.re ≠ 0 ∧ -δ < w.im ∧ w.im < 0}) (fun w hw => hw.1) (fun i => (h2 i).2.mono fun w hw => hw.2) k⟩⟩
  have h3 := ((D.edge_contOn (β₀ + 2 * k * h.t)).sub (D.edge_contOn β₀)).mono
    (show {p : ℝ × ℝ | c p.1 ≠ 0 ∧ |p.2| < δ} ⊆ {p | c p.1 ≠ 0} from fun p hp => hp.1)
  refine h3.congr fun p _ => ?_
  show h.edgeL V (c p.1) (β₀ + p.2 + 2 * k * h.t) - _ = h.edgeL V (c p.1) (β₀ + 2 * k * h.t + p.2) - _
  rw [show β₀ + p.2 + 2 * k * h.t = β₀ + 2 * k * h.t + p.2 by ring]

/-- **13b_precision.tex:104-119 for both regimes Δ ≥ 1**: B(x,y) > 0 off the tie, if G_n > 0. -/
theorem tieB_off (D : TieData h H T V c) (hG : ∀ n : ℕ, 2 ≤ n → ∀ x y : ℝ, 0 < y → y < h.t → 0 < h.G (h.IM H) n (c x) y)
    (j : ℕ) {w : ℂ} (h0 : w.im ≠ 0) (hw : |w.im| < h.t) : 0 < tieB h V c j w := by
  unfold tieB
  exact sub_pos.2 (tie_off D.pot D.bm (h.IM_momentum D.bm) D.even (c w.re) (fun n hn y => hG n hn w.re y) j h0 hw)
end Regimes

section Isotropic
variable {b z : ℝ} {l T : ℕ → ℝ → ℝ} (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
  (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
include hl hT

variable {V : ℝ → ℝ → ℝ}
  (hV : V = VL (target volume 1 (fun j x => T j x - holes l T j x) fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))
include hV

/-- 13b_precision.tex:95-99, Δ = 1. -/
theorem edge_piecewise_isotropic (β₀ : ℝ) (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ k ≤ n,
    ContinuousOn (fun p : ℝ × ℝ => edgeLine V p.1 (β₀ + p.2 + 2 * k) - edgeLine V p.1 (β₀ + p.2)) {p | p.1 ≠ 0 ∧ |p.2| < δ} ∧
    HarmonicOnNhd (fun w : ℂ => edgeLine V w.re (β₀ + w.im + 2 * k) - edgeLine V w.re (β₀ + w.im))
      {w | w.re ≠ 0 ∧ 0 < w.im ∧ w.im < δ} ∧
    HarmonicOnNhd (fun w : ℂ => edgeLine V w.re (β₀ + w.im + 2 * k) - edgeLine V w.re (β₀ + w.im))
      {w | w.re ≠ 0 ∧ -δ < w.im ∧ w.im < 0} := by
  obtain ⟨δ, h1, h2⟩ := edge_piecewise_axis (tieData_line hl hT hV) β₀ n
  refine ⟨δ, h1, fun k hk => ?_⟩
  have e : ∀ x β, lineHeights.edgeL V x β = edgeLine V x β := fun x β => rfl
  simpa only [e, show lineHeights.t = 1 from rfl, mul_one] using h2 k hk

end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
  (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
  (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
include hΔ hl hT

variable {V : Circ → ℝ → ℝ} {t : ℝ} (ht : t = Real.arcosh Δ)
  (hV : V = VC (target volume t (fun j x => T j x - holes l T j x) fun x v => (Sum.inl (x, v) : Cyl)))
include ht hV

/-- 13b_precision.tex:95-99, Δ > 1. -/
theorem edge_piecewise_easyAxis (β₀ : ℝ) (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ k ≤ n,
    ContinuousOn (fun p : ℝ × ℝ => edgeCirc t V p.1 (β₀ + p.2 + 2 * k * t) - edgeCirc t V p.1 (β₀ + p.2))
      {p | (p.1 : Circ) ≠ 0 ∧ |p.2| < δ} ∧
    HarmonicOnNhd (fun w : ℂ => edgeCirc t V w.re (β₀ + w.im + 2 * k * t) - edgeCirc t V w.re (β₀ + w.im))
      {w | (w.re : Circ) ≠ 0 ∧ 0 < w.im ∧ w.im < δ} ∧
    HarmonicOnNhd (fun w : ℂ => edgeCirc t V w.re (β₀ + w.im + 2 * k * t) - edgeCirc t V w.re (β₀ + w.im))
      {w | (w.re : Circ) ≠ 0 ∧ -δ < w.im ∧ w.im < 0} := by
  have D := tieData_circ hΔ hl hT ht hV
  subst ht
  exact edge_piecewise_axis D β₀ n

end EasyAxis

#print axioms edge_G
#print axioms tie_off
#print axioms pos_of_ae
#print axioms tieB_off
#print axioms edge_piecewise_axis
#print axioms edge_piecewise_isotropic
#print axioms edge_piecewise_easyAxis

end XXZ.AnnalsGibbs.TBA.Original
