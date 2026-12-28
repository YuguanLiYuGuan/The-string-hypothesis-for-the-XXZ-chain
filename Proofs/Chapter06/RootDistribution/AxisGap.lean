import Original56.AxisOrder
import Bridge.StepsAxisSeg
import Bridge.AxisSplitThm
import Bridge.EndsAxis
import Bridge.ThmAAxis
import AnnalsGibbs.ClaudeTBALemma41

/-!
Δ ≥ 1: G_n > 0 from Proposition 3.2, and the order of the edges (10_axisroots.tex:13-19, 13b_precision.tex:104-119, 187-188).

`gap_isotropic`, `gap_easyAxis`: G_n(x,y) > 0 for n ≥ 2, 0 < y < t and every x, for all real b, z.  A periodic chain with the
density that belongs to (b,z) has at almost every point -γ ≥ lim [a_L] = -G_n(x,y) for some γ > 0 (`Bridge.Steps.exponents_*`);
G_n is harmonic for 0 < y < t, and Harnack's inequality gives every point.  `tieL_off`, `tieC_off`: B(x,y) > 0 for 0 < |y| < t.
`margin_line`, `margin_circ`: the uniform margin at the ties.  `offtie_isotropic`, `offtie_easyAxis`: off ties the edge of larger
absolute height is stronger.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original
open Axis Bridge Bridge.Steps
open Lim (secC secC_coe)
open scoped LogQuad

/-! ### Heights of one class -/

/-- u is one of the heights ±β + 2kt, k ∈ ℤ. -/
def InClass (t β u : ℝ) : Prop := ∃ k : ℤ, u = β + 2 * k * t ∨ u = -β + 2 * k * t

theorem InClass.refl (t β : ℝ) : InClass t β β := ⟨0, Or.inl (by simp)⟩

theorem InClass.neg {t β u : ℝ} (h : InClass t β u) (m : ℤ) : InClass t β (2 * m * t - u) := by
  obtain ⟨k, h | h⟩ := h
  · exact ⟨m - k, Or.inr (by rw [h]; push_cast; ring)⟩
  · exact ⟨m - k, Or.inl (by rw [h]; push_cast; ring)⟩

theorem InClass.two {t β u v : ℝ} (hu : InClass t β u) (hv : InClass t β v) :
    ∃ k : ℤ, v - u = 2 * k * t ∨ v + u = 2 * k * t := by
  obtain ⟨i, h | h⟩ := hu <;> obtain ⟨j, h' | h'⟩ := hv
  · exact ⟨j - i, Or.inl (by rw [h, h']; push_cast; ring)⟩
  · exact ⟨j + i, Or.inr (by rw [h, h']; push_cast; ring)⟩
  · exact ⟨j + i, Or.inr (by rw [h, h']; push_cast; ring)⟩
  · exact ⟨j - i, Or.inl (by rw [h, h']; push_cast; ring)⟩

theorem no_even {t : ℝ} (ht : 0 < t) {k : ℤ} (h0 : 0 < 2 * (k:ℝ) * t) (h1 : 2 * (k:ℝ) * t < 2 * t) : False := by
  have h2 : (0:ℝ) < k := by
    by_contra h3
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h3)) ht.le]
  have h3 : (k:ℝ) < 1 := by
    by_contra h4
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h4)) ht.le]
  have h4 : 0 < k := by exact_mod_cast h2
  have h5 : k < 1 := by exact_mod_cast h3
  omega

/-- If an even function increases from mt-z to mt+z, 0 < z < t, m ≥ 1, on one class of heights without the multiples of t, then
it is increasing in the absolute value of the height on this class. -/
theorem height_order {E : ℝ → ℝ} {t β : ℝ} (ht : 0 < t) (hE : ∀ u, E (-u) = E u) (hβ : ∀ n : ℤ, β ≠ n * t)
    (hs : ∀ m : ℕ, 1 ≤ m → ∀ z : ℝ, 0 < z → z < t → InClass t β (m * t + z) → E (m * t - z) < E (m * t + z))
    {u v : ℝ} (hu : InClass t β u) (hv : InClass t β v) (h : |u| < |v|) : E u < E v := by
  have off : ∀ {w : ℝ}, InClass t β w → ∀ n : ℤ, w ≠ n * t := fun {w} hw n h1 => by
    obtain ⟨k, h2 | h2⟩ := hw
    · exact hβ (n - 2 * k) (by push_cast; linarith)
    · exact hβ (2 * k - n) (by push_cast; linarith)
  have key : ∀ m : ℕ, ∀ v : ℝ, m * t < v → v < (m + 1) * t → InClass t β v → ∀ u : ℝ, 0 < u → u < v → InClass t β u →
      E u < E v := by
    intro m
    induction m with
    | zero =>
      intro v h1 h2 hv u h3 h4 hu
      rw [Nat.cast_zero, zero_add, one_mul] at h2
      obtain ⟨k, h5 | h5⟩ := hu.two hv
      · exact (no_even ht (k := k) (by linarith) (by linarith)).elim
      · exact (no_even ht (k := k) (by linarith) (by linarith)).elim
    | succ m ih =>
      intro v h1 h2 hv u h3 h4 hu
      have h5 := hs (m+1) (by omega) (v - ((m+1:ℕ):ℝ) * t) (by linarith) (by linarith) (by rwa [add_sub_cancel])
      rw [add_sub_cancel] at h5
      have h6 : InClass t β (((m+1:ℕ):ℝ) * t - (v - ((m+1:ℕ):ℝ) * t)) := by
        have h7 := hv.neg ((m+1:ℕ):ℤ)
        rw [Int.cast_natCast] at h7
        rwa [show ((m+1:ℕ):ℝ) * t - (v - ((m+1:ℕ):ℝ) * t) = 2 * ((m+1:ℕ):ℝ) * t - v by ring]
      set v' : ℝ := ((m+1:ℕ):ℝ) * t - (v - ((m+1:ℕ):ℝ) * t) with hv'
      have e : v' + v = 2 * ((m+1:ℕ):ℝ) * t := by rw [hv']; ring
      push_cast at h1 h2 e
      rcases lt_trichotomy u v' with h7 | h7 | h7
      · exact (ih v' (by linarith) (by linarith) h6 u h3 h7 hu).trans h5
      · rw [h7]; exact h5
      · obtain ⟨k, h8 | h8⟩ := hu.two hv
        · exact (no_even ht (k := k) (by linarith) (by linarith)).elim
        · refine (no_even ht (k := k - (m+1)) ?_ ?_).elim <;> (push_cast; linarith)
  have ab : ∀ {w : ℝ}, InClass t β w → InClass t β |w| ∧ E |w| = E w := fun {w} hw => by
    rcases abs_choice w with h1 | h1 <;> rw [h1]
    · exact ⟨hw, rfl⟩
    · exact ⟨by simpa using hw.neg 0, hE w⟩
  have u0 : 0 < |u| := abs_pos.2 fun h1 => off hu 0 (by simpa using h1)
  have a1 := Nat.floor_le (div_nonneg (abs_nonneg v) ht.le)
  have a2 := Nat.lt_floor_add_one (|v| / t)
  rw [le_div_iff₀ ht] at a1
  rw [div_lt_iff₀ ht] at a2
  rw [← (ab hu).2, ← (ab hv).2]
  refine key ⌊|v| / t⌋₊ |v| (a1.lt_of_ne fun h1 => off (ab hv).1 (⌊|v| / t⌋₊ : ℤ) ?_) a2 (ab hv).1 |u| u0 h (ab hu).1
  rw [Int.cast_natCast]; exact h1.symm

section Regimes
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {𝓜 : Model X μ} {Γ : Chars X μ} {h : Heights 𝓜 Γ} {H T : ℕ → X → ℝ} {V : X → ℝ → ℝ} {c : ℝ → X}

/-- G_n is harmonic for 0 < y < t, n ≥ 2, at every x. -/
theorem TieData.gap_harm (D : TieData h H T V c) {n : ℕ} (hn : 2 ≤ n) :
    HarmonicOnNhd (fun w : ℂ => h.G (h.IM H) n (c w.re) w.im) {w | 0 < w.im ∧ w.im < h.t} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro w hw
  have ht := h.t_pos
  have a : |w.im + 0| < h.t := by rw [add_zero]; exact abs_lt.2 ⟨by linarith [hw.1], hw.2⟩
  have e : ((k+2:ℕ):ℝ) - 1 = k + 1 := by push_cast; ring
  have p : 0 ≤ (k:ℝ) * h.t := by positivity
  refine (harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).2
    ((((D.harm_U (((k:ℝ) + 1) * h.t) (w := w) (Or.inl (by nlinarith [hw.1]))).sub
      (D.harm_U (-(((k:ℝ) + 1) * h.t)) (w := w) (Or.inl (by nlinarith [hw.2])))).sub (D.harm_IM_shift (k+2) 0 w a)).sub
        (D.harm_IM_shift k 0 w a))
  show h.G (h.IM H) (k+2) (c v.re) v.im = h.U (c v.re) (((k:ℝ) + 1) * h.t + v.im) - h.U (c v.re) (-(((k:ℝ) + 1) * h.t) + v.im) -
    h.IM H (k+2+1) (c v.re) (v.im + 0) - h.IM H (k+1) (c v.re) (v.im + 0)
  unfold Heights.G
  rw [add_zero, e, show -(((k:ℝ) + 1) * h.t) + v.im = -(((k:ℝ) + 1) * h.t - v.im) by ring, D.even]
  rfl

/-- G_n does not depend on the choice of the functions I_n with (5.3). -/
theorem gap_IM (D : TieData h H T V c) {I : ℕ → X → ℝ → ℝ} (hI : h.Momentum H I) {n : ℕ} (hn : 2 ≤ n) (x : X) {y : ℝ}
    (hy : |y| < h.t) : h.G I n x y = h.G (h.IM H) n x y := by
  rw [← edge_G D.pot D.bm hI hn x hy, ← edge_G D.pot D.bm (h.IM_momentum D.bm) hn x hy]

/-- **13b_precision.tex:104-119 for both regimes Δ ≥ 1**: off ties the edge of larger absolute height is stronger. -/
theorem offtie_axis (D : TieData h H T V c) (x : X)
    (hG : ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < h.t → 0 < h.G (h.IM H) n x y) {β β' : ℝ} (hβ : ∀ n : ℤ, β ≠ n * h.t)
    (h1 : |β| < |β'|) (h2 : InClass h.t β β') : h.edgeL V x β < h.edgeL V x β' := by
  refine height_order h.t_pos (fun u => Heights.edgeL_even D.pot D.even x u) hβ (fun m hm z z0 z1 _ => ?_) (.refl _ _) h2 h1
  have h3 := edge_G D.pot D.bm (h.IM_momentum D.bm) (show 2 ≤ m+1 by omega) x (abs_lt.2 ⟨by linarith [h.t_pos], z1⟩)
  rw [show ((m+1:ℕ):ℝ) - 1 = m by push_cast; ring] at h3
  linarith [hG (m+1) (by omega) z z0 z1]
end Regimes

/-- A family of solutions for all (z,b) with a given member. -/
theorem exists_family {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {s : X → ℝ}
    {a : ℕ → X → ℝ} {g : ℝ} (h : ∀ z, HalfLineStatement μ s a g z) {b z : ℝ} {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ s g b z l)
    (hT : LinearTBA μ s (fun j x => fill (l j x)) T) : ∃ l' T' : ℝ → ℝ → ℕ → X → ℝ,
      (∀ z b, NonlinearTBA μ s g b z (l' z b)) ∧ (∀ z b, LinearTBA μ s (fun j x => fill (l' z b j x)) (T' z b)) ∧
        l' z b = l ∧ T' z b = T := by
  classical
  have h1 : ∀ z b, ∃ l T, NonlinearTBA μ s g b z l ∧ LinearTBA μ s (fun j x => fill (l j x)) T := fun z b => by
    obtain ⟨l, T, u, t, h2, h3, -⟩ := h z
    exact ⟨l b, T b, (h2 b).1, (h3 b).1⟩
  choose l₀ T₀ h2 h3 using h1
  refine ⟨fun z' b' => if z' = z ∧ b' = b then l else l₀ z' b', fun z' b' => if z' = z ∧ b' = b then T else T₀ z' b',
    fun z' b' => ?_, fun z' b' => ?_, by simp, by simp⟩
  · by_cases e : z' = z ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := e; simpa using hl
    · simpa only [e, ite_false] using h2 z' b'
  · by_cases e : z' = z ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := e; simpa using hT
    · simpa only [e, ite_false] using h3 z' b'

/-- From the plane ℝ × ℝ to ℂ. -/
theorem ae_complex {P : ℝ × ℝ → Prop} (h : ∀ᵐ p, P p) : ∀ᵐ w : ℂ, P (w.re, w.im) :=
  Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h

section Isotropic
variable {b z : ℝ} {l T : ℕ → ℝ → ℝ} (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
  (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
include hl hT

/-- **G_n > 0 from Proposition 3.2** (10_axisroots.tex:13-19), Δ = 1, every real b, z and every x. -/
theorem gap_isotropic {I : ℕ → ℝ → ℝ → ℝ} (hI : DataLine (lineModel.XAx (holes l T)) I) {n : ℕ} (hn : 2 ≤ n) (x : ℝ) {y : ℝ}
    (h0 : 0 < y) (h1 : y < 1) : 0 < lineHeights.G I n x y := by
  obtain ⟨ν, m, ν0, ν1, hm, hn', hz⟩ := AxPass.exists_density b z 1
  have _ : ∀ L, Nonempty (Sector L (m L)) := fun L => Q.Generic.sector_index_nonempty (hm L)
  choose V₀ f hJ using fun L => exists_jointZ (z := 0) (Or.inl (map_zero _)) true L (m L) 1 0 0
  choose q hF using fun L => (hJ L).fixed (Or.inl (map_zero _))
  obtain ⟨r, hr⟩ := exists_roots_isotropic hF
  obtain ⟨l', T', hl', hT', rfl, rfl⟩ := exists_family lemma_4_1_isotropic hl hT
  obtain ⟨ψ, hψ, h2⟩ := exponents_isotropic hl' hT' hI hF hr hn' strictMono_id hm ν0 hz ν1
  obtain ⟨ω, h3⟩ := h2.exists
  obtain ⟨χ, μ, hχ, h4, -⟩ := exists_weak_isotropic hF hr hn' (strictMono_id.comp hψ) ω
  obtain ⟨-, -, θ, -, κ, h5⟩ := h3 χ μ hχ h4
  have D := tieData_line hl hT rfl
  have hM := momentum_line hl' hT' hI
  have h6 : ∀ᵐ w : ℂ, w ∈ {w : ℂ | 0 < w.im ∧ w.im < lineHeights.t} →
      0 < lineHeights.G (lineHeights.IM (holes (l' z b) (T' z b))) n w.re w.im :=
    (ae_complex h5).mono fun w h7 h8 => by
      obtain ⟨γ, γ0, -, h9⟩ := ((h7 h8.1 h8.2 n (by omega)).2.2 hn).2.2.2
      rw [← gap_IM D hM hn w.re (abs_lt.2 ⟨by linarith [h8.1, lineHeights.t_pos], h8.2⟩)]
      exact γ0.trans_le h9
  have h7 := pos_of_ae ((isOpen_lt continuous_const Complex.continuous_im).and
    (isOpen_lt Complex.continuous_im continuous_const)) (D.gap_harm hn) h6 (w := pt x y) (by
      show 0 < (pt x y).im ∧ (pt x y).im < lineHeights.t
      rw [pt_im]; exact ⟨h0, h1⟩)
  rw [pt_re, pt_im] at h7
  rw [gap_IM D hM hn x (abs_lt.2 ⟨by linarith [lineHeights.t_pos], h1⟩)]
  exact h7

variable {V : ℝ → ℝ → ℝ}
  (hV : V = VL (target volume 1 (fun j x => T j x - holes l T j x) fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))
include hV

/-- B(x,y) > 0 for 0 < |y| < 1 at every x, Δ = 1. -/
theorem tieL_off (j : ℕ) {w : ℂ} (h0 : w.im ≠ 0) (hw : |w.im| < 1) : 0 < tieL V j w := by
  rw [← tieB_line]
  exact tieB_off (tieData_line hl hT hV) (fun n hn x y y0 y1 => gap_isotropic hl hT
    ((dataLine_iff fun n => (line_holes hl hT n).2).2 (lineHeights.IM_momentum fun n => (line_holes hl hT n).2)) hn x y0 y1)
    j h0 hw

/-- The hypothesis `hoff` of `tie_isotropic_hopf`, `arc_isotropic` and `margin_isotropic`. -/
theorem tieL_germ (x₀ : ℝ) (j : ℕ) : ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < tieL V j w := by
  have h1 : Tendsto (fun w : ℂ => |w.im|) (𝓝 (x₀ : ℂ)) (𝓝 |(x₀ : ℂ).im|) := Complex.continuous_im.abs.tendsto _
  have h2 : ∀ᶠ w : ℂ in 𝓝 (x₀ : ℂ), |w.im| < 1 := h1.eventually_lt_const (by simp)
  filter_upwards [h2] with w h3 h0
  exact tieL_off hl hT hV j h0 h3

/-- 13b_precision.tex:187-188 at Δ = 1 without a hypothesis on B. -/
theorem margin_line {K : Set ℝ} (hK : IsCompact K) (h0 : (0:ℝ) ∉ K) (N : ℕ) :
    ∃ ε, 0 < ε ∧ ∀ j ≤ N, ∀ i < j, i % 2 = j % 2 → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
      ε ≤ min (edgeLine V x (j + y)) (edgeLine V x (-j + y)) - max (edgeLine V x (i + y)) (edgeLine V x (-i + y)) :=
  margin_isotropic hl hT hV hK h0 (fun x₀ _ i => tieL_germ hl hT hV x₀ i) N

/-- 13b_precision.tex:104-119, Δ = 1: off ties the edge of larger absolute height is stronger. -/
theorem offtie_isotropic (x : ℝ) {β β' : ℝ} (hβ : ∀ n : ℤ, β ≠ n) (h1 : |β| < |β'|)
    (h2 : ∃ k : ℤ, β' = β + 2 * k ∨ β' = -β + 2 * k) : edgeLine V x β < edgeLine V x β' := by
  have e : ∀ v, edgeLine V x v = lineHeights.edgeL V x v := fun v => rfl
  rw [e, e]
  refine offtie_axis (tieData_line hl hT hV) x (fun n hn y y0 y1 => gap_isotropic hl hT
    ((dataLine_iff fun n => (line_holes hl hT n).2).2 (lineHeights.IM_momentum fun n => (line_holes hl hT n).2)) hn x y0 y1)
    (fun n h3 => hβ n (h3.trans (mul_one _))) h1 ?_
  obtain ⟨k, h3⟩ := h2
  exact ⟨k, by rwa [show lineHeights.t = 1 from rfl, mul_one]⟩
end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
  (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
  (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
include hΔ hl hT

/-- **G_n > 0 from Proposition 3.2** (10_axisroots.tex:13-19), Δ > 1, every real b, z and every x. -/
theorem gap_easyAxis {I : ℕ → Circ → ℝ → ℝ} (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes l T)) I) {n : ℕ}
    (hn : 2 ≤ n) (x : Circ) {y : ℝ} (h0 : 0 < y) (h1 : y < Real.arcosh Δ) : 0 < (circHeights Δ hΔ).G I n x y := by
  obtain ⟨ν, m, ν0, ν1, hm, hn', hz⟩ := AxPass.exists_density b z Δ
  have _ : ∀ L, Nonempty (Sector L (m L)) := fun L => Q.Generic.sector_index_nonempty (hm L)
  choose V₀ f hJ using fun L => exists_jointZ (z := Complex.I) (Or.inr Complex.conj_I) true L (m L) (Real.arcosh Δ) 0 0
  choose q hF using fun L => (hJ L).fixed (Or.inr Complex.conj_I)
  obtain ⟨r, hr⟩ := exists_roots_easyAxis hF
  obtain ⟨l', T', hl', hT', rfl, rfl⟩ := exists_family (lemma_4_1_easyAxis hΔ) hl hT
  obtain ⟨ψ, hψ, h2⟩ := exponents_easyAxis hΔ hl' hT' hI hF hr hn' strictMono_id hm ν0 hz ν1
  obtain ⟨ω, h3⟩ := h2.exists
  obtain ⟨χ, μ, _, hχ, h4, -⟩ := exists_weak_easyAxis hF hr hn' (strictMono_id.comp hψ) ω
  obtain ⟨-, -, θ, -, κ, h5⟩ := h3 χ μ hχ h4
  have D := tieData_circ hΔ hl hT rfl rfl
  have hM := momentum_circle hΔ hl' hT' hI
  set h := circHeights Δ hΔ
  have h6 : ∀ᵐ p : ℝ × ℝ, p.1 ∈ Ioc (0:ℝ) (2*π) → 0 < p.2 → p.2 < h.t →
      0 < h.G (h.IM (holes (l' z b) (T' z b))) n (p.1 : Circ) p.2 := by
    rw [show ((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume : Measure ℝ)) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioc (0:ℝ) (2*π) ×ˢ univ) by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ],
      ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)] at h5
    refine h5.mono fun p h7 h8 h9 h10 => ?_
    obtain ⟨γ, γ0, -, h11⟩ := ((h7 ⟨h8, mem_univ _⟩ h9 h10 n (by omega)).2.2 hn).2.2.2
    rw [← gap_IM D hM hn (p.1 : Circ) (abs_lt.2 ⟨by linarith [h9, h.t_pos], h10⟩)]
    exact γ0.trans_le h11
  have o : IsOpen {w : ℂ | 0 < w.im ∧ w.im < h.t} :=
    (isOpen_lt continuous_const Complex.continuous_im).and (isOpen_lt Complex.continuous_im continuous_const)
  have o' : IsOpen {w : ℂ | 0 < w.re ∧ w.re < 2 * π} :=
    (isOpen_lt continuous_const Complex.continuous_re).and (isOpen_lt Complex.continuous_re continuous_const)
  have h7 : ∀ w ∈ {w : ℂ | 0 < w.re ∧ w.re < 2 * π} ∩ {w : ℂ | 0 < w.im ∧ w.im < h.t},
      0 < h.G (h.IM (holes (l' z b) (T' z b))) n (w.re : Circ) w.im := fun w hw =>
    pos_of_ae (o'.inter o) ((D.gap_harm hn).mono inter_subset_right)
      ((ae_complex h6).mono fun v h8 h9 => h8 ⟨h9.1.1, h9.1.2.le⟩ h9.2.1 h9.2.2) hw
  have h8 : ∀ x : Circ, x ≠ 0 → ∀ y, 0 < y → y < h.t → 0 < h.G (h.IM (holes (l' z b) (T' z b))) n x y := fun x hx y y0 y1 => by
    have h9 : secC x ∈ Ioc (0:ℝ) (2*π) := by
      have h : secC x ∈ Ioc (0:ℝ) (0 + 2*π) := (AddCircle.equivIoc (2*π) 0 x).2
      rwa [zero_add] at h
    have h10 : secC x ≠ 2 * π := fun e => hx (by rw [← secC_coe x, e]; exact AddCircle.coe_period _)
    have h11 := h7 (pt (secC x) y) ⟨by show 0 < (pt _ _).re ∧ (pt _ _).re < _; rw [pt_re]; exact ⟨h9.1, h9.2.lt_of_ne h10⟩,
      by show 0 < (pt _ _).im ∧ (pt _ _).im < _; rw [pt_im]; exact ⟨y0, y1⟩⟩
    rwa [pt_re, pt_im, secC_coe] at h11
  have h9 : ∀ᵐ p : ℝ × ℝ, (p.1 : Circ) ≠ 0 := by
    have h10 : ({x : ℝ | (x : Circ) = 0}).Countable := by
      refine (countable_range fun k : ℤ => k • (2 * π)).mono fun x hx => ?_
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 (show (x : Circ) = 0 from hx)
      exact ⟨k, hk⟩
    exact Measure.quasiMeasurePreserving_fst.ae (h10.ae_notMem volume)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h10 := pos_of_ae o (D.gap_harm hn) ((ae_complex h9).mono fun w h11 h12 => h8 _ h11 _ h12.1 h12.2) (w := pt x y) (by
    show 0 < (pt x y).im ∧ (pt x y).im < h.t
    rw [pt_im]; exact ⟨h0, h1⟩)
  rw [pt_re, pt_im] at h10
  rw [gap_IM D hM hn _ (abs_lt.2 ⟨by linarith [show 0 < h.t from h.t_pos, show h.t = Real.arcosh Δ from rfl], h1⟩)]
  exact h10

variable {V : Circ → ℝ → ℝ} {t : ℝ} (ht : t = Real.arcosh Δ)
  (hV : V = VC (target volume t (fun j x => T j x - holes l T j x) fun x v => (Sum.inl (x, v) : Cyl)))
include ht hV

/-- B(x,y) > 0 for 0 < |y| < t at every x, Δ > 1. -/
theorem tieC_off (j : ℕ) {w : ℂ} (h0 : w.im ≠ 0) (hw : |w.im| < t) : 0 < tieC t V j w := by
  have D := tieData_circ hΔ hl hT ht hV
  subst ht
  exact tieB_off D (fun n hn x y y0 y1 => gap_easyAxis hΔ hl hT
    ((dataCirc_iff hΔ (circ_holes hΔ hl hT)).2 ((circHeights Δ hΔ).IM_momentum D.bm)) hn (x : Circ) y0 y1) j h0 hw

/-- The hypothesis `hoff` of `tie_easyAxis_hopf`, `arc_easyAxis` and `margin_easyAxis`. -/
theorem tieC_germ (x₀ : ℝ) (j : ℕ) : ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < tieC t V j w := by
  have h0 : 0 < t := by rw [ht]; exact Real.arcosh_pos hΔ
  have h1 : Tendsto (fun w : ℂ => |w.im|) (𝓝 (x₀ : ℂ)) (𝓝 |(x₀ : ℂ).im|) := Complex.continuous_im.abs.tendsto _
  have h2 : ∀ᶠ w : ℂ in 𝓝 (x₀ : ℂ), |w.im| < t := h1.eventually_lt_const (by simpa using h0)
  filter_upwards [h2] with w h3 h4
  exact tieC_off hΔ hl hT ht hV j h4 h3

/-- 13b_precision.tex:187-188 for Δ > 1 without a hypothesis on B. -/
theorem margin_circ {K : Set ℝ} (hK : IsCompact K) (h0 : ∀ x ∈ K, (x : Circ) ≠ 0) (N : ℕ) :
    ∃ ε, 0 < ε ∧ ∀ j ≤ N, ∀ i < j, i % 2 = j % 2 → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
      ε ≤ min (edgeCirc t V x (j * t + y)) (edgeCirc t V x (-(j * t) + y)) -
        max (edgeCirc t V x (i * t + y)) (edgeCirc t V x (-(i * t) + y)) :=
  margin_easyAxis hΔ hl hT ht hV hK h0 (fun x₀ _ i => tieC_germ hΔ hl hT ht hV x₀ i) N

/-- 13b_precision.tex:104-119, Δ > 1: off ties the edge of larger absolute height is stronger. -/
theorem offtie_easyAxis (x : ℝ) {β β' : ℝ} (hβ : ∀ n : ℤ, β ≠ n * t) (h1 : |β| < |β'|)
    (h2 : ∃ k : ℤ, β' = β + 2 * k * t ∨ β' = -β + 2 * k * t) : edgeCirc t V x β < edgeCirc t V x β' := by
  have D := tieData_circ hΔ hl hT ht hV
  subst ht
  exact offtie_axis D (x : Circ) (fun n hn y y0 y1 => gap_easyAxis hΔ hl hT
    ((dataCirc_iff hΔ (circ_holes hΔ hl hT)).2 ((circHeights Δ hΔ).IM_momentum D.bm)) hn (x : Circ) y0 y1) hβ h1 h2
end EasyAxis

#print axioms gap_isotropic
#print axioms gap_easyAxis
#print axioms tieL_off
#print axioms tieL_germ
#print axioms tieC_off
#print axioms tieC_germ
#print axioms margin_line
#print axioms margin_circ
#print axioms offtie_isotropic
#print axioms offtie_easyAxis

end XXZ.AnnalsGibbs.TBA.Original
