import Original56.Glue
import Original56.Chain
import AnnalsGibbs.ClaudeTBAGapC13
import AnnalsGibbs.ClaudeTBAMainH2
import AnnalsGibbs.ClaudeTBAThmI

/-!
(1.6) for Δ = 1 and Δ > 1 from the distributional Laplacian (10_axisroots.tex:143-175).

The premise is the pair of formulas of lines 146-152 for V((j-1)t+y) - V((j+1)t+y), almost everywhere for 0 < |y| < t and all
j ≥ 1; they follow from (5.3) by the substitutions y → y, t+y and y → -y, t-y (`Axis.vertex_isotropic`, `Axis.vertex_easyAxis`).
`wall_line`, `wall_circ`: the functions I_{n+2} of (3.16) are harmonic for |y| < t, vanish for y = 0, their normal derivative is
bounded and has the limits πX_{n+2} at y = 0 and π(a_{n+1} - H_{n+1}) = πCX_{n+2} at y = t.
`strip_isotropic`, `strip_easyAxis`: the distributional Laplacian of the two formulas is 2πρ_j dx on the line y = 0, so that
μ_{j-1} - μ_{j+1} = ρ_j dx on this line and the two translates agree off the line.
`law_isotropic`, `law_easyAxis`: summation in steps of two, reflection and the total mass give (1.6), without mass at infinity.
-/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Axis Lim LogQuad
open scoped LogQuad

/-- I_1 = 0 and X_1 = 0. -/
theorem wall_zero (t : ℝ) : Wall t (fun _ _ => 0) (fun _ => 0) (fun _ => 0) where
  harm := fun w _ => harmonicAt_const 0
  zero := fun _ => rfl
  bdd := ⟨0, fun x y _ => by simp⟩
  mid := fun x => by simp
  edge := fun x => by simp

/-- The normal derivative of a function that is harmonic on the strip is continuous. -/
theorem mid_of {t : ℝ} (ht : 0 < t) {F : ℝ → ℝ → ℝ} (hF : HarmonicOnNhd (fun w : ℂ => F w.re w.im) {w | |w.im| < t}) {X : ℝ → ℝ}
    (hX : ∀ x, HasDerivAt (F x) (π * X x) 0) (x : ℝ) : Tendsto (deriv (F x)) (𝓝 0) (𝓝 (π * X x)) := by
  have hA := harm_analytic hF
  have hd : ∀ y, |y| < t → deriv (F x) y = dir (fun w : ℂ => F w.re w.im) Complex.I (pt x y) := fun y hy => by
    have h := dir_y hA (x := x) (y := y) (by show |(pt x y).im| < t; rwa [pt_im])
    simp only [pt_re, pt_im] at h
    exact h.deriv
  have h0 : |(0:ℝ)| < t := by rwa [abs_zero]
  have hc : ContinuousAt (fun y : ℝ => dir (fun w : ℂ => F w.re w.im) Complex.I (pt x y)) 0 :=
    ContinuousAt.comp (f := fun y : ℝ => pt x y) (x := 0)
      (dir_analytic hA Complex.I (pt x 0) (by show |(pt x 0).im| < t; rwa [pt_im])).continuousAt
      (pt_cont.comp (by fun_prop : Continuous fun y : ℝ => (x, y))).continuousAt
  have h1 := hc.tendsto
  rw [← hd 0 h0, (hX x).deriv] at h1
  refine h1.congr' ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h0] with y hy using (hd y hy).symm

section Isotropic
variable {b z : ℝ} {l T : ℕ → ℝ → ℝ}
  (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
  (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
  {I : ℕ → ℝ → ℝ → ℝ} (hI : DataLine (lineModel.XAx (holes l T)) I)
include hl hT hI

theorem wall_line (n : ℕ) :
    Wall 1 (I (n+2)) (lineModel.XAx (holes l T) (n+2)) (fun x => lineModel.a (n+1) x - holes l T (n+1) x) := by
  have hH := fun n => (line_holes hl hT n).2
  have hM : lineHeights.Momentum (holes l T) I := momentum_line hH hI.one hI.harm hI.zero hI.normal
  have hB : BM fun u => lineModel.a (n+1) u - holes l T (n+1) u := (lineModel.a_bm n).sub (hH n)
  obtain ⟨B, hB'⟩ := hB.bdd
  obtain ⟨d1, d2, d3⟩ := second_identity_isotropic hl hT
  refine ⟨⟨hI.harm n, hI.zero n, ⟨π * B, fun x y hy => ?_⟩, mid_of one_pos (hI.harm n) (hI.normal n)⟩, fun x => ?_⟩
  · rw [(hM.deriv n x hy).deriv, abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left (lineHeights.conv_abs_le hB hB' hy x) Real.pi_pos.le
  · exact (Main.deriv_of_eq_strip one_pos (d2 I hI (n+1) x)).2.1 ((d3 n).2 x).1

/-- 10_axisroots.tex:153-161 at Δ = 1: μ(· + i(j-1)) = μ(· + i(j+1)) + ρ_j dx on the line y = 0 of the strip |y| < 1. -/
theorem strip_isotropic {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ]
    (hV : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j →
      (-1 < p.2 → p.2 < 0 → VL μ p.1 ((j:ℝ) - 1 + p.2) - VL μ p.1 ((j:ℝ) + 1 + p.2) = I j p.1 p.2 - I (j+1) p.1 (1 + p.2)) ∧
      (0 < p.2 → p.2 < 1 → VL μ p.1 ((j:ℝ) - 1 + p.2) - VL μ p.1 ((j:ℝ) + 1 + p.2) =
        -I (j+2) p.1 p.2 - I (j+1) p.1 (1 - p.2))) {j : ℕ} (hj : 1 ≤ j) :
    (low (mL μ) (((j:ℝ) - 1) * 1)).restrict (univ ×ˢ Ioo (-1) 1) =
      (low (mL μ) (((j:ℝ) + 1) * 1)).restrict (univ ×ˢ Ioo (-1) 1) +
        (volume.withDensity fun x => ENNReal.ofReal (T j x - holes l T j x)).map fun x => (x, (0:ℝ)) := by
  have hH := fun n => (line_holes hl hT n).2
  have hM : lineHeights.Momentum (holes l T) I := momentum_line hH hI.one hI.harm hI.zero hI.normal
  have hw : ∃ Y, Wall 1 (I j) (lineModel.XAx (holes l T) j) Y := by
    obtain rfl | ⟨n, rfl⟩ : j = 1 ∨ ∃ n, j = n + 2 := by
      rcases Nat.lt_or_ge 1 j with h | h
      exacts [Or.inr ⟨j - 2, by omega⟩, Or.inl (by omega)]
    · have e : I 1 = fun _ _ => 0 := funext fun x => funext fun y => hI.one x y
      rw [e]; exact ⟨_, wall_zero 1⟩
    · exact ⟨_, wall_line hl hT hI n⟩
  obtain ⟨Y, hY⟩ := hw
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  obtain ⟨f, hK, hf⟩ := edge_kink one_pos le_rfl hY.toMid (wall_line hl hT hI n) (wall_line hl hT hI (n+1)).toMid fun x y hy =>
    hM.odd lineHeights hH (fun y x => KiL_odd _ y x) (by omega) x hy
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  have e : (fun x => (2 * (lineModel.a (n+1) x - holes l T (n+1) x) - lineModel.XAx (holes l T) (n+1) x -
      lineModel.XAx (holes l T) (n+1+2) x) / 2) = fun x => T (n+1) x - holes l T (n+1) x :=
    funext fun x => jumpX_eq lineModel hl hT hj x
  rw [e] at hK
  have D := Densities.of_competitor (equilibrium_competitor lineModel hl hT)
  have hd := holes_data lineModel hl hT
  refine strip_line μ one_pos hK (D.intρ (n+1) hj) (fun x => ?_) ?_
  · have h1 : 0 < fill (l (n+1) x) * T (n+1) x := hd.2 n x
    have h2 := (mul_pos_iff_of_pos_left (fill_pos _)).1 h1
    show 0 ≤ T (n+1) x - fill (l (n+1) x) * T (n+1) x
    nlinarith [fill_lt_one (l (n+1) x)]
  · have h0 : ∀ᵐ q : ℝ × ℝ, q.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0)
    filter_upwards [hV, h0] with q h1 h2 h3
    obtain ⟨h4, h5⟩ := h1 (n+1) hj
    obtain ⟨h6, h7⟩ := abs_lt.1 h3
    rw [hf q.1 q.2 (abs_pos.2 h2) h3, mul_one, mul_one]
    rcases lt_or_gt_of_ne h2 with h8 | h8
    · rw [ite_eq_left h8]; exact h4 h6 h8
    · rw [ite_eq_right (not_lt.2 h8.le)]; exact h5 h8 h7

omit hI in
/-- **(1.6) at Δ = 1 from the distributional Laplacian** (10_axisroots.tex:143-175).  μ is a finite measure on ℂ ∪ {∞}, invariant
under conjugation, of total mass Σ_j j∫ρ_j, whose potential satisfies the two formulas of lines 146-152 almost everywhere. -/
theorem law_isotropic (hI : DataLine (lineModel.XAx (holes l T)) I) {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ]
    (hμ : μ.map (OnePoint.map (starRingEnd ℂ)) = μ) (hν : μ.real univ = densityTBA volume (holes l T) T)
    (hV : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j →
      (-1 < p.2 → p.2 < 0 → VL μ p.1 ((j:ℝ) - 1 + p.2) - VL μ p.1 ((j:ℝ) + 1 + p.2) = I j p.1 p.2 - I (j+1) p.1 (1 + p.2)) ∧
      (0 < p.2 → p.2 < 1 → VL μ p.1 ((j:ℝ) - 1 + p.2) - VL μ p.1 ((j:ℝ) + 1 + p.2) =
        -I (j+2) p.1 p.2 - I (j+1) p.1 (1 - p.2))) :
    mL μ = strM volume 1 (fun j x => T j x - holes l T j x) ∧ μ {OnePoint.infty} = 0 ∧
    μ = target volume 1 (fun j x => T j x - holes l T j x) (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) := by
  have h1 := chain (κ := volume) (ρ := fun j x => T j x - holes l T j x) one_pos (mL_symm hμ) fun j hj =>
    strip_isotropic hl hT hI hV hj
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  have C := equilibrium_competitor lineModel hl hT
  have D := Densities.of_competitor C
  have hm : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) := by fun_prop
  have hco : Measurable ((↑) : ℂ → OnePoint ℂ) := OnePoint.continuous_coe.measurable
  have hf : fin μ = (strM volume 1 fun j x => T j x - holes l T j x).map fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I := by
    rw [← h1]; exact fin_eq μ
  have h2 : μ.real univ = (∑' j : ℕ, (j:ℝ) * ∫ x, (T j x - holes l T j x)) + μ.real {OnePoint.infty} := by
    rw [mass_split μ]
    congr 1
    rw [← strM_real D.intρ D.nonneg D.summ (t := 1), hf, measureReal_def, measureReal_def,
      Measure.map_apply hm MeasurableSet.univ, preimage_univ]
  have h3 : μ.real {OnePoint.infty} = 0 := by rw [← (densityTBA_eq C).1, ← hν] at h2; linarith
  have h4 : μ {OnePoint.infty} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h3
  refine ⟨h1, h4, ?_⟩
  conv_lhs => rw [split μ]
  rw [hf, Measure.map_map hco hm, h4, zero_smul, add_zero]
  exact strM_map (pt := fun (x v : ℝ) => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) 1 _ (hco.comp hm)

end Isotropic

/-- A set of measure zero on the cylinder has measure zero on the covering plane. -/
theorem cover_qmp : QuasiMeasurePreserving (fun q : ℝ × ℝ => ((q.1 : Circ), q.2)) volume
    ((volume : Measure Circ).prod (volume : Measure ℝ)) :=
  Ang.coe_qmp.prodMap (QuasiMeasurePreserving.id volume)

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
  (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
  (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
  {I : ℕ → Circ → ℝ → ℝ} (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes l T)) I)
include hl hT hI

theorem wall_circ (n : ℕ) : Wall (Real.arcosh Δ) (fun x => I (n+2) (x : Circ))
    (fun x => (circleModel Δ hΔ).XAx (holes l T) (n+2) (x : Circ))
    (fun x => (circleModel Δ hΔ).a (n+1) (x : Circ) - holes l T (n+1) (x : Circ)) := by
  have ht := Real.arcosh_pos hΔ
  have hc := fun n => circ_holes hΔ hl hT n
  have hM : (circHeights Δ hΔ).Momentum (holes l T) I := momentum_circ hΔ hc hI.one hI.harm hI.zero hI.normal
  have hB : BM fun u => (circleModel Δ hΔ).a (n+1) u - holes l T (n+1) u :=
    ((circleModel Δ hΔ).a_bm n).sub (Reg.of_circ (hc n)).bm
  obtain ⟨B, hB'⟩ := hB.bdd
  obtain ⟨d1, d2, d3⟩ := second_identity_easyAxis hΔ hl hT
  refine ⟨⟨hI.harm n, fun x => hI.zero n x, ⟨π * B, fun x y hy => ?_⟩, mid_of ht (hI.harm n) fun x => hI.normal n x⟩, fun x => ?_⟩
  · rw [(hM.deriv n (x : Circ) hy).deriv, abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left ((circHeights Δ hΔ).conv_abs_le hB hB' hy x) Real.pi_pos.le
  · exact (Main.deriv_of_eq_strip ht (d2 I hI (n+1) x)).2.1 ((d3 n).2 x).1

/-- 10_axisroots.tex:153-161 for Δ > 1, t = arcosh Δ: μ(· + i(j-1)t) = μ(· + i(j+1)t) + ρ_j dx on the line y = 0 of the strip
|y| < t. -/
theorem strip_easyAxis {μ : Measure Cyl} [IsFiniteMeasure μ]
    (hV : ∀ᵐ p ∂((volume : Measure Circ).prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j →
      (-Real.arcosh Δ < p.2 → p.2 < 0 →
        VC μ p.1 (((j:ℝ) - 1) * Real.arcosh Δ + p.2) - VC μ p.1 (((j:ℝ) + 1) * Real.arcosh Δ + p.2) =
          I j p.1 p.2 - I (j+1) p.1 (Real.arcosh Δ + p.2)) ∧
      (0 < p.2 → p.2 < Real.arcosh Δ →
        VC μ p.1 (((j:ℝ) - 1) * Real.arcosh Δ + p.2) - VC μ p.1 (((j:ℝ) + 1) * Real.arcosh Δ + p.2) =
          -I (j+2) p.1 p.2 - I (j+1) p.1 (Real.arcosh Δ - p.2))) {j : ℕ} (hj : 1 ≤ j) :
    (low (mC μ) (((j:ℝ) - 1) * Real.arcosh Δ)).restrict (univ ×ˢ Ioo (-Real.arcosh Δ) (Real.arcosh Δ)) =
      (low (mC μ) (((j:ℝ) + 1) * Real.arcosh Δ)).restrict (univ ×ˢ Ioo (-Real.arcosh Δ) (Real.arcosh Δ)) +
        (volume.withDensity fun x => ENNReal.ofReal (T j x - holes l T j x)).map fun x => (x, (0:ℝ)) := by
  have ht := Real.arcosh_pos hΔ
  have hc := fun n => circ_holes hΔ hl hT n
  have hH : ∀ n, BM (holes l T (n+1)) := fun n => (Reg.of_circ (hc n)).bm
  have hM : (circHeights Δ hΔ).Momentum (holes l T) I := momentum_circ hΔ hc hI.one hI.harm hI.zero hI.normal
  have hw : ∃ Y, Wall (Real.arcosh Δ) (fun x => I j (x : Circ)) (fun x => (circleModel Δ hΔ).XAx (holes l T) j (x : Circ)) Y := by
    obtain rfl | ⟨n, rfl⟩ : j = 1 ∨ ∃ n, j = n + 2 := by
      rcases Nat.lt_or_ge 1 j with h | h
      exacts [Or.inr ⟨j - 2, by omega⟩, Or.inl (by omega)]
    · have e : (fun x : ℝ => I 1 (x : Circ)) = fun _ _ => 0 := funext fun x => funext fun y => hI.one x y
      rw [e]; exact ⟨_, wall_zero _⟩
    · exact ⟨_, wall_circ hΔ hl hT hI n⟩
  obtain ⟨Y, hY⟩ := hw
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  obtain ⟨f, hK, hf⟩ := edge_kink ht le_rfl hY.toMid (wall_circ hΔ hl hT hI n) (wall_circ hΔ hl hT hI (n+1)).toMid fun x y hy =>
    hM.odd (circHeights Δ hΔ) hH (fun y x => KiC_odd _ y x) (by omega) (x : Circ) hy
  have e : (fun x : ℝ => (2 * ((circleModel Δ hΔ).a (n+1) (x : Circ) - holes l T (n+1) (x : Circ)) -
      (circleModel Δ hΔ).XAx (holes l T) (n+1) (x : Circ) - (circleModel Δ hΔ).XAx (holes l T) (n+1+2) (x : Circ)) / 2) =
      fun x : ℝ => (fun u : Circ => T (n+1) u - holes l T (n+1) u) (x : Circ) :=
    funext fun x => jumpX_eq (circleModel Δ hΔ) hl hT hj (x : Circ)
  rw [e] at hK
  have hd := holes_data (circleModel Δ hΔ) hl hT
  obtain ⟨CT, hCT⟩ := hT.bdd
  refine strip_circ μ ht hK (BM.sub ⟨hT.meas _ hj, CT, hCT _ hj⟩ (hH n)) (fun x => ?_) ?_
  · have h1 : 0 < fill (l (n+1) x) * T (n+1) x := hd.2 n x
    have h2 := (mul_pos_iff_of_pos_left (fill_pos _)).1 h1
    show 0 ≤ T (n+1) x - fill (l (n+1) x) * T (n+1) x
    nlinarith [fill_lt_one (l (n+1) x)]
  · have h0 : ∀ᵐ q : ℝ × ℝ, q.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0)
    filter_upwards [cover_qmp.ae hV, h0] with q h1 h2 h3
    obtain ⟨h4, h5⟩ := h1 (n+1) hj
    obtain ⟨h6, h7⟩ := abs_lt.1 h3
    rw [hf q.1 q.2 (abs_pos.2 h2) h3]
    rcases lt_or_gt_of_ne h2 with h8 | h8
    · rw [ite_eq_left h8]; exact h4 h6 h8
    · rw [ite_eq_right (not_lt.2 h8.le)]; exact h5 h8 h7

omit hI in
/-- **(1.6) for Δ > 1 from the distributional Laplacian** (10_axisroots.tex:143-175), t = arcosh Δ.  μ is a finite measure on the
cylinder with its two ends, invariant under conjugation, of total mass Σ_j j∫ρ_j, whose potential satisfies the two formulas of
lines 146-152 almost everywhere. -/
theorem law_easyAxis (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes l T)) I) {μ : Measure Cyl} [IsFiniteMeasure μ]
    (hμ : μ.map conjCyl = μ) (hν : μ.real univ = densityTBA volume (holes l T) T)
    (hV : ∀ᵐ p ∂((volume : Measure Circ).prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j →
      (-Real.arcosh Δ < p.2 → p.2 < 0 →
        VC μ p.1 (((j:ℝ) - 1) * Real.arcosh Δ + p.2) - VC μ p.1 (((j:ℝ) + 1) * Real.arcosh Δ + p.2) =
          I j p.1 p.2 - I (j+1) p.1 (Real.arcosh Δ + p.2)) ∧
      (0 < p.2 → p.2 < Real.arcosh Δ →
        VC μ p.1 (((j:ℝ) - 1) * Real.arcosh Δ + p.2) - VC μ p.1 (((j:ℝ) + 1) * Real.arcosh Δ + p.2) =
          -I (j+2) p.1 p.2 - I (j+1) p.1 (Real.arcosh Δ - p.2))) :
    mC μ = strM volume (Real.arcosh Δ) (fun j x => T j x - holes l T j x) ∧ (∀ e, μ {Sum.inr e} = 0) ∧
    μ = target volume (Real.arcosh Δ) (fun j x => T j x - holes l T j x) (fun x v => (Sum.inl (x, v) : Cyl)) := by
  have h1 := chain (κ := volume) (ρ := fun j x => T j x - holes l T j x) (Real.arcosh_pos hΔ) (mC_symm hμ) fun j hj =>
    strip_easyAxis hΔ hl hT hI hV hj
  have C := equilibrium_competitor (circleModel Δ hΔ) hl hT
  have D := Densities.of_competitor C
  have h2 : μ.real univ =
      (∑' j : ℕ, (j:ℝ) * ∫ x, (T j x - holes l T j x)) + (μ.real {Sum.inr true} + μ.real {Sum.inr false}) := by
    rw [cyl_mass, h1, strM_real D.intρ D.nonneg D.summ]
  rw [← (densityTBA_eq C).1, ← hν] at h2
  have n1 := measureReal_nonneg (μ := μ) (s := {Sum.inr true})
  have n2 := measureReal_nonneg (μ := μ) (s := {Sum.inr false})
  have h3 : ∀ e, μ {Sum.inr e} = 0 := fun e => (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by cases e <;> linarith)
  refine ⟨h1, h3, ?_⟩
  conv_lhs => rw [cyl_split μ, h1, h3, h3, zero_smul, zero_smul, add_zero, add_zero]
  exact strM_map (pt := fun (x : Circ) (v : ℝ) => (Sum.inl (x, v) : Cyl)) _ _ measurable_inl

end EasyAxis

#print axioms strip_isotropic
#print axioms law_isotropic
#print axioms strip_easyAxis
#print axioms law_easyAxis

end XXZ.AnnalsGibbs.TBA.Original
