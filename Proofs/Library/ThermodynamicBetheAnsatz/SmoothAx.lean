import AnnalsGibbs.ClaudeTBASmooth
import AnnalsGibbs.ClaudeTBAAxEqm

/-!
Smoothness of the solution of (4.2)-(4.4) (07_thermal.tex, end of Section 4.2).  At Δ = 1 the functions
T_j, H_j and l_j - l⁰_j have bounded integrable derivatives of every order.  For Δ > 1 the same holds on
the circle; the functions are written on the line, with period 2π.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff

namespace XXZ.AnnalsGibbs.TBA.Smooth
open Axis (Reg equilibrium_competitor)

/-- The operator 𝒦 on the line in terms of a single convolution. -/
theorem KOp_cv (s : ℝ → ℝ) (h : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) :
    KOp volume s h j x = cv s (fun y => (if j = 1 then 0 else h (j-1) y) + h (j+1) y) x := by
  unfold KOp
  exact Axis.conv_swap _ _ x

section Line
variable {b z : ℝ} {l T : ℕ → ℝ → ℝ}

theorem line_reg (hl : NonlinearTBA volume lineModel.S.s 1 b z l)
    (hT : LinearTBA volume lineModel.S.s (fun j x => fill (l j x)) T) {j : ℕ} (hj : 1 ≤ j) :
    Reg volume (holes l T j) ∧ Reg volume (fun x => soft (l j x) - soft (lref z j)) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have eT : T (n+1) = lineModel.T z b (n+1) := funext fun x => (lineModel.solution_eq hl hT (by omega) x).2
  have el : l (n+1) = lineModel.l z b (n+1) := funext fun x => (lineModel.solution_eq hl hT (by omega) x).1
  have eH : holes l T (n+1) = lineModel.H z b (n+1) := by unfold holes; rw [el, eT]; rfl
  constructor
  · refine ⟨by rw [eH]; exact lineModel.H_cont z b _, (equilibrium_competitor lineModel hl hT).int _ hj, ?_⟩
    rw [eH]; exact (lineModel.H_bm z b _).bdd
  · obtain ⟨A, hA⟩ := lineModel.a_bdd
    have h1 : ∀ x, |soft (l (n+1) x) - soft (lref z (n+1))| ≤ 4 * π * |b| * lineModel.g * lineModel.a (n+1) x := by
      intro x
      rw [el]; exact (soft_lipschitz _ _).trans (lineModel.abs_l_sub_le z b n x)
    have hc : Continuous (fun x => soft (l (n+1) x) - soft (lref z (n+1))) := by
      rw [el]; exact (continuous_soft.comp (lineModel.l_cont z b _)).sub continuous_const
    have hg := lineModel.g_pos
    refine ⟨hc, ((lineModel.a_int n).const_mul (4 * π * |b| * lineModel.g)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall h1), 4 * π * |b| * lineModel.g * A, fun x => (h1 x).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hA n x) (by positivity)

theorem src_si (j : ℕ) : SI (src lineModel.S.s j) := by
  have h := sLine_si one_pos
  by_cases hj : j = 1
  · have e : src lineModel.S.s j = sLine 1 := by funext x; unfold src; rw [ite_eq_left hj]; rfl
    rw [e]; exact h
  · have e : src lineModel.S.s j = fun x => 0 * sLine 1 x := by
      funext x; unfold src; rw [ite_eq_right hj, zero_mul]
    rw [e]; exact SI.smul 0 h

/-- Pairs of neighbouring rows. -/
theorem pair_reg {h : ℕ → ℝ → ℝ} (hh : ∀ j, 1 ≤ j → Reg volume (h j)) {j : ℕ} (hj : 1 ≤ j) :
    Reg volume (fun y => (if j = 1 then 0 else h (j-1) y) + h (j+1) y) := by
  by_cases h1 : j = 1
  · have e : (fun y => (if j = 1 then 0 else h (j-1) y) + h (j+1) y) = h (j+1) := by
      funext y; rw [ite_eq_left h1, zero_add]
    rw [e]; exact hh _ (by omega)
  · have e : (fun y => (if j = 1 then 0 else h (j-1) y) + h (j+1) y) = fun y => h (j-1) y + h (j+1) y := by
      funext y; rw [ite_eq_right h1]
    rw [e]; exact (hh _ (by omega)).add (hh _ (by omega))

theorem line_T_si (hl : NonlinearTBA volume lineModel.S.s 1 b z l)
    (hT : LinearTBA volume lineModel.S.s (fun j x => fill (l j x)) T) {j : ℕ} (hj : 1 ≤ j) : SI (T j) := by
  have h1 := pair_reg (h := holes l T) (fun i hi => (line_reg hl hT hi).1) hj
  have e : T j = fun x => src lineModel.S.s j x + cv (sLine 1) (fun y => (if j = 1 then 0 else holes l T (j-1) y) + holes l T (j+1) y) x := by
    funext x
    rw [hT.eq j hj x, KOp_cv]; rfl
  rw [e]
  exact SI.add (src_si j) (sLine_conv_si one_pos h1)

theorem line_l_si (hl : NonlinearTBA volume lineModel.S.s 1 b z l)
    (hT : LinearTBA volume lineModel.S.s (fun j x => fill (l j x)) T) {j : ℕ} (hj : 1 ≤ j) :
    SI (fun x => l j x - lref z j) := by
  have h0 := pair_reg (h := fun i x => soft (l i x) - soft (lref z i)) (fun i hi => (line_reg hl hT hi).2) hj
  have hs : Integrable (sLine 1) := integrable_sLine one_pos
  have e : (fun x => l j x - lref z j) = fun x => 4 * π * b * 1 * src lineModel.S.s j x + cv (sLine 1)
      (fun y => (if j = 1 then 0 else (soft (l (j-1) y) - soft (lref z (j-1)))) + (soft (l (j+1) y) - soft (lref z (j+1)))) x := by
    funext x
    have hB : ∀ i, 1 ≤ i → BM (fun x => soft (l i x)) := fun i hi =>
      ⟨continuous_soft.measurable.comp (hl.meas i hi), by
        obtain ⟨C, hC⟩ := (line_reg hl hT hi).2.bdd
        refine ⟨C + |soft (lref z i)|, fun x => ?_⟩
        have := abs_sub_abs_le_abs_sub (soft (l i x)) (soft (lref z i))
        rw [Real.norm_eq_abs]; linarith [hC x]⟩
    have hi1 : Integrable (fun y => sLine 1 (x - y) * ((if j = 1 then 0 else soft (l (j-1) y)) + soft (l (j+1) y))) := by
      obtain ⟨m, hm⟩ : BM (fun y => (if j = 1 then 0 else soft (l (j-1) y)) + soft (l (j+1) y)) := by
        refine BM.add ?_ (hB _ (by omega))
        by_cases h1 : j = 1
        · simp only [ite_eq_left h1]; exact BM.const 0
        · simp only [ite_eq_right h1]; exact hB _ (by omega)
      obtain ⟨M, hM⟩ := hm
      exact (hs.comp_sub_left x).mul_bdd m.aestronglyMeasurable (Eventually.of_forall hM)
    have hi2 : Integrable (fun y => sLine 1 (x - y) * ((if j = 1 then 0 else soft (lref z (j-1))) + soft (lref z (j+1)))) :=
      (hs.comp_sub_left x).mul_const _
    have hr : lref z j = ((if j = 1 then 0 else soft (lref z (j-1))) + soft (lref z (j+1))) / 2 := by
      by_cases h1 : j = 1
      · subst h1; rw [ite_eq_left rfl, zero_add]; exact lref_one z
      · obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
        rw [ite_eq_right h1]; exact lref_succ z n
    have hc : ∫ y, sLine 1 (x - y) * ((if j = 1 then 0 else soft (lref z (j-1))) + soft (lref z (j+1))) = lref z j := by
      rw [integral_mul_const, integral_sub_left_eq_self (sLine 1) volume x, integral_sLine one_pos, hr]; ring
    rw [hl.eq j hj x, KOp_cv, add_sub_assoc]
    congr 1
    conv_lhs => rw [← hc]
    unfold cv
    refine (integral_sub hi1 hi2).symm.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
    change sLine 1 (x - y) * ((if j = 1 then 0 else soft (l (j-1) y)) + soft (l (j+1) y)) -
      sLine 1 (x - y) * ((if j = 1 then 0 else soft (lref z (j-1))) + soft (lref z (j+1))) = sLine 1 (x - y) *
      ((if j = 1 then 0 else (soft (l (j-1) y) - soft (lref z (j-1)))) + (soft (l (j+1) y) - soft (lref z (j+1))))
    by_cases h1 : j = 1
    · simp only [ite_eq_left h1]; ring
    · simp only [ite_eq_right h1]; ring
  rw [e]
  exact SI.add (SI.smul _ (src_si j)) (sLine_conv_si one_pos h0)

theorem line_H_si (hl : NonlinearTBA volume lineModel.S.s 1 b z l)
    (hT : LinearTBA volume lineModel.S.s (fun j x => fill (l j x)) T) {j : ℕ} (hj : 1 ≤ j) :
    SI (holes l T j) := by
  have h1 : SB (l j) := by
    have e : l j = fun x => (l j x - lref z j) + lref z j := by funext x; ring
    rw [e]; exact SB.add (line_l_si hl hT hj).toB (sb_const _)
  exact SB.mulI (fill_sb h1) (line_T_si hl hT hj)

/-- **Smoothness at Δ = 1.**  T_j, H_j and l_j - l⁰_j are C^∞ and every derivative is continuous, bounded
and integrable. -/
theorem smooth_isotropic
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {j : ℕ} (hj : 1 ≤ j) :
    (ContDiff ℝ ∞ (T j) ∧ ∀ k, Reg volume (iteratedDeriv k (T j))) ∧
    (ContDiff ℝ ∞ (holes l T j) ∧ ∀ k, Reg volume (iteratedDeriv k (holes l T j))) ∧
    (ContDiff ℝ ∞ (fun x => l j x - lref z j) ∧
      ∀ k, Reg volume (iteratedDeriv k (fun x => l j x - lref z j))) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  have hc : ∀ f : ℝ → ℝ, Reg volume f → Continuous f := fun f hf => hf.cont
  exact ⟨Sm.iter hc (line_T_si hl hT hj), Sm.iter hc (line_H_si hl hT hj), Sm.iter hc (line_l_si hl hT hj)⟩

end Line

section Circle
variable {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}

/-- A function on the circle as a function on the line of period 2π. -/
def lift (f : Circ → ℝ) (x : ℝ) : ℝ := f (x : Circ)

theorem sb_trig : ∀ n, Sm (Dom fun _ => 1) n Real.sin ∧ Sm (Dom fun _ => 1) n Real.cos ∧
    Sm (Dom fun _ => 1) n (fun x => -Real.sin x) := by
  have hs : Dom (fun _ => 1) Real.sin := dom_one.2 ⟨Real.continuous_sin, 1, Real.abs_sin_le_one⟩
  have hc : Dom (fun _ => 1) Real.cos := dom_one.2 ⟨Real.continuous_cos, 1, Real.abs_cos_le_one⟩
  have hn : Dom (fun _ => 1) (fun x => -Real.sin x) := by
    refine dom_one.2 ⟨Real.continuous_sin.neg, 1, fun x => ?_⟩
    rw [abs_neg]; exact Real.abs_sin_le_one x
  intro n
  induction n with
  | zero => exact ⟨hs, hc, hn⟩
  | succ n ih =>
    refine ⟨⟨hs, _, Real.hasDerivAt_sin, ih.2.1⟩, ⟨hc, _, Real.hasDerivAt_cos, ih.2.2⟩, hn, fun x => -Real.cos x,
      fun x => (Real.hasDerivAt_sin x).neg, ?_⟩
    have h := Sm.smul (fun c _ => Dom.smul c) (-1) ih.2.1
    convert h using 2 with x
    ring

theorem aPer_sb {y : ℝ} (hy : 0 < y) : SB (aPer y) := by
  have hs := Real.sinh_pos_iff.2 hy
  have hd := den_pos hy
  refine SB.of_ode (P := fun u x => (-(2 * π) / Real.sinh y) * (u x * u x)) (l' := Real.sin) ?_ (fun n hu => ?_)
    (fun n => (sb_trig n).1) (fun x => ?_)
  · refine dom_one.2 ⟨continuous_aPer hy, Real.sinh y / (2 * π * (Real.cosh y - 1)), fun x => ?_⟩
    have h1 : 0 < Real.cosh y - 1 := by linarith [Real.one_lt_cosh.2 hy.ne']
    rw [abs_of_pos (aPer_pos hy x)]
    unfold aPer
    gcongr
    exact Real.cos_le_one x
  · exact Sm.smul (fun c _ => Dom.smul c) _ (Sm.mul (fun _ _ => Dom.mul fun _ => zero_le_one) (fun _ _ => Dom.add) hu hu)
  · have h1 : HasDerivAt (fun x => 2 * π * (Real.cosh y - Real.cos x)) (2 * π * Real.sin x) x := by
      have := ((Real.hasDerivAt_cos x).const_sub (Real.cosh y)).const_mul (2 * π)
      rwa [neg_neg] at this
    have hne : 2 * π * (Real.cosh y - Real.cos x) ≠ 0 := by have := hd x; positivity
    refine ((hasDerivAt_const x (Real.sinh y)).div h1 hne).congr_deriv ?_
    have h2 := (hd x).ne'
    unfold aPer
    field_simp
    ring

/-- Convolution on the circle with the periodized kernel, on the line. -/
theorem circ_cv {t : ℝ} (ht : 0 < t) {F : Circ → ℝ} (hF : Continuous F) (x : ℝ) :
    ∫ v : Circ, sCirc t ((x : Circ) - v) * F v = cv (sLine t) (lift F) x := by
  have h := circ_unfold (integrable_sLine ht) (continuous_periodize ht (C := 1) (continuous_sLine t)
    (fun x => by rw [abs_of_pos (sLine_pos ht x), one_mul])) (F := fun v => (F v : ℂ))
    (Complex.continuous_ofReal.comp hF) x
  apply Complex.ofReal_injective
  unfold cv
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact (integral_congr_ae (Eventually.of_forall fun v => Complex.ofReal_mul _ _)).trans
    (h.trans (integral_congr_ae (Eventually.of_forall fun v => (Complex.ofReal_mul _ _).symm)))

theorem lift_bm {F : Circ → ℝ} (hF : Continuous F) : BM (lift F) := by
  refine ⟨(hF.comp (AddCircle.continuous_mk' _)).measurable, ?_⟩
  obtain ⟨B, hB⟩ := (isCompact_range hF.norm).bddAbove
  exact ⟨B, fun x => hB ⟨(x : Circ), rfl⟩⟩

theorem sCirc_sb {t : ℝ} (ht : 0 < t) : SB (lift (sCirc t)) := by
  have h2 : (0:ℝ) < 2 * t := by positivity
  have e : lift (sCirc t) = fun x => aPer t x + (-1) * cv (sLine t) (lift (aCirc (2 * t))) x := by
    funext x
    have h := aCirc_first ht (x : Circ)
    rw [HalfKernel.cv_eq] at h
    have h3 : ∫ y : Circ, (circHalf t ht).s y • aCirc (2 * t) ((x : Circ) - y) =
        ∫ v : Circ, sCirc t ((x : Circ) - v) * aCirc (2 * t) v := by
      rw [← integral_sub_left_eq_self (fun v => sCirc t ((x : Circ) - v) * aCirc (2 * t) v) volume (x : Circ)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [sub_sub_cancel, smul_eq_mul]; rfl
    rw [h3, circ_cv ht (continuous_aCirc h2)] at h
    change aPer t x = lift (sCirc t) x + _ at h
    linarith
  rw [e]
  exact SB.add (aPer_sb ht) (SB.smul (-1) (sLine_conv_sb ht (lift_bm (continuous_aCirc h2))))

theorem circ_KOp {t : ℝ} (ht : 0 < t) {h : ℕ → Circ → ℝ} (hh : ∀ j, 1 ≤ j → Continuous (h j)) {j : ℕ} (hj : 1 ≤ j) :
    SB (lift (KOp volume (sCirc t) h j)) := by
  have hc : Continuous (fun y => (if j = 1 then 0 else h (j-1) y) + h (j+1) y) := by
    by_cases h1 : j = 1
    · have e : (fun y => (if j = 1 then 0 else h (j-1) y) + h (j+1) y) = h (j+1) := by
        funext y; rw [ite_eq_left h1, zero_add]
      rw [e]; exact hh _ (by omega)
    · have e : (fun y => (if j = 1 then 0 else h (j-1) y) + h (j+1) y) = fun y => h (j-1) y + h (j+1) y := by
        funext y; rw [ite_eq_right h1]
      rw [e]; exact (hh _ (by omega)).add (hh _ (by omega))
  have e : lift (KOp volume (sCirc t) h j) = cv (sLine t) (lift fun y => (if j = 1 then 0 else h (j-1) y) + h (j+1) y) := by
    funext x
    rw [← circ_cv ht hc x]
    exact Axis.conv_swap _ _ _
  rw [e]
  exact sLine_conv_sb ht (lift_bm hc)

theorem circ_src {t : ℝ} (ht : 0 < t) (j : ℕ) : SB (lift (src (sCirc t) j)) := by
  by_cases hj : j = 1
  · have e : lift (src (sCirc t) j) = lift (sCirc t) := by funext x; unfold lift src; rw [ite_eq_left hj]
    rw [e]; exact sCirc_sb ht
  · have e : lift (src (sCirc t) j) = fun _ => 0 := by funext x; unfold lift src; rw [ite_eq_right hj]
    rw [e]; exact sb_const 0

include hΔ in
/-- **Smoothness for Δ > 1.**  T_j, H_j and l_j are C^∞ with bounded derivatives of every order, on the
circle. -/
theorem smooth_easyAxis
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) {j : ℕ} (hj : 1 ≤ j) :
    (ContDiff ℝ ∞ (fun x : ℝ => T j (x : Circ)) ∧
      ∀ k, ∃ C, ∀ x, |iteratedDeriv k (fun x : ℝ => T j (x : Circ)) x| ≤ C) ∧
    (ContDiff ℝ ∞ (fun x : ℝ => holes l T j (x : Circ)) ∧
      ∀ k, ∃ C, ∀ x, |iteratedDeriv k (fun x : ℝ => holes l T j (x : Circ)) x| ≤ C) ∧
    (ContDiff ℝ ∞ (fun x : ℝ => l j (x : Circ)) ∧
      ∀ k, ∃ C, ∀ x, |iteratedDeriv k (fun x : ℝ => l j (x : Circ)) x| ≤ C) := by
  have ht := Real.arcosh_pos hΔ
  have cT : ∀ i, 1 ≤ i → Continuous (T i) := fun i hi => by
    have e : T i = (circleModel Δ hΔ).T z b i := funext fun x => ((circleModel Δ hΔ).solution_eq hl hT hi x).2
    rw [e]; exact (circleModel Δ hΔ).T_cont z b i
  have cl : ∀ i, 1 ≤ i → Continuous (l i) := fun i hi => by
    have e : l i = (circleModel Δ hΔ).l z b i := funext fun x => ((circleModel Δ hΔ).solution_eq hl hT hi x).1
    rw [e]; exact (circleModel Δ hΔ).l_cont z b i
  have sT : SB (lift (T j)) := by
    have e : lift (T j) = fun x => lift (src (sCirc (Real.arcosh Δ)) j) x +
        lift (KOp volume (sCirc (Real.arcosh Δ)) (fun i y => fill (l i y) * T i y) j) x := by
      funext x; exact hT.eq j hj _
    rw [e]
    exact SB.add (circ_src ht j) (circ_KOp ht (fun i hi => (continuous_fill.comp (cl i hi)).mul (cT i hi)) hj)
  have sl : SB (lift (l j)) := by
    have e : lift (l j) = fun x => 4 * π * b * Real.sinh (Real.arcosh Δ) * lift (src (sCirc (Real.arcosh Δ)) j) x +
        lift (KOp volume (sCirc (Real.arcosh Δ)) (fun i y => Real.log (1 + Real.exp (l i y))) j) x := by
      funext x; exact hl.eq j hj _
    rw [e]
    exact SB.add (SB.smul _ (circ_src ht j)) (circ_KOp ht (fun i hi => continuous_soft.comp (cl i hi)) hj)
  have sH : SB (lift (holes l T j)) := SB.mul (fill_sb sl) sT
  have key : ∀ f : ℝ → ℝ, SB f → ContDiff ℝ ∞ f ∧ ∀ k, ∃ C, ∀ x, |iteratedDeriv k f x| ≤ C := fun f hf => by
    obtain ⟨h1, h2⟩ := Sm.iter (fun f h => h.1) hf
    exact ⟨h1, fun k => (dom_one.1 (h2 k)).2⟩
  exact ⟨key _ sT, key _ sH, key _ sl⟩

end Circle

#print axioms smooth_isotropic
#print axioms smooth_easyAxis
end XXZ.AnnalsGibbs.TBA.Smooth
