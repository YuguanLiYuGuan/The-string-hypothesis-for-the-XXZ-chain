import AnnalsGibbs.ClaudeTBAGapC15

/-!
The derivative of the phase p_U for Δ ≥ 1 and complex w near a real interval (13b_precision.tex:60-78).

`phase_isotropic` and `phase_easyAxis` have the premises of `DPsi_isotropic` and `DPsi_easyAxis`: on a rectangle about
[x₁,x₂] - i(j+3)t, t = 1 at Δ = 1, the functions p_U' = Ψ_U'/(2πi rLΨ_U) of the row j+1 converge in probability, uniformly on
compact subsets, to a holomorphic function which on the line Im w = -(j+3)t is T_{j+1}.  In `phase_isotropic_of_est` and
`phase_easyAxis_of_est` the premise (3.15) and the absence of zeros are replaced by (P1), (P2), (P3), and the conclusion is
Re p_U' ≥ c₁ > 0, |p_U'| ≤ C on a closed rectangle about [x₁,x₂] - i(j+3)t for any compact interval [x₁,x₂] without excluded
points.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Har
open Seg Lim Axis Inv
open scoped LogQuad

/-- The product Ψ_U for Δ ≥ 1, u = j and v = 1, along a sequence of samples, with the limit of (rL)⁻¹ log|Ψ_U| at almost every
point. -/
theorem axis_coreF {s c : ℂ → ℂ} {η : ℂ} (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0)
    {U : Set ℂ} (hU : IsOpen U) (hreg : ∀ w ∈ U, EdgeReg s c η w) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hφ1 : ∀ k, 1 ≤ φ k) {Q : ℕ → ℂ → ℂ} {W : ℕ → ℂ → ℝ} {κ : ℕ → ℝ} (hW : ∀ k, Measurable (W k)) (hLB : LB W)
    (hQ : ∀ k, ∀ᵐ w, Q k w ≠ 0 ∧ lg ((e.r * φ k : ℕ) : ℝ) (Q k w) = W k w + κ k) {t : ℝ} {j : ℕ} (hj : 1 ≤ j)
    {F : ℕ → ℕ → ℕ → ℂ → ℂ} (hZ : ∀ k, ZeroFree (e.h s c η (φ k)) (Q k) t (arcsO j 1) U (F k)) {ψ₁ ψ₂ : ℂ → ℝ}
    (h1 : HarmonicOnNhd ψ₁ U) (h2 : HarmonicOnNhd ψ₂ U)
    (a1 : ∀ᵐ w, w ∈ U → Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ) (fused (e.h s c η (φ k)) (Q k) t 1 (j+1) w)) atTop
      (𝓝 (Real.log ‖s (w/2 + (1:ℕ)*η)‖ + ψ₁ w)))
    (a2 : ∀ᵐ w, w ∈ U → Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ) (fused (e.h s c η (φ k)) (Q k) t 0 (j+2) w)) atTop
      (𝓝 (Real.log ‖s (w/2 + (0:ℕ)*η)‖ + ψ₂ w))) :
    FLim U (fun k => ((e.r * φ k : ℕ) : ℝ)) (fun k => PsiO (e.h s c η (φ k)) (F k) j 1)
      (fun w => Real.log ‖s (w/2 + (1:ℕ)*η)‖ - Real.log ‖s (w/2 + (j+1:ℕ)*η)‖ + ψ₁ w + ψ₂ w) := by
  refine ⟨axis_core e hs hc hη hU hreg hφ hφ1 hW hLB hQ hj hZ h1 h2 a1 a2, ?_⟩
  have hQ' : ∀ᵐ w, ∀ l k : ℕ, Q k (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0 :=
    ae_all_iff.2 fun l => ae_all_iff.2 fun k => (ae_shiftC (hQ k) _).mono fun w hw => hw.1
  filter_upwards [hQ', a1, a2] with w hw b1 b2 hwU
  have hh := fun l => h_lim e hs hc hη hφ (hreg w hwU) l
  have h0 : ∀ l k : ℕ, e.h s c η (φ k) l w ≠ 0 := fun l k => (nlim_h e hs hc hη hU hreg hφ hφ1 l).1.ne k w hwU
  have e1 : ∀ (k : ℕ) {a : ℕ × ℕ}, a ∈ arcsO j 1 →
      F k a.1 a.2 w = fused (e.h s c η (φ k)) (Q k) t a.1 a.2 w ∧ F k a.1 a.2 w ≠ 0 := fun k a ha =>
    ⟨((hZ k a ha).2 w hwU).2 fun l => hw l k, ((hZ k a ha).2 w hwU).1⟩
  have one : ∀ (k i : ℕ), fused (e.h s c η (φ k)) (Q k) t i (i+1) w = e.h s c η (φ k) i w := fun k i => by
    unfold fused; rw [Fu_succ fun l => hw l k]
  have t1 : Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ) (F k 1 (j+1) w)) atTop (𝓝 (Real.log ‖s (w/2 + (1:ℕ)*η)‖ + ψ₁ w)) :=
    (b1 hwU).congr fun k => by rw [(e1 k (a := (1, j+1)) (by simp [arcsO])).1]
  have t2 : Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ) (F k 0 (j+2*1) w)) atTop (𝓝 (Real.log ‖s (w/2 + (0:ℕ)*η)‖ + ψ₂ w)) :=
    (b2 hwU).congr fun k => by rw [(e1 k (a := (0, j+2*1)) (by simp [arcsO])).1]
  have t3 : Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ) (F k (j+1+1) (j+2*1+1) w)) atTop
      (𝓝 (Real.log ‖s (w/2 + (j+1+1:ℕ)*η)‖)) :=
    (hh (j+1+1)).congr fun k => by
      rw [(e1 k (a := (j+1+1, j+2*1+1)) (by simp [arcsO])).1, show j+2*1+1 = j+1+1+1 by omega, one]
  have t4 : Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ) (F k 0 1 w)) atTop (𝓝 (Real.log ‖s (w/2 + (0:ℕ)*η)‖)) :=
    (hh 0).congr fun k => by rw [(e1 k (a := (0, 1)) (by simp [arcsO])).1, one k 0]
  have key := ((t1.add t2).add t3).sub (((hh (j+1)).add (hh (j+2*1))).add t4)
  rw [show Real.log ‖s (w/2 + (1:ℕ)*η)‖ - Real.log ‖s (w/2 + (j+1:ℕ)*η)‖ + ψ₁ w + ψ₂ w =
      Real.log ‖s (w/2 + (1:ℕ)*η)‖ + ψ₁ w + (Real.log ‖s (w/2 + (0:ℕ)*η)‖ + ψ₂ w) + Real.log ‖s (w/2 + (j+1+1:ℕ)*η)‖ -
        (Real.log ‖s (w/2 + (j+1:ℕ)*η)‖ + Real.log ‖s (w/2 + (j+2*1:ℕ)*η)‖ + Real.log ‖s (w/2 + (0:ℕ)*η)‖) by
    rw [show j+2*1 = j+1+1 by omega]; ring]
  refine key.congr fun k => ?_
  have n1 := (e1 k (a := (1, j+1)) (by simp [arcsO])).2
  have n2 := (e1 k (a := (0, j+2*1)) (by simp [arcsO])).2
  have n3 := (e1 k (a := (j+1+1, j+2*1+1)) (by simp [arcsO])).2
  have n4 := (e1 k (a := (0, 1)) (by simp [arcsO])).2
  change _ = lg _ (F k 1 (j+1) w * F k 0 (j+2*1) w * F k (j+1+1) (j+2*1+1) w /
    (e.h s c η (φ k) (j+1) w * e.h s c η (φ k) (j+2*1) w * F k 0 1 w))
  rw [lg_div (mul_ne_zero (mul_ne_zero n1 n2) n3) (mul_ne_zero (mul_ne_zero (h0 _ _) (h0 _ _)) n4),
    lg_mul (mul_ne_zero n1 n2) n3, lg_mul n1 n2, lg_mul (mul_ne_zero (h0 _ _) (h0 _ _)) n4, lg_mul (h0 _ _) (h0 _ _)]

section Axis
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {Γ : Axis.Chars X μ}
  (h : Axis.Heights M Γ)
  {mX : Measure ℝ} [SFinite mX] [IsFiniteMeasureOnCompacts (mX.prod (volume : Measure ℝ))] {pr : ℝ → X}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

/-- The convergence of p_U' for Δ ≥ 1 in the setting of the heights, on the rectangle of half-width min(τ,t) about
[x₁,x₂] - i(j+3)t, if the limit of (rL)⁻¹ log|Ψ_U| vanishes on the line Im w = -(j+3)t and has the normal derivative -2πT
there. -/
theorem phase_axis {s c : ℂ → ℂ} {η : ℂ} (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0)
    (hE : ∀ (w : ℂ) (l : ℕ), Real.log ‖s (w/2 + l*η)‖ = h.U (pr w.re) (w.im + 2*l*h.t)) (hU : ∀ x u, h.U x (-u) = h.U x u)
    {x₁ x₂ τ : ℝ} (hτ : 0 < τ) (hreg : ∀ w : ℂ, w.re ∈ Ioo (x₁ - τ) (x₂ + τ) → EdgeReg s c η w)
    (hmX : (volume.restrict (Ioo (x₁ - τ) (x₂ + τ))).prod (volume : Measure ℝ) ≪ mX.prod volume)
    {I : ℕ → X → ℝ → ℝ} (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+1) (pr w.re) w.im) {w | |w.im| < h.t})
    {Q : ∀ L, Ω L → ℂ → ℂ} {W : ∀ L, Ω L → ℂ → ℝ} {κ : ∀ L, Ω L → ℝ}
    (hQ : ∀ L ω, ∀ᵐ w, Q L ω w ≠ 0 ∧ lg ((e.r * L : ℕ) : ℝ) (Q L ω w) = W L ω w + κ L ω) (hW : ∀ L ω, Measurable (W L ω))
    {mass : ∀ L, Ω L → ℝ} {ν : ℝ} (hmass : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |mass L ω - ν|}) atTop (𝓝 0))
    (hLB : ∀ (φ : ℕ → ℕ) (ω : ∀ k, Ω (φ k)), Tendsto (fun k => mass (φ k) (ω k)) atTop (𝓝 ν) → LB fun k => W (φ k) (ω k))
    (h315 : LimitAB h P I pr mX (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => fused (e.h s c η L) (Q L ω) h.t) (j : ℕ)
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h s c η L) (Q L ω) h.t (arcsO (j+1) 1) (Rect x₁ x₂ ((j+3:ℕ)*h.t) τ) (F L ω)})
      atTop (𝓝 0)) {T : ℝ → ℝ}
    (hD : ∀ x, psA h I (j+1) (pr x) 0 = 0 ∧ HasDerivAt (psA h I (j+1) (pr x)) (-(2 * π * T x)) 0) :
    PhaseLim P 1 (fun L => ((e.r * L : ℕ) : ℝ)) (fun L ω => PsiO (e.h s c η L) (F L ω) (j+1) 1) T x₁ x₂ ((j+3:ℕ)*h.t)
      (min τ h.t) := by
  have ht := h.t_pos
  set s₀ : ℝ := (j+3:ℕ)*h.t with hs₀
  have es : s₀ = (j+3)*h.t := by rw [hs₀]; push_cast; ring
  set τ' := min τ h.t with hτ'
  have t0 : 0 < τ' := lt_min hτ ht
  have t1 : τ' ≤ τ := min_le_left _ _
  have t2 : τ' ≤ h.t := min_le_right _ _
  set U := Rect x₁ x₂ s₀ τ' with hUdef
  have hUo : IsOpen U := Rect_open _ _ _ _
  have hU1 : ∀ w ∈ U, w.re ∈ Ioo (x₁ - τ) (x₂ + τ) := fun w hw => ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
  have hIU : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+1) (pr w.re) (w.im + s₀)) U := fun n =>
    (harm_height (G := fun x y => I (n+1) (pr x) y) (hI n) s₀).mono fun w hw => hw.2.trans_le t2
  let ψ : ℂ → ℝ := fun w => Real.log ‖s (w/2 + (1:ℕ)*η)‖ - Real.log ‖s (w/2 + (j+1+1:ℕ)*η)‖ +
    I (j+1) (pr w.re) (w.im + s₀) + I (j+2+1) (pr w.re) (w.im + s₀)
  have eψ : ∀ x y : ℝ, ψ ((x:ℂ) - s₀ * Complex.I + y * Complex.I) = psA h I (j+1) (pr x) y := fun x y => by
    simp only [ψ, hE, line_re, line_im, sub_add_cancel]
    unfold psA
    rw [← hU _ (((j+1:ℕ):ℝ) * h.t - y), show -(((j+1:ℕ):ℝ) * h.t - y) = y - s₀ + 2*((1:ℕ):ℝ)*h.t by rw [es]; push_cast; ring,
      show y - s₀ + 2*((j+1+1:ℕ):ℝ)*h.t = ((j+1:ℕ):ℝ) * h.t + y by rw [es]; push_cast; ring]
  have hs1 : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hh := fun l => (nlim_h e hs hc hη hUo (fun w hw => hreg w (hU1 w hw)) hs1 (fun k => Nat.le_add_left 1 k) l).1.har
  have har : HarmonicOnNhd ψ U := (((hh 1).sub (hh (j+1+1))).add (hIU j)).add (hIU (j+2))
  refine phaseLim_of (ψ := ψ) (one_mul 1) t0 har (fun x => ?_) (fun x => ?_) fun K hK hKU ε hε => ?_
  · have e1 := eψ x 0
    rw [Complex.ofReal_zero, zero_mul, add_zero] at e1
    rw [e1]; exact (hD x).1
  · rw [show (fun y : ℝ => ψ ((x:ℂ) - s₀ * Complex.I + y * Complex.I)) = psA h I (j+1) (pr x) from funext (eψ x)]
    exact (hD x).2.congr_deriv (by ring)
  refine prob_split P (G := fun L => {ω | 1 ≤ L ∧ ZeroFree (e.h s c η L) (Q L ω) h.t (arcsO (j+1) 1) (Rect x₁ x₂ s₀ τ)
    (F L ω)}) ?_ (hZ.congr' ?_)
  swap
  · filter_upwards [eventually_ge_atTop 1] with L hL1
    congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_and, hL1, true_implies]
  refine seq_AB h P h315 hmass fun φ ω hφ hm h3 => ?_
  by_contra hcon
  have hB := fun k => not_not.1 fun h => hcon ⟨k, h⟩
  have lim : ∀ i i' : ℕ, i < i' → ((i:ℝ) + i')*h.t = s₀ → ∀ᵐ w : ℂ, w ∈ U →
      Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ) (fused (e.h s c η (φ k)) (Q (φ k) (ω k)) h.t i i' w)) atTop
        (𝓝 (Real.log ‖s (w/2 + i*η)‖ + I (i'-i) (pr w.re) (w.im + s₀))) := fun i i' hii hs' => by
    have b1 := hmX.ae_le (h3 i i' hii)
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.restrict_restrict_of_subset (subset_univ _),
      Measure.prod_restrict, ← Measure.volume_eq_prod] at b1
    have b2 := (ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)).1 b1
    filter_upwards [ae_toC b2 s₀] with w hw hwU
    have b3 := hw ⟨hU1 w hwU, mem_univ _⟩ (hwU.2.trans_le t2)
    rw [hs', add_sub_cancel_right, wL_eq, show w.im + s₀ + ((i:ℝ) - i')*h.t = w.im + 2*i*h.t by rw [← hs']; ring, ← hE] at b3
    exact b3
  have tot := axis_coreF (t := h.t) e hs hc hη hUo (fun w hw => hreg w (hU1 w hw)) hφ.tendsto_atTop (fun k => (hB k).2.1)
    (fun k => hW (φ k) (ω k)) (hLB φ ω hm) (fun k => hQ (φ k) (ω k)) (j := j+1) (by omega)
    (fun k => (hB k).2.2.mono (Rect_mono t1)) (hIU j) (hIU (j+2))
    (lim 1 (j+1+1) (by omega) (by rw [es]; push_cast; ring)) (lim 0 (j+1+2) (by omega) (by rw [es]; push_cast; ring))
  exact FLim.contra (N := fun k => ((e.r * φ k : ℕ) : ℝ)) tot hUo (one_mul 1) hK hKU hε fun k => (hB k).1

/-! ### Δ = 1 -/

/-- **The phase near a real interval, Δ = 1** (13b_precision.tex:60-78): under the premises of `DPsi_isotropic` p_U' converges in
probability to the holomorphic extension of T_{j+1}, uniformly on compact subsets of the rectangle of half-width min(τ,1) about
[x₁,x₂] - i(j+3). -/
theorem phase_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {I : ℕ → ℝ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0) (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) w.re w.im) {w | |w.im| < 1})
    (h0 : ∀ n x, I (n+2) x 0 = 0) (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * lineModel.XAx (holes l T) (n+2) x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB lineHeights P I id volume (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1) (j : ℕ) {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {x₁ x₂ τ : ℝ} (hτ : 0 < τ)
    (hx : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 (arcsO (j+1) 1)
      (Rect x₁ x₂ ((j+3:ℕ)*1) τ) (F L ω)}) atTop (𝓝 0)) :
    PhaseLim P 1 (fun L => ((e.r * L : ℕ) : ℝ)) (fun L ω => PsiO (e.h id (fun _ => 1) Complex.I L) (F L ω) (j+1) 1) (T (j+1))
      x₁ x₂ ((j+3:ℕ)*1) (min τ 1) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  have C := comp_solution lineModel hl hT
  refine phase_axis (pr := id) (mX := volume) (s := id) (c := fun _ => 1) (η := Complex.I) lineHeights P e differentiable_id
    (differentiable_const _) Complex.I_re id_edge ULine_even hτ (fun w hw => reg_line (hx _ hw))
    (Measure.AbsolutelyContinuous.prod Measure.restrict_le_self.absolutelyContinuous Measure.AbsolutelyContinuous.rfl)
    (fun m => ?_) (fun L ω => Qline_ae (e.r * L) (r L ω)) (fun L ω => VL_meas_line _) hν
    (fun φ ω hm => LB_line (m := fun k => rootM (e.r * φ k) (r (φ k) (ω k))) (hm.congr fun k => (rootM_univ _ _).symm)) h315 j hZ
    fun x => psA_deriv lineHeights C h1 h0 hd j x
  cases m with
  | zero =>
    have e1 : (fun w : ℂ => I (0+1) (id w.re) w.im) = fun _ => 0 := funext fun w => h1 _ _
    rw [e1]; exact fun _ _ => harmonicAt_const _
  | succ m => exact hI m

/-- **The phase near a real interval, Δ = 1, from the estimates of Section 3.2** (13b_precision.tex:60-78).  Let [x₁,x₂] be a
compact interval without the point 0.  Under the premises of `Inv.DPsi_isotropic_of_est`, on some rectangle about [x₁,x₂] - i(j+3)
the functions p_U' = Ψ_U'/(2πi rLΨ_U) of the row j+1 converge in probability, uniformly on compact subsets, to a holomorphic
function equal to T_{j+1} on the line Im w = -(j+3); and on a smaller closed rectangle Re p_U' ≥ c₁ > 0 and |p_U'| ≤ C with
probability tending to one. -/
theorem phase_isotropic_of_est {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i)) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ D : ℕ, 2 ≤ D → SecEst P 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F (fun L => e.r * L) D
      (lineModel.fAx (holes l T) (D-1)) (d D)) (j : ℕ) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    let Ψ := fun L ω => PsiO (e.h id (fun _ => 1) Complex.I L) (F L ω) (j+1) 1
    (∃ τ : ℝ, 0 < τ ∧ PhaseLim P 1 (fun L => ((e.r * L : ℕ) : ℝ)) Ψ (T (j+1)) x₁ x₂ ((j+3:ℕ)*1) τ) ∧
      PhaseBd P 1 (fun L => ((e.r * L : ℕ) : ℝ)) Ψ x₁ x₂ ((j+3:ℕ)*1) := by
  intro Ψ
  have hM := lineHeights.IM_momentum fun n => (line_holes hl hT n).2
  have hI := (dataLine_iff fun n => (line_holes hl hT n).2).2 hM
  have h315 := limitAB_isotropic P e he r hr hF h34 hI
  obtain ⟨τ, h0, h1, h2⟩ := exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx one_pos
  have hZ := zeroFree_axis (P := P) (F := F) (Q := fun L ω => Qline (r L ω)) differentiable_id (differentiable_const (1:ℂ)) e
    (fun L ω => geo_line (hr L ω)) (by simpa only [Complex.ofReal_one, one_mul] using hF)
    (fun D hD => by simpa only [Complex.ofReal_one, one_mul] using (h34 D hD).p1) j h1 h2
  simp only [Complex.ofReal_one, one_mul] at hZ
  have h6 := phase_isotropic P hl hT hI.one hI.harm hI.zero hI.normal e r hν h315 j h0
    (fun x hx' => h2 (Ioo_subset_Icc_self hx')) hZ
  have h7 : 0 < min τ 1 := lt_min h0 one_pos
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  exact ⟨⟨_, h7, h6⟩, h6.bd h7 h12 fun x _ => (Pairs.dens_isotropic hl hT (show 1 ≤ j+1 by omega)).2 x⟩

/-! ### Δ > 1 -/

/-- **The phase near a real interval, Δ > 1**: the statement of `phase_isotropic` on the circle ℝ/2πℤ, with t = arcosh Δ,
φ(w) = sin(w/2), an interval (x₁-τ,x₂+τ) in (0,2π) that does not contain π, and the half-width min(τ,t). -/
theorem phase_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    {I : ℕ → Circ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) (w.re : Circ) w.im) {w | |w.im| < Real.arcosh Δ})
    (h0 : ∀ n x, I (n+2) x 0 = 0) (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * (circleModel Δ hΔ).XAx (holes l T) (n+2) x) 0)
    (e : Ends) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB (circHeights Δ hΔ) P I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π)))
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ))
    (j : ℕ) {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {x₁ x₂ τ : ℝ} (hτ : 0 < τ)
    (hx : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), 0 < x ∧ x < 2*π ∧ x ≠ π)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω))
      (Real.arcosh Δ) (arcsO (j+1) 1) (Rect x₁ x₂ ((j+3:ℕ)*Real.arcosh Δ) τ) (F L ω)}) atTop (𝓝 0)) :
    PhaseLim P 1 (fun L => ((e.r * L : ℕ) : ℝ)) (fun L ω =>
      PsiO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (j+1) 1) (fun x => T (j+1) (x : Circ)) x₁ x₂
      ((j+3:ℕ)*Real.arcosh Δ) (min τ (Real.arcosh Δ)) := by
  have C := comp_solution (circleModel Δ hΔ) hl hT
  have hsub : Ioo (x₁ - τ) (x₂ + τ) ⊆ Ioc 0 (2*π) := fun x hx' => ⟨(hx x hx').1, (hx x hx').2.1.le⟩
  refine phase_axis (pr := fun x : ℝ => (x : Circ)) (mX := volume.restrict (Ioc (0:ℝ) (2*π))) (s := Complex.sin)
    (c := Complex.cos) (η := Real.arcosh Δ * Complex.I) (circHeights Δ hΔ) P e Complex.differentiable_sin
    Complex.differentiable_cos (sin_eta _) (sin_edge _) (fun x u => Lim.UCirc_even x u) hτ
    (fun w hw => reg_circ (sin_ne (hx _ hw).1 (hx _ hw).2.1 (hx _ hw).2.2))
    (Measure.AbsolutelyContinuous.prod (Measure.restrict_mono hsub le_rfl).absolutelyContinuous Measure.AbsolutelyContinuous.rfl)
    (fun m => ?_) (fun L ω => Qcirc_ae (e.r * L) (r L ω)) (fun L ω => VC_meas_circ _) hν
    (fun φ ω hm => LB_circ (m := fun k => rootM (e.r * φ k) (cyl ∘ r (φ k) (ω k))) (hm.congr fun k => (rootM_univ _ _).symm))
    h315 j hZ fun x => psA_deriv (circHeights Δ hΔ) C h1 h0 hd j (x : Circ)
  cases m with
  | zero =>
    have e1 : (fun w : ℂ => I (0+1) ((w.re : ℝ) : Circ) w.im) = fun _ => 0 := funext fun w => h1 _ _
    rw [e1]; exact fun _ _ => harmonicAt_const _
  | succ m => exact hI m

/-- **The phase near a real interval, Δ > 1, from the estimates of Section 3.2**: the statement of `phase_isotropic_of_est` under
the premises of `Inv.DPsi_easyAxis_of_est`, for a compact interval [x₁,x₂] in (0,2π) without the point π. -/
theorem phase_easyAxis_of_est {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i))) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ D : ℕ, 2 ≤ D → SecEst P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F (fun L => e.r * L) D
      (fun x => (circleModel Δ hΔ).fAx (holes l T) (D-1) (x : Circ)) (d D)) (j : ℕ) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂)
    (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2*π ∧ x ≠ π) :
    let Ψ := fun L ω => PsiO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (j+1) 1
    (∃ τ : ℝ, 0 < τ ∧ PhaseLim P 1 (fun L => ((e.r * L : ℕ) : ℝ)) Ψ (fun x => T (j+1) (x : Circ)) x₁ x₂
      ((j+3:ℕ)*Real.arcosh Δ) τ) ∧ PhaseBd P 1 (fun L => ((e.r * L : ℕ) : ℝ)) Ψ x₁ x₂ ((j+3:ℕ)*Real.arcosh Δ) := by
  intro Ψ
  have ht := Real.arcosh_pos hΔ
  have hH := circ_holes hΔ hl hT
  have hM := (circHeights Δ hΔ).IM_momentum fun n => (Reg.of_circ (hH n)).bm
  have hI := (dataCirc_iff hΔ hH).2 hM
  have h315 := limitAB_easyAxis P hΔ e he r hr hF h34 hI
  have hU : IsOpen (Ioi (0:ℝ) ∩ (Iio (2*π) ∩ {π}ᶜ)) := isOpen_Ioi.inter (isOpen_Iio.inter isClosed_singleton.isOpen_compl)
  obtain ⟨τ, h0, h1, h2⟩ := exists_margin hU h12 hx ht
  have hZ := zeroFree_axis (P := P) (F := F) (Q := fun L ω => Qcirc (r L ω)) Complex.differentiable_sin
    Complex.differentiable_cos e (fun L ω => geo_circ _ (hr L ω)) hF (fun D hD => (h34 D hD).p1) j h1 fun x hx' => by
      obtain ⟨a1, a2, a3⟩ := h2 hx'
      exact Har.sin_ne a1 a2 a3
  have h6 := phase_easyAxis P hΔ hl hT hI.one hI.harm hI.zero hI.normal e r hν h315 j h0
    (fun x hx' => h2 (Ioo_subset_Icc_self hx')) hZ
  have h7 : 0 < min τ (Real.arcosh Δ) := lt_min h0 ht
  exact ⟨⟨_, h7, h6⟩, h6.bd h7 h12 fun x _ => (Pairs.dens_easyAxis hΔ hl hT (show 1 ≤ j+1 by omega)).2 x⟩

end Axis

#print axioms axis_coreF
#print axioms phase_axis
#print axioms phase_isotropic
#print axioms phase_isotropic_of_est
#print axioms phase_easyAxis
#print axioms phase_easyAxis_of_est
end XXZ.AnnalsGibbs.TBA.Har
end
