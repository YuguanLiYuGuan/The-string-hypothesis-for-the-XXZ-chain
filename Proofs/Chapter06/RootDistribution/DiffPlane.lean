import Original56.RowsPlane

/-!
The differences 𝒟 of the potential at every point, Δ = cos πα < 1, 0 < α ≤ 1/2 (13b_precision.tex:95-102).

V is the potential of the solution of the string equations with parameters b and z, a = πα, heights are offsets s from π, and
𝒟(x,s) = V(x+i(π+s-a)) - V(x+i(π+s+a)).  For irrational α the function `Dc` is the version of 𝒟 that is continuous off the
height π, for every z.

* `LP_adj`: the difference of two adjacent edges is the difference of the logarithms and -𝒟(x,s) - 𝒟(x,s+2a).
* `rowDiff`: the right side of (5.28) in row r; `rowDiff_harmonic`: it is harmonic for πA_r < s < π(A_r+c_r).
* `diff_row_irr`, `diff_row_pot`: (5.28) at every point of this strip, for `Dc` and for a continuous potential.
* `diff_zero_irr`, `diff_zero_pot`: 𝒟 = -I_2 at the height zero, |s-(-π)| < πα.
* `diff_closest`: 𝒟 = I_{D_J} at the closest edge of a rational rotation, |s| < πc_J.
* `Dc_neg`: 𝒟(x,π-s) = -𝒟(x,π+s).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang
open Axis (Cyl VC)
open Smooth (mulS)
open Har (harm_UV harm_shift harm_height)
variable {α : ℝ} {Λ : ℕ∞} {J : ℕ}

/-- 13b_precision.tex:95-98 for the potential itself. -/
theorem LP_adj (α : ℝ) (μ : Measure Cyl) (s x : ℝ) : Tie.LP α μ s x - Tie.LP α μ (s + 2*(π*α)) x =
    Th x s - Th x (s + 2*(π*α)) - (VP μ (s - π*α) x - VP μ (s + π*α) x) -
      (VP μ (s + 2*(π*α) - π*α) x - VP μ (s + 2*(π*α) + π*α) x) := by
  have e : s + 2*(π*α) - π*α = s + π*α := by ring
  unfold Tie.LP; rw [e]; ring

/-- The right side of (5.28) at row r, s between πA_r and π(A_r+c_r). -/
def rowDiff (α : ℝ) (H : ℕ → ℝ → ℝ) (r : ℕ) (x s : ℝ) : ℝ :=
  JU α H r x (s - π * (row α r).A) + JV α H r x (s - π * (row α r).c) - JD α H r x (s - π * ((row α r).A + (row α r).c))

theorem cvE_neg (f : ℝ → ℝ) (θ : Circ) (x : ℝ) : cvE f (-θ) x = cvE f θ x := by
  unfold Ang.cvE; simp only [LineS.ell_neg]

/-- 𝒟(x,π-s) = -𝒟(x,π+s). -/
theorem Dc_neg (ρ : ℕ → ℝ → ℝ) (s x : ℝ) : Dc α ρ (-s) x = -Dc α ρ s x := by
  unfold Dc
  rw [← tsum_neg]
  refine tsum_congr fun j => ?_
  have e1 : ∀ w : ℝ, ((-s + w : ℝ) : Circ) = -((s - w : ℝ) : Circ) := fun w => by
    rw [show -s + w = -(s - w) by ring, AddCircle.coe_neg]
  have e2 : ∀ w : ℝ, ((-s - w : ℝ) : Circ) = -((s + w : ℝ) : Circ) := fun w => by
    rw [show -s - w = -(s + w) by ring, AddCircle.coe_neg]
  rw [e1, e2, cvE_neg, cvE_neg]; ring

/-! ### Harmonic functions of x + is -/

/-- A function that is harmonic in the strip a < y < b, at the height y + C. -/
theorem harm_strip {G : ℝ → ℝ → ℝ} {a b : ℝ} (h : HarmonicOnNhd (fun w : ℂ => G w.re w.im) {w | a < w.im ∧ w.im < b}) (C : ℝ) :
    HarmonicOnNhd (fun w : ℂ => G w.re (w.im + C)) {w | a < w.im + C ∧ w.im + C < b} := by
  have h1 := harm_shift h (C * Complex.I)
  simpa using h1

theorem harm_on {F G : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (h : ∀ w ∈ U, F w = G w) (hG : HarmonicOnNhd G U) :
    HarmonicOnNhd F U := fun w hw =>
  (harmonicAt_congr_nhds (eventually_of_mem (hU.mem_nhds hw) h)).2 (hG w hw)

theorem open_strip (a b : ℝ) : IsOpen {w : ℂ | a < w.im ∧ w.im < b} :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)

/-- The complex conjugate of the variable. -/
theorem harm_conj {f : ℂ → ℝ} {w : ℂ} (h : HarmonicAt f (conj w)) : HarmonicAt (fun v => f (conj v)) w := by
  obtain ⟨R, hR, h1⟩ := Metric.isOpen_iff.1 (isOpen_setOfPred_harmonicAt f) (conj w) h
  obtain ⟨F, hF, he⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := f) (z := conj w) (R := R) fun v hv => h1 hv
  have hb : ∀ v ∈ Metric.ball w R, conj v ∈ Metric.ball (conj w) R := fun v hv => by
    rw [Metric.mem_ball, Complex.dist_conj_conj]; exact hv
  have h2 : DifferentiableOn ℂ (conj ∘ F ∘ conj) (Metric.ball w R) := fun v hv => by
    have k := (hF _ (hb v hv)).differentiableAt.conj_conj
    rw [Complex.conj_conj] at k
    exact k.differentiableWithinAt
  have h3 := (h2.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))).harmonicAt_re
  refine (harmonicAt_congr_nhds (eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)) fun v hv => ?_)).2 h3
  change f (conj v) = (conj (F (conj v))).re
  rw [Complex.conj_re]; exact (he (hb v hv)).symm

/-- A harmonic function is continuous in (s,x). -/
theorem cont_strip {F : ℂ → ℝ} {U : Set ℂ} (h : HarmonicOnNhd F U) :
    ContinuousOn (fun p : ℝ × ℝ => F (pt p.2 p.1)) {p | pt p.2 p.1 ∈ U} :=
  h.continuousOn.comp (pt_cont.comp continuous_swap).continuousOn fun _ hp => hp

theorem cont_heights {G : ℝ → ℝ → ℝ} {I : Set ℝ} (h : HarmonicOnNhd (fun w : ℂ => G w.re w.im) {w | w.im ∈ I}) :
    ContinuousOn (fun p : ℝ × ℝ => G p.2 p.1) {p | p.1 ∈ I} := by
  refine ((cont_strip h).mono fun p hp => ?_).congr fun p _ => ?_
  · change (pt p.2 p.1).im ∈ I
    rw [pt_im]; exact hp
  · change G p.2 p.1 = G (pt p.2 p.1).re (pt p.2 p.1).im
    rw [pt_re, pt_im]

/-- Two functions of (s,x), continuous for s in the open set I, are equal there if they are equal almost everywhere. -/
theorem eq_heights {I : Set ℝ} (hI : IsOpen I) {F G : ℝ → ℝ → ℝ} (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) {p | p.1 ∈ I})
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) {p | p.1 ∈ I}) (h : ∀ᵐ s : ℝ, s ∈ I → ∀ᵐ x : ℝ, F s x = G s x) {s : ℝ}
    (hs : s ∈ I) (x : ℝ) : F s x = G s x := by
  have h1 : ∀ᵐ s : ℝ, s ∈ I → F s x = G s x := by
    filter_upwards [h] with s e hs
    have c1 : Continuous (F s) := hF.comp_continuous (f := fun x : ℝ => (s, x)) (by fun_prop) fun _ => hs
    have c2 : Continuous (G s) := hG.comp_continuous (f := fun x : ℝ => (s, x)) (by fun_prop) fun _ => hs
    exact congrFun ((Continuous.ae_eq_iff_eq volume c1 c2).1 (e hs)) x
  have c1 : ContinuousOn (fun s => F s x) I := hF.comp (f := fun s : ℝ => (s, x)) (by fun_prop) fun _ hs => hs
  have c2 : ContinuousOn (fun s => G s x) I := hG.comp (f := fun s : ℝ => (s, x)) (by fun_prop) fun _ hs => hs
  exact Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' hI.measurableSet).2 h1) hI c1 c2 hs

theorem ae_heights {P : ℝ × ℝ → Prop} (h : ∀ᵐ p : ℝ × ℝ, P p) : ∀ᵐ s : ℝ, ∀ᵐ x : ℝ, P (x, s) := by
  have h1 : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), P p.swap :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h1

/-! ### The rows -/

theorem width_le (hL : IsLen α Λ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) : (row α r).A + (row α r).c ≤ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · change 1 - α + α ≤ 1; linarith
  · rw [A_pred α hk]; exact (row_data hL hk (lt_of_succ h2).le).2.2.2.le

/-- (5.28), 13b_precision.tex:98: the right side is harmonic in its strip. -/
theorem rowDiff_harmonic (hL : IsLen α Λ) (b z : ℝ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) :
    HarmonicOnNhd (fun w : ℂ => rowDiff α (Ang.hE Λ α b z) r w.re w.im)
      {w | π * (row α r).A < w.im ∧ w.im < π * ((row α r).A + (row α r).c)} := by
  obtain ⟨hU, hV⟩ := harm_UV hL b z h1 h2
  have hD := (exists_I hL b z h1 h2).1
  obtain ⟨hc, hd, hA, -⟩ := row_data hL h1 h2
  replace hc := mul_pos Real.pi_pos hc
  have hcA : π * (row α r).c ≤ π * (row α r).A := mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
  have k1 := harm_height hU (-(π * (row α r).A))
  have k2 := harm_height hV (-(π * (row α r).c))
  have k3 := harm_height hD (-(π * ((row α r).A + (row α r).c)))
  simp only [← sub_eq_add_neg] at k1 k2 k3
  intro w hw
  have h3 : π * (row α r).A < w.im := hw.1
  have h4 : w.im < π * ((row α r).A + (row α r).c) := hw.2
  rw [mul_add] at h4
  refine ((k1 w ?_).add (k2 w ?_)).sub (k3 w ?_)
  · change |w.im - π * (row α r).A| < π * (row α r).c
    rw [abs_lt]; constructor <;> linarith
  · change |w.im - π * (row α r).c| < π * (row α r).A
    rw [abs_lt]; constructor <;> linarith
  · change |w.im - π * ((row α r).A + (row α r).c)| < π * (row α r).c
    rw [abs_lt, mul_add]; constructor <;> linarith

theorem rows_E (hL : IsLen α Λ) (b z : ℝ) :
    ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Ang.hE Λ α b z) (cylE α b z) r := (string_potential hL b z).1

/-- (5.28) at almost every point. -/
theorem diff_row_ae (hL : IsLen α Λ) (b z : ℝ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) :
    ∀ᵐ s : ℝ, s ∈ Ioo (π * (row α r).A) (π * ((row α r).A + (row α r).c)) → ∀ᵐ x : ℝ,
      VP (cylE α b z) (s - π*α) x - VP (cylE α b z) (s + π*α) x = rowDiff α (Ang.hE Λ α b z) r x s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  filter_upwards [ae_heights (off_eq hL (rows_E hL b z))] with s hs hI
  filter_upwards [hs] with x hx
  have e := congrArg Complex.re (hx k h2 hI.1 hI.2)
  rw [Complex.ofReal_re, Complex.sub_re, Complex.add_re] at e
  exact e

/-- 13b_precision.tex:99 at almost every point near the height zero. -/
theorem diff_zero_ae (hL : IsLen α Λ) (b z : ℝ) : ∀ᵐ s : ℝ, s ∈ Ioo (-(π*α)) (π*α) → ∀ᵐ x : ℝ,
    VP (cylE α b z) (s - π - π*α) x - VP (cylE α b z) (s - π + π*α) x = -JD α (Ang.hE Λ α b z) 1 x s := by
  filter_upwards [ae_heights (zero_ae hL (rows_E hL b z))] with s hs hI
  filter_upwards [hs] with x hx
  exact hx (abs_lt.2 hI)

theorem one_le_len (hL : IsLen α Λ) : ((1:ℕ):ℕ∞) ≤ Λ := by
  rcases eq_or_ne Λ ⊤ with rfl | h
  · exact le_top
  · obtain ⟨J, rfl⟩ := ENat.ne_top_iff_exists.1 h
    exact_mod_cast (hL.last J rfl).1

/-- I_2 is harmonic for |y| < πα. -/
theorem harm_first (hL : IsLen α Λ) (b z : ℝ) :
    HarmonicOnNhd (fun w : ℂ => JD α (Ang.hE Λ α b z) 1 w.re w.im) {w | w.im ∈ Ioo (-(π*α)) (π*α)} :=
  (exists_I hL b z le_rfl (one_le_len hL)).1.mono fun _ hw => abs_lt.2 hw

/-! ### Irrational angles -/

theorem circ_ne {s : ℝ} (h0 : 0 < |s|) (h1 : |s| < 2*π) : ((s : ℝ) : Circ) ≠ 0 := fun h => by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2*π)).1 h
  rw [zsmul_eq_mul] at hn
  have hπ := Real.two_pi_pos
  rcases eq_or_ne n 0 with rfl | h2
  · rw [← hn, Int.cast_zero, zero_mul, abs_zero] at h0; exact h0.false
  · have h3 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h2
    rw [← hn, abs_mul, abs_of_pos hπ] at h1
    nlinarith

theorem DcE_ae (hL : IsLen α ⊤) (b z s : ℝ) : ∀ᵐ x : ℝ, Dc α (rhoE ⊤ α b z) s x =
    VP (cylE α b z) (s - π*α) x - VP (cylE α b z) (s + π*α) x := by
  rw [cylE_eq hL]
  exact Dc_ae hL (eqComp hL b z) (fun j _ => spdE_cont hL b z (.U j)) (fun j _ => ⟨bdC α, fun x => spdE_bd hL b z (.U j) x⟩) s

theorem DcE_cont (hL : IsLen α ⊤) (b z : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => Dc α (rhoE ⊤ α b z) p.1 p.2) {p | ((p.1 : ℝ) : Circ) ≠ 0} :=
  Dc_cont hL (eqComp hL b z) (fun j _ => spdE_cont hL b z (.U j)) (fun j _ => ⟨bdC α, fun x => spdE_bd hL b z (.U j) x⟩)

/-- (5.28) at every point, irrational angles, every z. -/
theorem diff_row_irr (hL : IsLen α ⊤) (b z : ℝ) {r : ℕ} (h1 : 1 ≤ r) {x s : ℝ} (h3 : π * (row α r).A < s)
    (h4 : s < π * ((row α r).A + (row α r).c)) : Dc α (rhoE ⊤ α b z) s x = rowDiff α (Ang.hE ⊤ α b z) r x s := by
  refine eq_heights (F := Dc α (rhoE ⊤ α b z)) (G := fun s x => rowDiff α (Ang.hE ⊤ α b z) r x s) isOpen_Ioo
    ((DcE_cont hL b z).mono fun p hp => ?_) (cont_heights (rowDiff_harmonic hL b z h1 le_top)) ?_ ⟨h3, h4⟩ x
  · obtain ⟨hc, hd, hA, -⟩ := row_data hL h1 le_top
    have hπ := Real.pi_pos
    have h5 : 0 < p.1 := (mul_pos hπ (by linarith : 0 < (row α r).A)).trans hp.1
    have h6 : p.1 < π := hp.2.trans_le (mul_le_of_le_one_right hπ.le (width_le hL h1 le_top))
    exact circ_ne (abs_pos.2 h5.ne') (by rw [abs_of_pos h5]; linarith)
  · filter_upwards [diff_row_ae hL b z h1 le_top] with s hs hI
    filter_upwards [hs hI, DcE_ae hL b z s] with x e1 e2
    rw [e2, e1]

/-- 13b_precision.tex:99 at every point, irrational angles, every z: 𝒟 = -I_2 near the height zero. -/
theorem diff_zero_irr (hL : IsLen α ⊤) (b z : ℝ) {x y : ℝ} (hy : |y| < π*α) :
    Dc α (rhoE ⊤ α b z) (y - π) x = -JD α (Ang.hE ⊤ α b z) 1 x y := by
  have hπ := Real.pi_pos
  have hα : π*α ≤ π/2 := by nlinarith [hL.le_half]
  refine eq_heights (F := fun y x => Dc α (rhoE ⊤ α b z) (y - π) x) (G := fun y x => -JD α (Ang.hE ⊤ α b z) 1 x y) isOpen_Ioo
    ((DcE_cont hL b z).comp (f := fun p : ℝ × ℝ => (p.1 - π, p.2)) (by fun_prop) fun p hp => ?_)
    (cont_heights (harm_first hL b z)).neg ?_ (abs_lt.1 hy) x
  · have h5 : -(π*α) < p.1 := hp.1
    have h6 : p.1 < π*α := hp.2
    have h7 : p.1 - π < 0 := by linarith
    exact circ_ne (abs_pos.2 h7.ne) (by change |p.1 - π| < _; rw [abs_of_neg h7]; linarith)
  · filter_upwards [diff_zero_ae hL b z] with s hs hI
    filter_upwards [hs hI, DcE_ae hL b z (s - π)] with x e1 e2
    rw [e2, e1]

/-! ### Continuous potentials -/

theorem DV_cont (hL : IsLen α Λ) (b z : ℝ) (h : Λ ≠ ⊤ ∨ z ≠ 0) :
    Continuous fun p : ℝ × ℝ => VP (cylE α b z) (p.1 - π*α) p.2 - VP (cylE α b z) (p.1 + π*α) p.2 := by
  have h1 := VP_cont ((string_potential hL b z).2 h).1
  exact (h1.comp (f := fun p : ℝ × ℝ => (p.1 - π*α, p.2)) (by fun_prop)).sub
    (h1.comp (f := fun p : ℝ × ℝ => (p.1 + π*α, p.2)) (by fun_prop))

/-- (5.28) at every point for a continuous potential. -/
theorem diff_row_pot (hL : IsLen α Λ) (b z : ℝ) (h : Λ ≠ ⊤ ∨ z ≠ 0) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) {x s : ℝ}
    (h3 : π * (row α r).A < s) (h4 : s < π * ((row α r).A + (row α r).c)) :
    VP (cylE α b z) (s - π*α) x - VP (cylE α b z) (s + π*α) x = rowDiff α (Ang.hE Λ α b z) r x s :=
  eq_heights (F := fun s x => VP (cylE α b z) (s - π*α) x - VP (cylE α b z) (s + π*α) x)
    (G := fun s x => rowDiff α (Ang.hE Λ α b z) r x s) isOpen_Ioo (DV_cont hL b z h).continuousOn
    (cont_heights (rowDiff_harmonic hL b z h1 h2)) (diff_row_ae hL b z h1 h2) ⟨h3, h4⟩ x

/-- 13b_precision.tex:99 at every point for a continuous potential: 𝒟 = -I_2 near the height zero. -/
theorem diff_zero_pot (hL : IsLen α Λ) (b z : ℝ) (h : Λ ≠ ⊤ ∨ z ≠ 0) {x y : ℝ} (hy : |y| < π*α) :
    VP (cylE α b z) (y - π - π*α) x - VP (cylE α b z) (y - π + π*α) x = -JD α (Ang.hE Λ α b z) 1 x y :=
  eq_heights (F := fun y x => VP (cylE α b z) (y - π - π*α) x - VP (cylE α b z) (y - π + π*α) x)
    (G := fun y x => -JD α (Ang.hE Λ α b z) 1 x y) isOpen_Ioo
    ((DV_cont hL b z h).comp (f := fun p : ℝ × ℝ => (p.1 - π, p.2)) (by fun_prop)).continuousOn
    (cont_heights (harm_first hL b z)).neg (diff_zero_ae hL b z) (abs_lt.1 hy) x

/-- (5.27) at every point: the closest edge of a rational rotation. -/
theorem diff_closest (hJ : Complete α J) (b z : ℝ) {x y : ℝ} (hy : |y| < π * (row α J).c) :
    VP (cylE α b z) (y - π*α) x - VP (cylE α b z) (y + π*α) x = JD α (Ang.hE (J:ℕ∞) α b z) J x y := by
  refine eq_heights (F := fun y x => VP (cylE α b z) (y - π*α) x - VP (cylE α b z) (y + π*α) x)
    (G := fun y x => JD α (Ang.hE (J:ℕ∞) α b z) J x y) (I := Ioo (-(π * (row α J).c)) (π * (row α J).c)) isOpen_Ioo
    (DV_cont hJ.isLen b z (Or.inl (ENat.natCast_ne_top J))).continuousOn
    (cont_heights ((exists_I hJ.isLen b z hJ.one_le le_rfl).1.mono fun _ hw => abs_lt.2 hw)) ?_ (abs_lt.1 hy) x
  filter_upwards [ae_heights (top_ae hJ (rows_E hJ.isLen b z))] with s hs hI
  filter_upwards [hs] with x hx
  exact hx (abs_lt.2 hI)

end XXZ.AnnalsGibbs.TBA.Original

#print axioms XXZ.AnnalsGibbs.TBA.Original.LP_adj
#print axioms XXZ.AnnalsGibbs.TBA.Original.Dc_neg
#print axioms XXZ.AnnalsGibbs.TBA.Original.rowDiff_harmonic
#print axioms XXZ.AnnalsGibbs.TBA.Original.diff_row_irr
#print axioms XXZ.AnnalsGibbs.TBA.Original.diff_zero_irr
#print axioms XXZ.AnnalsGibbs.TBA.Original.diff_row_pot
#print axioms XXZ.AnnalsGibbs.TBA.Original.diff_zero_pot
#print axioms XXZ.AnnalsGibbs.TBA.Original.diff_closest
