import Original56.EndKink
import Original56.PlaneLaw
import AnnalsGibbs.ClaudeTBAWitR

/-!
(5.30) from the distributional Laplacian (13_matching.tex:41-67, 84-85).

At a rational angle the difference 𝒟 does not determine the last pair of strings.  The text uses the two potentials themselves:
(5.27) and its form at the exit t_J = π(1-σ/s).

* `log_kink`: ℋ near the exit is log|sinh((x+i(π+|y|-π/s))/2)|; its normal derivative has the jump 2πK_{c_J}(x).
* `last_kink`: the two potentials without -G have kinks with the jumps 2π(T - H/2) and 2π·H/2.
* `terminal_lap`: with the term -πW(x)dx of -G, μ_{t_J-a} = (T-H/2-W/2)dx = ρ₊dx and μ_{t_J+a} = (H/2-W/2)dx = ρ₋dx.
* `pi_lap`: (5.27) is harmonic near y = 0, so μ_{π-a} = μ_{π+a} = 0.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Har Bridge.Steps
open Axis (Cyl VC mC)
open Smooth (mulS mulC Decay)
open scoped LogQuad

/-! ### Scaling of the functions with given normal derivatives -/

theorem Kink.mono {r t : ℝ} (h : r ≤ t) {f : ℂ → ℝ} {k : ℝ → ℝ} (K : Kink t f k) : Kink r f k where
  cont := K.cont.mono fun w (hw : |w.im| < r) => lt_of_lt_of_le hw h
  harm := fun w hw => K.harm w ⟨lt_of_lt_of_le hw.1 h, hw.2⟩
  bdd := fun R ρ hρ => K.bdd R ρ (hρ.trans_le h)
  jump := K.jump

theorem Mid.smul {t : ℝ} {F : ℝ → ℝ → ℝ} {X : ℝ → ℝ} (c : ℝ) (h : Mid t F X) :
    Mid t (fun x y => c * F x y) fun x => c * X x where
  harm := fun w hw => (h.harm w hw).const_smul
  zero := fun x => by rw [h.zero, mul_zero]
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd
    refine ⟨|c| * C, fun x y hy => ?_⟩
    rw [deriv_const_mul_field, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x y hy) (abs_nonneg _)
  mid := fun x => by
    have e : _root_.deriv (fun y => c * F x y) = fun y => c * _root_.deriv (F x) y := funext fun y => deriv_const_mul_field c
    rw [e]
    have h1 := (h.mid x).const_mul c
    rwa [mul_left_comm] at h1

theorem Mid.zero' (t : ℝ) : Mid t (fun _ _ => 0) fun _ => 0 where
  harm := fun w _ => harmonicAt_const 0
  zero := fun _ => rfl
  bdd := ⟨0, fun x y _ => by simp⟩
  mid := fun x => by simp

/-! ### The logarithm -/

theorem Th_harm {b : ℝ} (hb : b ≤ π) : HarmonicOnNhd (fun w : ℂ => Th w.re w.im) {w | |w.im| < b} := fun w hw => by
  have h1 := Ang.harm_pi (ζ := w) (lt_of_lt_of_le (show |w.im| < b from hw) hb)
  have e : (fun w : ℂ => Real.log ‖Complex.sinh (wL (w.re, π + w.im) / 2)‖) = fun w : ℂ => Th w.re w.im := funext fun w => by
    rw [← log_sinh_Th]; rfl
  rwa [e] at h1

/-- log|sinh((x+i(π+|y|-πc))/2)|. -/
def LK (c : ℝ) (w : ℂ) : ℝ := Th w.re (|w.im| - π * c)

theorem LK_up (c : ℝ) {w : ℂ} (h : 0 ≤ w.im) : LK c w = Th w.re (w.im + -(π * c)) := by
  unfold LK; rw [abs_of_nonneg h, sub_eq_add_neg]

theorem LK_low (c : ℝ) {w : ℂ} (h : w.im ≤ 0) : LK c w = Th w.re (w.im + π * c) := by
  unfold LK; rw [abs_of_nonpos h, ← Th_even]; congr 1; ring

section Log
variable {c : ℝ} (h0 : 0 < c) (h1 : c < 1)
include h0 h1

theorem pic : 0 < π * c ∧ π * c < π := by
  have hπ := Real.pi_pos
  exact ⟨by positivity, by nlinarith⟩

theorem LK_harm : HarmonicOnNhd (LK c) {w | |w.im| < π * c ∧ w.im ≠ 0} := by
  obtain ⟨hc, hc1⟩ := pic h0 h1
  rintro w ⟨h2, h3⟩
  obtain ⟨h4, h5⟩ := abs_lt.1 h2
  rcases lt_or_gt_of_ne h3 with h6 | h6
  · have k := harm_height (Th_harm le_rfl) (π * c) w (show |w.im + π * c| < π from abs_lt.2 ⟨by linarith, by linarith⟩)
    refine (harmonicAt_congr_nhds ?_).2 k
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds (show w ∈ {w : ℂ | w.im < 0} from h6)] with v hv
    exact LK_low c (le_of_lt hv)
  · have k := harm_height (Th_harm le_rfl) (-(π * c)) w (show |w.im + -(π * c)| < π from abs_lt.2 ⟨by linarith, by linarith⟩)
    refine (harmonicAt_congr_nhds ?_).2 k
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show w ∈ {w : ℂ | 0 < w.im} from h6)] with v hv
    exact LK_up c (le_of_lt hv)

theorem LK_dir_up (x : ℝ) {y : ℝ} (h2 : 0 < y) (h3 : y < π * c) : dir (LK c) Complex.I (pt x y) = Th' x (y + -(π * c)) := by
  obtain ⟨hc, hc1⟩ := pic h0 h1
  have k1 := dir_y (harm_analytic (LK_harm h0 h1)) (x := x) (y := y)
    ⟨by rw [pt_im]; exact abs_lt.2 ⟨by linarith, h3⟩, by rw [pt_im]; exact h2.ne'⟩
  have k2 := (Th_deriv (den_pos' (s := y + -(π * c)) (abs_lt.2 ⟨by linarith, by linarith⟩) x)).comp_add_const y (-(π * c))
  refine k1.unique (k2.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds h2] with v hv
  rw [LK_up c (by rw [pt_im]; exact hv.le), pt_re, pt_im]

theorem LK_dir_low (x : ℝ) {y : ℝ} (h2 : y < 0) (h3 : -(π * c) < y) : dir (LK c) Complex.I (pt x y) = Th' x (y + π * c) := by
  obtain ⟨hc, hc1⟩ := pic h0 h1
  have k1 := dir_y (harm_analytic (LK_harm h0 h1)) (x := x) (y := y)
    ⟨by rw [pt_im]; exact abs_lt.2 ⟨h3, by linarith⟩, by rw [pt_im]; exact h2.ne⟩
  have k2 := (Th_deriv (den_pos' (s := y + π * c) (abs_lt.2 ⟨by linarith, by linarith⟩) x)).comp_add_const y (π * c)
  refine k1.unique (k2.congr_of_eventuallyEq ?_)
  filter_upwards [gt_mem_nhds h2] with v hv
  rw [LK_low c (by rw [pt_im]; exact hv.le), pt_re, pt_im]

theorem Th'_le (x : ℝ) {s : ℝ} (hs : |s| ≤ π * c) : |Th' x s| ≤ π * KK c 0 := by
  have hπ := Real.pi_pos
  have pos : ∀ s : ℝ, 0 < s → s ≤ π * c → |Th' x s| ≤ π * KK c 0 := fun s h2 h3 => by
    have h4 : s = π * (s/π) := by field_simp
    have h5 : 0 < s/π := by positivity
    have h6 : s/π ≤ c := by rw [div_le_iff₀ hπ]; linarith
    rw [h4, Th'_KK, abs_neg, abs_mul, abs_of_pos hπ, abs_of_pos (KK_pos h5 (h6.trans_lt h1) x)]
    exact mul_le_mul_of_nonneg_left ((KK_le h5 (h6.trans_lt h1) x).trans (KK_zero_mono h5 h6 h1)) hπ.le
  have odd : ∀ s : ℝ, Th' x (-s) = -Th' x s := fun s => by unfold Th'; rw [Real.sin_neg, Real.cos_neg, neg_div]
  obtain ⟨h7, h8⟩ := abs_le.1 hs
  rcases lt_trichotomy s 0 with h | h | h
  · have := pos (-s) (by linarith) (by linarith)
    rwa [odd, abs_neg] at this
  · subst h
    have : Th' x 0 = 0 := by unfold Th'; simp
    rw [this, abs_zero]
    exact mul_nonneg hπ.le (KK_pos h0 h1 0).le
  · exact pos s h h8

theorem Th'_cont (x : ℝ) {s : ℝ} (hs : |s| < π) : ContinuousAt (Th' x) s := by
  have hd : 2 * (Real.cosh x + Real.cos s) ≠ 0 := mul_ne_zero two_ne_zero (den_pos' hs x).ne'
  have h2 : ContinuousAt (fun s => 2 * (Real.cosh x + Real.cos s)) s := by fun_prop
  exact (Real.continuous_sin.continuousAt.div h2 hd).neg

/-- The logarithm near the exit is harmonic for y ≠ 0; its normal derivative tends to ±πK_c(x) at y = 0. -/
theorem log_kink : Kink (π * c) (LK c) (KK c) := by
  obtain ⟨hc, hc1⟩ := pic h0 h1
  have hπ := Real.pi_pos
  have e1 : ∀ x, Th' x (0 + -(π * c)) = π * KK c x := fun x => by
    rw [zero_add, ← mul_neg, Th'_KK, Plane.KK_odd]; ring
  have e2 : ∀ x, Th' x (0 + π * c) = -(π * KK c x) := fun x => by rw [zero_add, Th'_KK]
  refine kink_of hc (LK_harm h0 h1) (fun R ρ hρ => ⟨π * KK c 0, fun w _ h2 h3 => ?_⟩) (fun x => ?_)
    ⟨fun x => π * KK c x, fun x => -(π * KK c x), fun x => ?_, fun x => ?_, fun x => by ring⟩
  · obtain ⟨h4, h5⟩ := abs_lt.1 (h2.trans_lt hρ)
    rw [← pt_eta w]
    rcases lt_or_gt_of_ne h3 with h6 | h6
    · rw [LK_dir_low h0 h1 _ h6 h4]
      exact Th'_le h0 h1 _ (abs_le.2 ⟨by linarith, by linarith⟩)
    · rw [LK_dir_up h0 h1 _ h6 h5]
      exact Th'_le h0 h1 _ (abs_le.2 ⟨by linarith, by linarith⟩)
  · have k1 : ContinuousAt (Th x) (|(0:ℝ)| - π * c) := by
      refine (Th_deriv (den_pos' ?_ x)).continuousAt
      rw [abs_zero, zero_sub, abs_neg, abs_of_pos hc]; exact hc1
    have k2 : ContinuousAt (fun y : ℝ => LK c (pt x y)) 0 := by
      have k3 : (fun y : ℝ => LK c (pt x y)) = fun y => Th x (|y| - π * c) := funext fun y => by unfold LK; rw [pt_re, pt_im]
      rw [k3]
      exact ContinuousAt.comp (f := fun y : ℝ => |y| - π * c) (g := Th x) (x := 0) k1 (by fun_prop)
    exact k2.tendsto.mono_left nhdsWithin_le_nhds
  · have k1 := Th'_cont h0 h1 x (s := 0 + -(π * c)) (by rw [zero_add, abs_neg, abs_of_pos hc]; exact hc1)
    have k2 := (ContinuousAt.comp (f := fun y : ℝ => y + -(π * c)) (g := Th' x) (x := 0) k1 (by fun_prop)).tendsto
    rw [Function.comp_apply, e1] at k2
    refine (k2.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hc] with y hy using (LK_dir_up h0 h1 x hy.1 hy.2).symm
  · have k1 := Th'_cont h0 h1 x (s := 0 + π * c) (by rw [zero_add, abs_of_pos hc]; exact hc1)
    have k2 := (ContinuousAt.comp (f := fun y : ℝ => y + π * c) (g := Th' x) (x := 0) k1 (by fun_prop)).tendsto
    rw [Function.comp_apply, e2] at k2
    refine (k2.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show -(π * c) < 0 by linarith)] with y hy using (LK_dir_low h0 h1 x hy.2 hy.1).symm

end Log

/-! ### The last pair -/

section Last
variable {α : ℝ} {J : ℕ} (hJ : Complete α J) (b z : ℝ)
include hJ

theorem last_c : 0 < (row α J).c ∧ (row α J).c < 1 ∧ (row α J).A = (row α J).c := by
  obtain ⟨h1, -, h3, h4⟩ := row_data hJ.isLen hJ.one_le le_rfl
  rw [hJ.d_last, add_zero] at h3
  exact ⟨h1, h3 ▸ h4, h3⟩

/-- (13_matching.tex:41-57): the two potentials at the exit height without -G; for ε = 1 at t_J - a, for ε = -1 at t_J + a.  The
jumps of the normal derivatives are 2π(T - H/2) and 2πH/2. -/
theorem last_kink {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ f : ℂ → ℝ, Kink (π * (row α J).c) f
        (fun x => if ε = 1 then TE α b z J x - Ang.hE J α b z J x / 2 else Ang.hE J α b z J x / 2) ∧
      ∀ x y : ℝ, y ≠ 0 → |y| < π * (row α J).c → f (pt x y) =
        if 0 < (row α J).σ * y then exitN α (Ang.hE J α b z) J ε x y
        else if ε = 1 then exitU α (Ang.hE J α b z) J x y else exitV α (Ang.hE J α b z) J x y := by
  obtain ⟨hc0, hc1, hA⟩ := last_c hJ
  have hL := hJ.isLen
  have hc : 0 < π * (row α J).c := mul_pos Real.pi_pos hc0
  have hr := eq_reg hL b z
  have hσ := Plane.sg_cases α J
  obtain ⟨dU, dV⟩ := decUV hL hr J hJ.one_le le_rfl
  obtain ⟨hU, hV⟩ := harm_UV hL b z hJ.one_le le_rfl
  rw [hA] at dV hV
  have wU := (wall_of_decay hc dU hU).toMid
  have wV := (wall_of_decay hc dV hV).toMid
  have wD := wall_of_decay hc (decD hL hr hJ.one_le le_rfl) (exists_I hL b z hJ.one_le le_rfl).1
  have hlog := (log_kink hc0 hc1).smul hc (1/2)
  -- the logarithm on both sides
  have lp : ∀ x y : ℝ, 0 < (row α J).σ * y →
      LK (row α J).c (pt x y) = Real.log ‖Complex.sinh (wL (x, tU α J + y) / 2)‖ := fun x y h => by
    rw [log_exit α J hA]
    rcases hσ with h2 | h2 <;> rw [h2] at h ⊢
    · rw [LK_up _ (by rw [pt_im]; linarith), pt_re, pt_im]; congr 1; ring
    · rw [LK_low _ (by rw [pt_im]; linarith), pt_re, pt_im]; congr 1; ring
  have ln : ∀ x y : ℝ, (row α J).σ * y < 0 →
      LK (row α J).c (pt x y) = Real.log ‖Complex.sinh (wL (x, -tU α J + y) / 2)‖ := fun x y h => by
    rw [log_entrance α J hA]
    rcases hσ with h2 | h2 <;> rw [h2] at h ⊢
    · rw [LK_low _ (by rw [pt_im]; linarith), pt_re, pt_im]; congr 1; ring
    · rw [LK_up _ (by rw [pt_im]; linarith), pt_re, pt_im]; congr 1; ring
  have hy0 : ∀ y : ℝ, y ≠ 0 → (row α J).σ * y ≠ 0 := fun y h => mul_ne_zero (by rcases hσ with h | h <;> rw [h] <;> norm_num) h
  rcases hε with rfl | rfl
  · obtain ⟨g, hg, eg⟩ := edge_kink_sign hc le_rfl (wU.smul 2) wD (Mid.zero' _) (fun x y _ => Jf_odd _ x y) hσ
    refine ⟨_, by convert hlog.add hc (hg.smul hc (1/2)) using 2 with x; rw [ite_eq_left rfl, ← (X_endrow hJ b z x).1]; ring,
      fun x y h5 h6 => ?_⟩
    rw [eg x y h5 h6]
    rcases lt_or_gt_of_ne (hy0 y h5) with h7 | h7
    · rw [ite_eq_left h7, ite_eq_right (not_lt.2 h7.le), ite_eq_left rfl, ln x y h7]
      unfold exitU JU JD
      rw [mul_assoc (row α J).σ]; ring
    · rw [ite_eq_right (not_lt.2 h7.le), ite_eq_left h7, lp x y h7]
      unfold exitN JD
      rw [mul_assoc (row α J).σ]; ring
  · obtain ⟨g, hg, eg⟩ := edge_kink_sign hc le_rfl (wV.smul 2) wD (Mid.zero' _) (fun x y _ => Jf_odd _ x y) hσ
    have hne : ¬ ((-1:ℝ) = 1) := by norm_num
    refine ⟨_, by convert hlog.add hc (hg.smul hc (-(1/2))) using 2 with x; rw [ite_eq_right hne, ← (X_endrow hJ b z x).2]; ring,
      fun x y h5 h6 => ?_⟩
    rw [eg x y h5 h6]
    rcases lt_or_gt_of_ne (hy0 y h5) with h7 | h7
    · rw [ite_eq_left h7, ite_eq_right (not_lt.2 h7.le), ite_eq_right hne, ln x y h7]
      unfold exitV JV JD
      rw [mul_assoc (row α J).σ]; ring
    · rw [ite_eq_right (not_lt.2 h7.le), ite_eq_left h7, lp x y h7]
      unfold exitN JD
      rw [mul_assoc (row α J).σ]; ring

theorem last_s : 0 < (((row α J).u + (row α J).v : ℕ) : ℝ) ∧ (row α J).c = 1 / (((row α J).u + (row α J).v : ℕ) : ℝ) := by
  have h := hJ.rational.1
  have h1 := (last_c hJ).1
  rw [h, one_div, inv_pos] at h1
  exact ⟨h1, h⟩

/-- The two values G(x+i(y∓σ_Jπ/s)) are equal to G at the height π/s+y, at the signed distance y from its zero line. -/
theorem last_G (x y : ℝ) :
    GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) x (y - (row α J).σ * π * (row α J).c) =
        -GZ ((row α J).u + (row α J).v : ℕ) (WE α J b z) (pt x y) ∧
      GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) x (y + (row α J).σ * π * (row α J).c) =
        -GZ ((row α J).u + (row α J).v : ℕ) (WE α J b z) (pt x y) := by
  obtain ⟨hs, e⟩ := last_s hJ
  have h1 := GP_shift hs (W := WE α J b z) x y
  unfold GZ
  rw [pt_re, pt_im, neg_neg, e]
  rcases Plane.sg_cases α J with h | h <;> rw [h]
  · refine ⟨?_, by congr 1; ring⟩
    rw [h1]; congr 1; ring
  · refine ⟨by congr 1; ring, ?_⟩
    rw [h1]; congr 1; ring

/-- **(5.30) from the Laplacian** (13_matching.tex:41-67).  μ is a finite measure on the cylinder and V its potential, given near
the exit t_J of the last pair by the two functions of the text and the common term -G.  ℋ, I_s, I_u, I_v give the jumps 2π(T-H/2)
and 2πH/2 of the normal derivatives, the zero line of G gives -πW.  Hence the restrictions of
μ to the heights t_J-a, t_J+a of the two vertices at this edge are ρ₊dx, ρ₋dx. -/
theorem terminal_lap {μ : Measure Cyl} [IsFiniteMeasure μ] {c : ℝ} (hV : ∀ᵐ p : ℝ × ℝ,
      (0 < (row α J).σ * p.2 → |p.2| < 2 * (π * (row α J).c) →
        VC μ ((tU α J + p.2 - π*α : ℝ) : Circ) p.1 = exitN α (Ang.hE J α b z) J 1 p.1 p.2 -
          GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) p.1 (p.2 - (row α J).σ * π * (row α J).c) + c ∧
        VC μ ((tU α J + p.2 + π*α : ℝ) : Circ) p.1 = exitN α (Ang.hE J α b z) J (-1) p.1 p.2 -
          GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) p.1 (p.2 - (row α J).σ * π * (row α J).c) + c) ∧
      ((row α J).σ * p.2 < 0 → |p.2| < π * (row α J).c →
        VC μ ((tU α J + p.2 - π*α : ℝ) : Circ) p.1 = exitU α (Ang.hE J α b z) J p.1 p.2 -
          GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) p.1 (p.2 + (row α J).σ * π * (row α J).c) + c ∧
        VC μ ((tU α J + p.2 + π*α : ℝ) : Circ) p.1 = exitV α (Ang.hE J α b z) J p.1 p.2 -
          GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) p.1 (p.2 + (row α J).σ * π * (row α J).c) + c)) :
    lineM (mC μ) ((tU α J - π*α : ℝ) : Circ) = Plane.dens (rhoE J α b z J) ∧
      lineM (mC μ) ((tU α J + π*α : ℝ) : Circ) = Plane.dens (tauE J α b z) ∧
      ∀ x, TE α b z J x - Ang.hE J α b z J x / 2 - WE α J b z x / 2 = rhoE J α b z J x ∧
        Ang.hE J α b z J x / 2 - WE α J b z x / 2 = tauE J α b z x := by
  obtain ⟨hc0, hc1, -⟩ := last_c hJ
  obtain ⟨hs, es⟩ := last_s hJ
  have hπ := Real.pi_pos
  have hc : 0 < π * (row α J).c := mul_pos hπ hc0
  have hcπ : π * (row α J).c ≤ π := by nlinarith
  have C := eqComp hJ.isLen b z
  obtain ⟨hWc, M, hM⟩ := WE_reg α J b z
  have hG := (GZ_kink hs (WE_int hJ.isLen b z) hM hWc).mono (r := π * (row α J).c) (by rw [← es]; linarith)
  have hconst : Kink (π * (row α J).c) (fun _ => c) fun _ => 0 := kink_of_harm hc fun w _ => harmonicAt_const c
  have hH : ∀ x, Ang.hE J α b z J x = TE α b z J x - rhoE J α b z J x + tauE J α b z x := fun x => by
    unfold Ang.hE Plane.holes; rw [ite_eq_left rfl]
  have key : ∀ x, TE α b z J x - Ang.hE J α b z J x / 2 - WE α J b z x / 2 = rhoE J α b z J x ∧
      Ang.hE J α b z J x / 2 - WE α J b z x / 2 = tauE J α b z x := fun x => by
    rw [hH]; unfold WE; constructor <;> ring
  have hn : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae (Measure.ae_ne volume 0)
  have hy0 : ∀ y : ℝ, y ≠ 0 → (row α J).σ * y ≠ 0 := fun y h =>
    mul_ne_zero (by rcases Plane.sg_cases α J with h | h <;> rw [h] <;> norm_num) h
  have hne : ¬ ((-1:ℝ) = 1) := by norm_num
  refine ⟨?_, ?_, key⟩
  · obtain ⟨f, hf, he⟩ := last_kink hJ b z (ε := 1) (Or.inl rfl)
    refine (strip_single μ hc hcπ (h := rhoE J α b z J) (by
      convert (hf.add hc hG).add hc hconst using 2 with x
      rw [ite_eq_left rfl, ← (key x).1]; ring) (C.int_ρ J hJ.one_le le_rfl)
      ((C.ρ_mem J hJ.one_le le_rfl).mono fun x hx => hx.1) ?_).1
    filter_upwards [hV, hn] with q h5 h6 h7
    rw [he q.1 q.2 h6 h7, show tU α J - π*α + q.2 = tU α J + q.2 - π*α by ring]
    rcases lt_or_gt_of_ne (hy0 q.2 h6) with h8 | h8
    · rw [ite_eq_right (not_lt.2 h8.le), ite_eq_left rfl, (h5.2 h8 h7).1, (last_G hJ b z q.1 q.2).2]; ring
    · rw [ite_eq_left h8, (h5.1 h8 (by linarith)).1, (last_G hJ b z q.1 q.2).1]; ring
  · obtain ⟨f, hf, he⟩ := last_kink hJ b z (ε := -1) (Or.inr rfl)
    refine (strip_single μ hc hcπ (h := tauE J α b z) (by
      convert (hf.add hc hG).add hc hconst using 2 with x
      rw [ite_eq_right hne, ← (key x).2]; ring) (C.int_τ J rfl) ((C.τ_mem J rfl).mono fun x hx => hx.1) ?_).1
    filter_upwards [hV, hn] with q h5 h6 h7
    rw [he q.1 q.2 h6 h7, show tU α J + π*α + q.2 = tU α J + q.2 + π*α by ring]
    rcases lt_or_gt_of_ne (hy0 q.2 h6) with h8 | h8
    · rw [ite_eq_right (not_lt.2 h8.le), ite_eq_right hne, (h5.2 h8 h7).2, (last_G hJ b z q.1 q.2).2]; ring
    · rw [ite_eq_left h8, (h5.1 h8 (by linarith)).2, (last_G hJ b z q.1 q.2).1]; ring

/-- (13_matching.tex:84-85): (5.27) is harmonic near the edge π, so the restrictions of μ to the heights π ± a of the two vertices
at this edge vanish. -/
theorem pi_lap {I : ℝ → ℝ → ℝ} (hI : DataRow α b z J I) {μ : Measure Cyl} [IsFiniteMeasure μ] {c : ℝ}
    (hV : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c →
      VC μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ + I p.1 p.2) -
        GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) p.1 p.2 + c ∧
      VC μ ((π + (p.2 + π*α) : ℝ) : Circ) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ - I p.1 p.2) -
        GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) p.1 p.2 + c) :
    ∀ y, |y| < π * (row α J).c → lineM (mC μ) ((π - π*α + y : ℝ) : Circ) = 0 ∧ lineM (mC μ) ((π + π*α + y : ℝ) : Circ) = 0 := by
  obtain ⟨hc0, hc1, -⟩ := last_c hJ
  obtain ⟨hs, es⟩ := last_s hJ
  have hπ := Real.pi_pos
  have hc : 0 < π * (row α J).c := mul_pos hπ hc0
  have hcπ : π * (row α J).c ≤ π := by nlinarith
  have h1 : HarmonicOnNhd (fun w : ℂ => Real.log ‖Complex.sinh (wL (w.re, π + w.im) / 2)‖) {w | |w.im| < π * (row α J).c} :=
    fun w hw => Ang.harm_pi (lt_of_lt_of_le (show |w.im| < _ from hw) hcπ)
  have h2 := GP_harm hs (WE_int hJ.isLen b z)
  rw [← es] at h2
  have zero : ∀ ϑ : ℝ, (∃ f : ℂ → ℝ, HarmonicOnNhd f {w | |w.im| < π * (row α J).c} ∧
      ∀ᵐ q : ℝ × ℝ, |q.2| < π * (row α J).c → VC μ ((ϑ + q.2 : ℝ) : Circ) q.1 = f (pt q.1 q.2)) →
      ∀ y, |y| < π * (row α J).c → lineM (mC μ) ((ϑ + y : ℝ) : Circ) = 0 := by
    rintro ϑ ⟨f, hf, he⟩ y hy
    obtain ⟨k1, k2⟩ := strip_single μ hc hcπ (kink_of_harm hc hf) (integrable_zero _ _ _)
      (Eventually.of_forall fun _ => le_rfl) he
    rcases eq_or_ne y 0 with rfl | h
    · rw [add_zero, k1]; unfold Plane.dens; simp
    · exact k2 y hy h
  refine fun y hy => ⟨zero _ ⟨fun w => 1/2 * (Real.log ‖Complex.sinh (wL (w.re, π + w.im) / 2)‖ + I w.re w.im) -
      GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) w.re w.im + c, fun w hw => ?_, ?_⟩ y hy,
    zero _ ⟨fun w => 1/2 * (Real.log ‖Complex.sinh (wL (w.re, π + w.im) / 2)‖ - I w.re w.im) -
      GP ((row α J).u + (row α J).v : ℕ) (WE α J b z) w.re w.im + c, fun w hw => ?_, ?_⟩ y hy⟩
  · exact ((((h1 w hw).add (hI.harm w hw)).const_smul (c := (1/2 : ℝ))).sub (h2 w hw)).add (harmonicAt_const c)
  · filter_upwards [hV] with q h h'
    rw [show π - π*α + q.2 = π + (q.2 - π*α) by ring, (h h').1, pt_re, pt_im]
  · exact ((((h1 w hw).sub (hI.harm w hw)).const_smul (c := (1/2 : ℝ))).sub (h2 w hw)).add (harmonicAt_const c)
  · filter_upwards [hV] with q h h'
    rw [show π + π*α + q.2 = π + (q.2 + π*α) by ring, (h h').2, pt_re, pt_im]

end Last

#print axioms last_kink
#print axioms last_G
#print axioms terminal_lap
#print axioms pi_lap
#print axioms Mid.smul

end XXZ.AnnalsGibbs.TBA.Original
