import AnnalsGibbs.ClaudeTBAShift
import AnnalsGibbs.ClaudeTBAField
import AnnalsGibbs.ClaudeTBAChars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Derivatives of every order of the solutions of the TBA equations (07_thermal.tex, end of Section 4.2;
08_easyplane.tex, end of the proof of Proposition 4.6).  A function is smooth in a class B if it and
all its derivatives lie in B.  The kernel sech and all its derivatives are bounded by multiples of
sech, so a convolution of sech with a bounded (integrable) function has bounded (integrable)
derivatives of every order, and the fillings are smooth functions of the potentials.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff

namespace XXZ.AnnalsGibbs.TBA.Smooth
open Axis (Reg)

/-- f and its first n derivatives lie in B. -/
def Sm (B : (ℝ → ℝ) → Prop) : ℕ → (ℝ → ℝ) → Prop
  | 0, f => B f
  | n+1, f => B f ∧ ∃ f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) ∧ Sm B n f'

/-- Continuous and bounded by a multiple of w. -/
def Dom (w : ℝ → ℝ) (f : ℝ → ℝ) : Prop := Continuous f ∧ ∃ C, ∀ x, |f x| ≤ C * w x

section Class
variable {A B B' : (ℝ → ℝ) → Prop} {f g : ℝ → ℝ} {n : ℕ}

theorem Sm.base (h : Sm B n f) : B f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Sm.pred : ∀ {n : ℕ} {f : ℝ → ℝ}, Sm B (n+1) f → Sm B n f
  | 0, _, h => h.1
  | n+1, _, ⟨h0, f', hf, h⟩ => ⟨h0, f', hf, Sm.pred h⟩

theorem Sm.mono (h : ∀ f, A f → B f) : ∀ {n : ℕ} {f : ℝ → ℝ}, Sm A n f → Sm B n f
  | 0, _, h0 => h _ h0
  | _+1, _, ⟨h0, f', hf, h1⟩ => ⟨h _ h0, f', hf, Sm.mono h h1⟩

theorem Sm.add (h : ∀ f g, B f → B g → B (fun x => f x + g x)) :
    ∀ {n : ℕ} {f g : ℝ → ℝ}, Sm B n f → Sm B n g → Sm B n (fun x => f x + g x)
  | 0, _, _, hf, hg => h _ _ hf hg
  | _+1, _, _, ⟨hf, f', df, hf'⟩, ⟨hg, g', dg, hg'⟩ =>
    ⟨h _ _ hf hg, fun x => f' x + g' x, fun x => (df x).add (dg x), Sm.add h hf' hg'⟩

theorem Sm.smul (h : ∀ (c : ℝ) f, B f → B (fun x => c * f x)) (c : ℝ) :
    ∀ {n : ℕ} {f : ℝ → ℝ}, Sm B n f → Sm B n (fun x => c * f x)
  | 0, _, hf => h _ _ hf
  | _+1, _, ⟨hf, f', df, hf'⟩ => ⟨h _ _ hf, fun x => c * f' x, fun x => (df x).const_mul c, Sm.smul h c hf'⟩

theorem Sm.mul (h : ∀ f g, A f → B g → B' (fun x => f x * g x))
    (h' : ∀ f g, B' f → B' g → B' (fun x => f x + g x)) :
    ∀ {n : ℕ} {f g : ℝ → ℝ}, Sm A n f → Sm B n g → Sm B' n (fun x => f x * g x)
  | 0, _, _, hf, hg => h _ _ hf hg
  | n+1, f, g, hf, hg => by
    obtain ⟨f0, f', df, hf'⟩ := hf
    obtain ⟨g0, g', dg, hg'⟩ := hg
    have hf1 : Sm A n f := Sm.pred ⟨f0, f', df, hf'⟩
    have hg1 : Sm B n g := Sm.pred ⟨g0, g', dg, hg'⟩
    exact ⟨h _ _ f0 g0, fun x => f' x * g x + f x * g' x, fun x => (df x).mul (dg x),
      Sm.add h' (Sm.mul h h' hf' hg1) (Sm.mul h h' hf1 hg')⟩

/-- Smoothness in the usual form. -/
theorem Sm.iter (hB : ∀ f, B f → Continuous f) (h : ∀ n, Sm B n f) :
    ContDiff ℝ ∞ f ∧ ∀ k, B (iteratedDeriv k f) := by
  have key : ∀ (n : ℕ) (f : ℝ → ℝ), Sm B n f → ContDiff ℝ n f ∧ B (iteratedDeriv n f) := by
    intro n
    induction n with
    | zero => exact fun f hf => ⟨contDiff_zero.2 (hB _ hf), by rw [iteratedDeriv_zero]; exact hf⟩
    | succ n ih =>
      rintro f ⟨_, f', df, hf'⟩
      have e : deriv f = f' := funext fun x => (df x).deriv
      obtain ⟨h1, h2⟩ := ih f' hf'
      refine ⟨?_, by rw [iteratedDeriv_succ', e]; exact h2⟩
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      exact ⟨fun x => (df x).differentiableAt, by simp, by rw [e]; exact h1⟩
  exact ⟨contDiff_infty.2 fun n => (key n f (h n)).1, fun k => (key k f (h k)).2⟩

end Class

section Dom
variable {w : ℝ → ℝ}

theorem Dom.add {f g : ℝ → ℝ} (hf : Dom w f) (hg : Dom w g) : Dom w (fun x => f x + g x) := by
  obtain ⟨c1, C, hC⟩ := hf
  obtain ⟨c2, D, hD⟩ := hg
  exact ⟨c1.add c2, C + D, fun x => (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hC x) (hD x))⟩

theorem Dom.smul (c : ℝ) {f : ℝ → ℝ} (hf : Dom w f) : Dom w (fun x => c * f x) := by
  obtain ⟨c1, C, hC⟩ := hf
  exact ⟨continuous_const.mul c1, |c| * C, fun x => by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩

/-- Bounded times dominated by w. -/
theorem Dom.mul (hw : ∀ x, 0 ≤ w x) {f g : ℝ → ℝ} (hf : Dom (fun _ => 1) f) (hg : Dom w g) :
    Dom w (fun x => f x * g x) := by
  obtain ⟨c1, C, hC⟩ := hf
  obtain ⟨c2, D, hD⟩ := hg
  refine ⟨c1.mul c2, C * D, fun x => ?_⟩
  rw [abs_mul, mul_assoc]
  have h1 := hC x
  rw [mul_one] at h1
  exact mul_le_mul h1 (hD x) (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem dom_one {f : ℝ → ℝ} : Dom (fun _ => 1) f ↔ Continuous f ∧ ∃ C, ∀ x, |f x| ≤ C := by
  simp [Dom]

theorem reg_iff {f : ℝ → ℝ} : Reg volume f ↔ Dom (fun _ => 1) f ∧ Integrable f :=
  ⟨fun h => ⟨dom_one.2 ⟨h.cont, h.bdd⟩, h.int⟩, fun h => ⟨h.1.1, h.2, (dom_one.1 h.1).2⟩⟩

/-- Bounded times integrable. -/
theorem reg_mul {f g : ℝ → ℝ} (hf : Dom (fun _ => 1) f) (hg : Reg volume g) : Reg volume (fun x => f x * g x) := by
  have h := reg_iff.1 hg
  refine reg_iff.2 ⟨Dom.mul (fun _ => zero_le_one) hf h.1, ?_⟩
  obtain ⟨c1, C, hC⟩ := dom_one.1 hf
  exact h.2.bdd_mul c1.aestronglyMeasurable (Eventually.of_forall hC)

end Dom

/-- Functions with bounded derivatives of every order. -/
abbrev SB (f : ℝ → ℝ) : Prop := ∀ n, Sm (Dom fun _ => 1) n f

/-- Functions with bounded integrable derivatives of every order. -/
abbrev SI (f : ℝ → ℝ) : Prop := ∀ n, Sm (Reg volume) n f

section Closure
variable {f g : ℝ → ℝ}

theorem SB.add (hf : SB f) (hg : SB g) : SB (fun x => f x + g x) := fun n => Sm.add (fun _ _ => Dom.add) (hf n) (hg n)
theorem SB.smul (c : ℝ) (hf : SB f) : SB (fun x => c * f x) := fun n => Sm.smul (fun c _ => Dom.smul c) c (hf n)
theorem SB.mul (hf : SB f) (hg : SB g) : SB (fun x => f x * g x) :=
  fun n => Sm.mul (fun _ _ => Dom.mul fun _ => zero_le_one) (fun _ _ => Dom.add) (hf n) (hg n)
theorem SI.add (hf : SI f) (hg : SI g) : SI (fun x => f x + g x) := fun n => Sm.add (fun _ _ => Axis.Reg.add) (hf n) (hg n)
theorem reg_smul (c : ℝ) (f : ℝ → ℝ) (h : Reg volume f) : Reg volume (fun x => c * f x) := h.smul c
theorem SI.smul (c : ℝ) (hf : SI f) : SI (fun x => c * f x) := fun n => Sm.smul reg_smul c (hf n)
theorem SB.mulI (hf : SB f) (hg : SI g) : SI (fun x => f x * g x) :=
  fun n => Sm.mul (fun _ _ => reg_mul) (fun _ _ => Axis.Reg.add) (hf n) (hg n)
theorem SI.toB (hf : SI f) : SB f := fun n => Sm.mono (fun _ h => (reg_iff.1 h).1) (hf n)

theorem sb_const (c : ℝ) : SB fun _ => c := by
  intro n
  induction n generalizing c with
  | zero => exact dom_one.2 ⟨continuous_const, |c|, fun _ => le_rfl⟩
  | succ n ih => exact ⟨dom_one.2 ⟨continuous_const, |c|, fun _ => le_rfl⟩, fun _ => 0, fun x => hasDerivAt_const x c, ih 0⟩

/-- Autonomous equations: if u' = P(u) l' with u bounded and P preserving the class, u is smooth. -/
theorem SB.of_ode {u l' : ℝ → ℝ} {P : (ℝ → ℝ) → ℝ → ℝ} (hu : Dom (fun _ => 1) u)
    (hP : ∀ n, Sm (Dom fun _ => 1) n u → Sm (Dom fun _ => 1) n (P u))
    (hl' : SB l') (hd : ∀ x, HasDerivAt u (P u x * l' x) x) : SB u := by
  intro n
  induction n with
  | zero => exact hu
  | succ n ih =>
    exact ⟨hu, _, hd, Sm.mul (fun _ _ => Dom.mul fun _ => zero_le_one) (fun _ _ => Dom.add) (hP n ih) (hl' n)⟩

end Closure

section Kernel
variable {c : ℝ}

/-- sech(cx). -/
def sech (c x : ℝ) : ℝ := (Real.cosh (c * x))⁻¹

/-- tanh(cx). -/
def tnh (c x : ℝ) : ℝ := Real.sinh (c * x) * sech c x

theorem sech_pos (c x : ℝ) : 0 < sech c x := inv_pos.2 (Real.cosh_pos _)

theorem hasDerivAt_sech (c x : ℝ) : HasDerivAt (sech c) (-c * tnh c x * sech c x) x := by
  have h1 : HasDerivAt (fun x => c * x) (c * 1) x := (hasDerivAt_id x).const_mul c
  have h := (h1.cosh).inv (Real.cosh_pos (c * x)).ne'
  refine h.congr_deriv ?_
  unfold tnh sech
  field_simp

theorem hasDerivAt_tnh (c x : ℝ) : HasDerivAt (tnh c) ((1 - tnh c x * tnh c x) * c) x := by
  have h1 : HasDerivAt (fun x => c * x) (c * 1) x := (hasDerivAt_id x).const_mul c
  have h := h1.sinh.mul (hasDerivAt_sech c x)
  refine h.congr_deriv ?_
  have h2 : Real.cosh (c * x) * sech c x = 1 := mul_inv_cancel₀ (Real.cosh_pos _).ne'
  unfold tnh
  linear_combination c * h2

theorem abs_tnh_le (c x : ℝ) : |tnh c x| ≤ 1 := by
  unfold tnh sech
  rw [abs_mul, abs_inv, abs_of_pos (Real.cosh_pos _), ← div_eq_mul_inv, div_le_one (Real.cosh_pos _), abs_le]
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor <;> linarith [Real.exp_pos (c*x), Real.exp_pos (-(c*x))]

theorem continuous_sech (c : ℝ) : Continuous (sech c) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_sech c x).continuousAt

theorem tnh_sb (c : ℝ) : SB (tnh c) := by
  refine SB.of_ode (P := fun u x => 1 - u x * u x) (l' := fun _ => c) ?_ (fun n hu => ?_) (sb_const c)
    (hasDerivAt_tnh c)
  · exact dom_one.2 ⟨continuous_iff_continuousAt.2 fun x => (hasDerivAt_tnh c x).continuousAt, 1, abs_tnh_le c⟩
  · have h1 := Sm.mul (fun _ _ => Dom.mul fun _ => zero_le_one) (fun _ _ => Dom.add) hu hu
    have h2 := Sm.add (fun _ _ => Dom.add) (sb_const 1 n) (Sm.smul (fun c _ => Dom.smul c) (-1) h1)
    convert h2 using 2 with x
    ring

/-- Every derivative of sech is bounded by a multiple of sech. -/
theorem sech_sm (c : ℝ) : ∀ n, Sm (Dom (sech c)) n (sech c) := by
  have h0 : Dom (sech c) (sech c) := ⟨continuous_sech c, 1, fun x => by rw [abs_of_pos (sech_pos c x), one_mul]⟩
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact ⟨h0, _, hasDerivAt_sech c, Sm.mul (fun _ _ => Dom.mul fun x => (sech_pos c x).le) (fun _ _ => Dom.add)
      (SB.smul (-c) (tnh_sb c) n) ih⟩

theorem integrable_sech (hc : 0 < c) : Integrable (sech c) := by
  have h := (integrable_sLine (t := π / (2*c)) (by positivity)).const_mul (4 * (π / (2*c)))
  refine h.congr (Eventually.of_forall fun x => ?_)
  unfold sLine sech
  have e : π / (2 * (π / (2 * c))) * x = c * x := by field_simp
  simp only [e]
  field_simp

/-- (k * F)(x). -/
def cv (k F : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, k (x - y) * F y

/-- The local bound for the integrand. -/
theorem local_bound (hc : 0 < c) {k F : ℝ → ℝ} {C M : ℝ} (hk : ∀ x, |k x| ≤ C * sech c x) (hF : ∀ x, |F x| ≤ M)
    (x₀ : ℝ) {x : ℝ} (hx : x ∈ ball x₀ 1) (y : ℝ) :
    ‖k (x - y) * F y‖ ≤ |C| * M * Real.exp (c * (|x₀| + 1)) * sech c y := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF 0)
  have h1 : |x| ≤ |x₀| + 1 := by
    have := abs_sub_abs_le_abs_sub x x₀
    rw [mem_ball, Real.dist_eq] at hx
    linarith
  have h2 : sech c (x - y) ≤ Real.exp (c * (|x₀| + 1)) * sech c y :=
    (sech_shift hc x y).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by gcongr)) (sech_pos c y).le)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |k (x - y)| * |F y| ≤ (|C| * sech c (x - y)) * M := by
        gcongr
        · exact mul_nonneg (abs_nonneg C) (sech_pos c _).le
        · exact (hk _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sech_pos c _).le)
        · exact hF y
    _ ≤ (|C| * (Real.exp (c * (|x₀| + 1)) * sech c y)) * M := by gcongr
    _ = _ := by ring

theorem cv_meas {k F : ℝ → ℝ} (hk : Continuous k) (hF : Measurable F) (x : ℝ) :
    AEStronglyMeasurable (fun y => k (x - y) * F y) volume :=
  ((hk.comp (continuous_const.sub continuous_id)).measurable.mul hF).aestronglyMeasurable

/-- The convolution of a kernel dominated by sech with a bounded function. -/
theorem cv_dom (hc : 0 < c) {k F : ℝ → ℝ} (hk : Dom (sech c) k) (hF : BM F) : Dom (fun _ => 1) (cv k F) := by
  obtain ⟨hk0, C, hC⟩ := hk
  obtain ⟨M, hM⟩ := hF.bdd
  refine dom_one.2 ⟨continuous_iff_continuousAt.2 fun x₀ => ?_, |C| * M * ∫ y, sech c y, fun x => ?_⟩
  · exact continuousAt_of_dominated (bound := fun y => |C| * M * Real.exp (c * (|x₀| + 1)) * sech c y)
      (Eventually.of_forall fun x => cv_meas hk0 hF.meas x)
      (by filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
          exact Eventually.of_forall fun y => local_bound hc hC hM x₀ hx y)
      ((integrable_sech hc).const_mul _)
      (Eventually.of_forall fun y => ((hk0.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousAt)
  · have hi : Integrable (fun y => |C| * M * sech c (x - y)) :=
      ((integrable_sech hc).comp_sub_left x).const_mul _
    have h1 : ‖cv k F x‖ ≤ ∫ y, |C| * M * sech c (x - y) := by
      refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |k (x - y)| * |F y| ≤ (|C| * sech c (x - y)) * M := by
            gcongr
            · exact mul_nonneg (abs_nonneg C) (sech_pos c _).le
            · exact (hC _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sech_pos c _).le)
            · exact hM y
        _ = _ := by ring
    rw [integral_const_mul, integral_sub_left_eq_self (sech c) volume x] at h1
    exact h1

/-- Differentiation under the integral. -/
theorem cv_deriv (hc : 0 < c) {k k' F : ℝ → ℝ} (hk : Dom (sech c) k) (hk' : Dom (sech c) k')
    (hd : ∀ x, HasDerivAt k (k' x) x) (hF : BM F) (x₀ : ℝ) : HasDerivAt (cv k F) (cv k' F x₀) x₀ := by
  obtain ⟨hk0, C, hC⟩ := hk
  obtain ⟨hk1, C', hC'⟩ := hk'
  obtain ⟨M, hM⟩ := hF.bdd
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x₀)
    (F := fun x y => k (x - y) * F y) (F' := fun x y => k' (x - y) * F y)
    (bound := fun y => |C'| * M * Real.exp (c * (|x₀| + 1)) * sech c y) (ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => cv_meas hk0 hF.meas x) ?_ (cv_meas hk1 hF.meas x₀) ?_
    ((integrable_sech hc).const_mul _) ?_).2
  · exact ((integrable_sech hc).const_mul (|C| * M * Real.exp (c * (|x₀| + 1)))).mono' (cv_meas hk0 hF.meas x₀)
      (Eventually.of_forall fun y => local_bound hc hC hM x₀ (mem_ball_self one_pos) y)
  · exact Eventually.of_forall fun y x hx => local_bound hc hC' hM x₀ hx y
  · refine Eventually.of_forall fun y x _ => ?_
    have h1 := (hd (x - y)).comp_sub_const x y
    exact h1.mul_const _

/-- Smoothness of a convolution. -/
theorem sm_conv {B : (ℝ → ℝ) → Prop} (hc : 0 < c) {F : ℝ → ℝ} (hF : BM F)
    (hB : ∀ k, Dom (sech c) k → B (cv k F)) :
    ∀ {n : ℕ} {k : ℝ → ℝ}, Sm (Dom (sech c)) n k → Sm B n (cv k F)
  | 0, _, h => hB _ h
  | _+1, _, ⟨h0, k', hd, h1⟩ => ⟨hB _ h0, cv k' F, cv_deriv hc h0 h1.base hd hF, sm_conv hc hF hB h1⟩

theorem cv_reg (hc : 0 < c) {k F : ℝ → ℝ} (hk : Dom (sech c) k) (hF : Reg volume F) : Reg volume (cv k F) := by
  refine reg_iff.2 ⟨cv_dom hc hk hF.bm, ?_⟩
  obtain ⟨hk0, C, hC⟩ := hk
  have hi : Integrable k := ((integrable_sech hc).const_mul C).mono' hk0.aestronglyMeasurable (Eventually.of_forall hC)
  refine (Axis.Reg.conv hi hF).int.congr (Eventually.of_forall fun x => ?_)
  unfold cv conv convolution
  rw [← integral_sub_left_eq_self (fun y => k (x - y) * F y) volume x]
  simp

theorem sech_conv_sb (hc : 0 < c) {F : ℝ → ℝ} (hF : BM F) : SB (cv (sech c) F) :=
  fun n => sm_conv hc hF (fun _ h => cv_dom hc h hF) (sech_sm c n)

theorem sech_conv_si (hc : 0 < c) {F : ℝ → ℝ} (hF : Reg volume F) : SI (cv (sech c) F) :=
  fun n => sm_conv hc hF.bm (fun _ h => cv_reg hc h hF) (sech_sm c n)

theorem sech_si (hc : 0 < c) : SI (sech c) := fun n => Sm.mono (fun f hf => reg_iff.2 ⟨⟨hf.1, by
    obtain ⟨_, C, hC⟩ := hf
    refine ⟨|C|, fun x => (hC x).trans ?_⟩
    rw [mul_one]
    calc C * sech c x ≤ |C| * 1 := by
          gcongr
          · exact (sech_pos c x).le
          · exact le_abs_self C
          · exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)
      _ = |C| := mul_one _⟩, by
    obtain ⟨h0, C, hC⟩ := hf
    exact ((integrable_sech hc).const_mul C).mono' h0.aestronglyMeasurable (Eventually.of_forall hC)⟩) (sech_sm c n)

end Kernel

/-- The kernel s and its convolutions. -/
theorem sLine_eq (t : ℝ) : sLine t = fun x => 1 / (4*t) * sech (π / (2*t)) x := by
  funext x; unfold sLine sech; ring

theorem sLine_si {t : ℝ} (ht : 0 < t) : SI (sLine t) := by
  rw [sLine_eq]; exact SI.smul _ (sech_si (by positivity))

theorem cv_smul (a : ℝ) (k F : ℝ → ℝ) (x : ℝ) : cv (fun x => a * k x) F x = a * cv k F x := by
  unfold cv; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)

theorem sLine_conv_sb {t : ℝ} (ht : 0 < t) {F : ℝ → ℝ} (hF : BM F) : SB (cv (sLine t) F) := by
  have e : cv (sLine t) F = fun x => 1 / (4*t) * cv (sech (π / (2*t))) F x := by
    funext x; rw [sLine_eq]; exact cv_smul _ _ _ x
  rw [e]; exact SB.smul _ (sech_conv_sb (by positivity) hF)

theorem sLine_conv_si {t : ℝ} (ht : 0 < t) {F : ℝ → ℝ} (hF : Reg volume F) : SI (cv (sLine t) F) := by
  have e : cv (sLine t) F = fun x => 1 / (4*t) * cv (sech (π / (2*t))) F x := by
    funext x; rw [sLine_eq]; exact cv_smul _ _ _ x
  rw [e]; exact SI.smul _ (sech_conv_si (by positivity) hF)

/-- The filling of a potential with bounded derivatives. -/
theorem fill_sb {l : ℝ → ℝ} (hl : SB l) : SB (fun x => fill (l x)) := by
  obtain ⟨_, l', hd, _⟩ := hl 1
  have hl' : SB l' := by
    intro n
    obtain ⟨_, l'', hd', h'⟩ := hl (n+1)
    have e : l' = l'' := funext fun x => (hd x).unique (hd' x)
    rw [e]; exact h'
  refine SB.of_ode (P := fun u x => u x * (1 - u x)) (l' := l') ?_ (fun n hu => ?_) hl' (fun x => ?_)
  · refine dom_one.2 ⟨continuous_fill.comp (hl 0).1, 1, fun x => ?_⟩
    rw [abs_of_pos (fill_pos _)]; exact (fill_lt_one _).le
  · have h1 := Sm.mul (fun _ _ => Dom.mul fun _ => zero_le_one) (fun _ _ => Dom.add) hu hu
    have h2 := Sm.add (fun _ _ => Dom.add) hu (Sm.smul (fun c _ => Dom.smul c) (-1) h1)
    convert h2 using 2 with x
    ring
  · exact (Model.hasDerivAt_fill (l x)).comp x (hd x)

end XXZ.AnnalsGibbs.TBA.Smooth
