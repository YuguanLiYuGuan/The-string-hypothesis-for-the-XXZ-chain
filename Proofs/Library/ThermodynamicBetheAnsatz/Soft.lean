import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
The nonlinearity h(l) = log(1 + exp l) and its derivative q.

On the closed strip |Im l| ≤ π/2 one has Re(1 + exp l) ≥ 1 and
|exp l| ≤ |1 + exp l|, so h is holomorphic with |h'| ≤ 1.  Truncating the
imaginary part to this strip gives a map of the whole plane which does not
increase distances.  The iteration for the infinite table can then be run at
every complex b, and no control of the strip is needed until the last step.
-/

noncomputable section
open Complex Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

/-- h(x) = log(1 + exp x) for real x. -/
def soft (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

/-- q(x) = h'(x) = exp x / (1 + exp x). -/
def fill (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

theorem fill_pos (x : ℝ) : 0 < fill x := by unfold fill; positivity

theorem fill_lt_one (x : ℝ) : fill x < 1 := by
  unfold fill
  rw [div_lt_one (by positivity)]
  linarith

theorem one_sub_fill (x : ℝ) : 1 - fill x = (1 + Real.exp x)⁻¹ := by
  unfold fill
  field_simp
  ring

theorem soft_pos (x : ℝ) : 0 < soft x := Real.log_pos (by linarith [Real.exp_pos x])

theorem hasDerivAt_soft (x : ℝ) : HasDerivAt soft (fill x) x :=
  ((Real.hasDerivAt_exp x).const_add 1).log (by positivity)

theorem continuous_soft : Continuous soft :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_soft x).continuousAt

theorem continuous_fill : Continuous fill :=
  Real.continuous_exp.div (by fun_prop) fun x => by positivity

theorem soft_mono : StrictMono soft :=
  strictMono_of_deriv_pos fun x => by rw [(hasDerivAt_soft x).deriv]; exact fill_pos x

theorem fill_mono : StrictMono fill := by
  intro x y hxy
  have h := Real.exp_lt_exp.2 hxy
  have hx := one_sub_fill x
  have hy := one_sub_fill y
  have : (1 + Real.exp y)⁻¹ < (1 + Real.exp x)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by linarith)
  linarith

/-- The closed strip on which h does not increase distances. -/
def strip : Set ℂ := {w | |w.im| ≤ π / 2}

theorem convex_strip : Convex ℝ strip := by
  have : strip = Complex.imLm ⁻¹' Icc (-(π/2)) (π/2) := by
    ext w
    simp [strip, abs_le]
  rw [this]
  exact (convex_Icc _ _).linear_preimage _

theorem exp_re_nonneg {w : ℂ} (hw : w ∈ strip) : 0 ≤ (exp w).re := by
  rw [exp_re]
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.1 hw))

theorem one_add_exp_slit {w : ℂ} (hw : w ∈ strip) : 1 + exp w ∈ slitPlane :=
  Or.inl (by simpa using add_pos_of_pos_of_nonneg one_pos (exp_re_nonneg hw))

theorem norm_exp_le {w : ℂ} (hw : w ∈ strip) : ‖exp w‖ ≤ ‖1 + exp w‖ := by
  rw [← abs_norm, ← abs_norm (1 + exp w), ← sq_le_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply]
  have := exp_re_nonneg hw
  simp only [add_re, one_re, add_im, one_im, zero_add]
  nlinarith

/-- The complex continuation of h. -/
def csoft (w : ℂ) : ℂ := log (1 + exp w)

theorem csoft_ofReal (x : ℝ) : csoft x = soft x := by
  unfold csoft soft
  rw [← ofReal_exp, ← ofReal_one, ← ofReal_add, ofReal_log (by positivity)]

theorem hasDerivAt_csoft {w : ℂ} (hw : w ∈ strip) :
    HasDerivAt csoft (exp w / (1 + exp w)) w :=
  ((hasDerivAt_exp w).const_add 1).clog (one_add_exp_slit hw)

theorem csoft_lipschitz {v w : ℂ} (hv : v ∈ strip) (hw : w ∈ strip) :
    ‖csoft w - csoft v‖ ≤ ‖w - v‖ := by
  have h := convex_strip.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun x hx => (hasDerivAt_csoft hx).hasDerivWithinAt)
    (fun x hx => by
      rw [norm_div]
      exact div_le_one_of_le₀ (norm_exp_le hx) (norm_nonneg _)) hv hw
  simpa using h

/-- Truncation of the imaginary part to the strip. -/
def trunc (w : ℂ) : ℂ := ⟨w.re, max (-(π/2)) (min w.im (π/2))⟩

theorem trunc_mem (w : ℂ) : trunc w ∈ strip := by
  have := Real.pi_pos
  change |max (-(π/2)) (min w.im (π/2))| ≤ π / 2
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem trunc_of_mem {w : ℂ} (hw : w ∈ strip) : trunc w = w := by
  have h : -(π/2) ≤ w.im ∧ w.im ≤ π/2 := abs_le.1 hw
  exact Complex.ext rfl (by simp [trunc, h.1, h.2])

theorem abs_clamp_sub_le (c d x y : ℝ) :
    |max c (min x d) - max c (min y d)| ≤ |x - y| :=
  (abs_max_sub_max_le_abs' _ _ _).trans (abs_min_sub_min_le_abs' _ _ _)
where
  abs_max_sub_max_le_abs' (a b c : ℝ) : |max c a - max c b| ≤ |a - b| := by
    rw [max_comm c a, max_comm c b]; exact abs_max_sub_max_le_abs a b c
  abs_min_sub_min_le_abs' (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
    have h := abs_min_sub_min_le_max a c b c
    simpa using h

theorem trunc_lipschitz (v w : ℂ) : ‖trunc w - trunc v‖ ≤ ‖w - v‖ := by
  rw [← abs_norm, ← abs_norm (w - v), ← sq_le_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply]
  have h := sq_le_sq.2 (abs_clamp_sub_le (-(π/2)) (π/2) w.im v.im)
  simp only [trunc, sub_re, sub_im]
  nlinarith

/-- The extension of h used in the iteration. -/
def tsoft (w : ℂ) : ℂ := csoft (trunc w)

theorem tsoft_lipschitz (v w : ℂ) : ‖tsoft w - tsoft v‖ ≤ ‖w - v‖ :=
  (csoft_lipschitz (trunc_mem v) (trunc_mem w)).trans (trunc_lipschitz v w)

theorem continuous_tsoft : Continuous tsoft :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun v w => by
    simpa [dist_eq_norm] using tsoft_lipschitz w v).continuous

theorem tsoft_of_mem {w : ℂ} (hw : w ∈ strip) : tsoft w = csoft w := by
  rw [tsoft, trunc_of_mem hw]

theorem ofReal_mem_strip (x : ℝ) : (x:ℂ) ∈ strip := by
  simp only [strip, mem_ofPred_eq, ofReal_im, abs_zero]
  positivity

theorem tsoft_ofReal (x : ℝ) : tsoft x = soft x := by
  rw [tsoft_of_mem (ofReal_mem_strip x), csoft_ofReal]

theorem hasDerivAt_tsoft {w : ℂ} (hw : |w.im| < π / 2) :
    HasDerivAt tsoft (exp w / (1 + exp w)) w := by
  refine (hasDerivAt_csoft (w := w) hw.le).congr_of_eventuallyEq ?_
  have ho : IsOpen {v : ℂ | |v.im| < π / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [ho.mem_nhds hw] with v hv
  exact tsoft_of_mem (le_of_lt hv)

theorem soft_lipschitz (x y : ℝ) : |soft x - soft y| ≤ |x - y| := by
  have h := tsoft_lipschitz (y:ℂ) x
  rw [tsoft_ofReal, tsoft_ofReal, ← ofReal_sub, ← ofReal_sub, norm_real, norm_real] at h
  exact h

theorem soft_sub_le_max (x y : ℝ) : soft x - soft y ≤ max (x - y) 0 := by
  rcases le_total x y with h | h
  · exact (sub_nonpos.2 (soft_mono.monotone h)).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    have := soft_lipschitz x y
    rw [abs_of_nonneg (sub_nonneg.2 (soft_mono.monotone h)), abs_of_nonneg (sub_nonneg.2 h)] at this
    exact this

#print axioms csoft_lipschitz
#print axioms tsoft_lipschitz
#print axioms hasDerivAt_tsoft
#print axioms soft_lipschitz
end XXZ.AnnalsGibbs.TBA
end
