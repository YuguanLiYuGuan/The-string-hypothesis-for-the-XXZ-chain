import XXZ.FcRealization
import XXZ.FcPermuteAnalytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Step 60, literature §4.3. Remove all vertex denominators before
continuing the matrices. Real quadratic spectral curves allow an
arbitrary complex target at the imaginary anisotropy and take positive
real values near the real basepoint 1. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Fusion
open Step37

variable {z : ℂ} {a b c : ℂ → ℂ} {L : ℕ}

private theorem gates_analytic (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z)
    (hc : AnalyticAt ℂ c z) (l : List (Fin L)) (s r : Conf L) :
    AnalyticAt ℂ (fun t => (l.map (gate (a t) (b t) (c t))).prod s r) z := by
  induction l generalizing s with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    exact analyticAt_const
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,Matrix.mul_apply]
    refine Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.mul ?_ (ih j)
    simp only [gate,Matrix.of_apply]
    by_cases h : s = j
    · simp only [ite_eq_left h]
      by_cases h' : i.castSucc ∈ j ↔ i.succ ∈ j
      · simp only [ite_eq_left h']; exact ha
      · simp only [ite_eq_right h']; exact hc
    · simp only [ite_eq_right h]
      by_cases h' : s = bondFlip i j
      · simp only [ite_eq_left h']; exact hb
      · simp only [ite_eq_right h']; exact analyticAt_const

private theorem double_analytic (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z)
    (hc : AnalyticAt ℂ c z) (s r : Conf L) :
    AnalyticAt ℂ (fun t => doubleRow (a t) (b t) (c t) s r) z := by
  have hr (i j : Conf L) : AnalyticAt ℂ (fun t => row (a t) (b t) (c t) i j) z := by
    simpa only [List.map_ofFn,Function.comp_id,Step37.row] using
      gates_analytic ha hb hc (List.ofFn (id : Fin L → Fin L)) i j
  simp only [doubleRow,Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.analyticAt_fun_sum _ fun j _ => (hr s j).mul (hr r j)

theorem raw_analytic (n : ℕ) {u : ℂ → ℂ} {z : ℂ} (hu : AnalyticAt ℂ u z) :
    AnalyticAt ℂ (fun t : ℂ =>
      (Step37.transfer (Complex.sinh (u t+t)) (Complex.sinh (u t)) (Complex.sinh t) :
        Step37.FcMat n)) z := by
  apply Bethe.matrix_analyticAt_of_entries
  intro i j
  have h := double_analytic (L := 2*n) (Complex.analyticAt_sinh.comp (hu.add analyticAt_id))
    (Complex.analyticAt_sinh.comp hu) (show AnalyticAt ℂ Complex.sinh z from Complex.analyticAt_sinh)
  exact (h (lift i) (lift j)).add (h (insert 0 (lift i)) (insert 0 (lift j)))

theorem exists_spectral_curve (η target : ℂ) (hη : η.re = 0) (hn : Complex.sinh η ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u Set.univ ∧ u η = target ∧
      ∀ᶠ x : ℝ in 𝓝 1, ∃ r : Step37.FcParameter, u x = (r.val : ℂ) := by
  have hi : η.im ≠ 0 := by
    intro h
    have h0 : η = 0 := Complex.ext hη h
    exact hn (by simp [h0])
  let b : ℝ := target.im / η.im
  let A : ℝ := (1-target.re-b)/(1+η.im^2)
  let u := fun t : ℂ => (target.re : ℂ) + (b : ℂ)*t + (A : ℂ)*(t^2 + (η.im : ℂ)^2)
  refine ⟨u, ?_, ?_, ?_⟩
  · intro t _
    exact (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add
      (analyticAt_const.mul ((analyticAt_id.pow 2).add analyticAt_const))
  · have he : η = (η.im : ℂ) * Complex.I := by
      simpa only [hη,Complex.ofReal_zero,zero_add] using η.re_add_im.symm
    have hb : (b : ℂ) * (η.im : ℂ) = target.im := by
      rw [← Complex.ofReal_mul,show b * η.im = target.im from div_mul_cancel₀ _ hi]
    have hq : η^2 + (η.im : ℂ)^2 = 0 := by
      conv_lhs => lhs; rw [he,mul_pow,Complex.I_sq]
      ring
    unfold u
    rw [hq,mul_zero,add_zero,he,← mul_assoc,hb,Complex.re_add_im]
  · let v := fun x : ℝ => target.re + b*x + A*(x^2 + η.im^2)
    have hv : Continuous v := by unfold v; fun_prop
    have h1 : v 1 = 1 := by
      have h : 1 + η.im^2 ≠ 0 := by positivity
      unfold v A
      rw [one_pow, div_mul_cancel₀ _ h]
      ring
    have hp : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < v x :=
      hv.continuousAt.eventually (lt_mem_nhds (show 0 < v 1 by rw [h1]; norm_num))
    filter_upwards [hp] with x hx
    exact ⟨⟨v x,hx⟩,by simp [u,v]⟩

end XXZ.Step60.Fusion
