import DiskHalf
import LocalDenominator

/-! Each complex point is reached by continuing along a line through
its real projection. Uniform propagation from a real parameter rectangle. -/
noncomputable section
open Metric
namespace XXZ.AnnalsGibbs.Original
open XXZ.StringsIX.TraceLimit

private def chord (v w : ℂ) := (v.re : ℂ) + 16*w*v.im

private theorem chord_le {v w : ℂ} {b r : ℝ}
    (hv : dist v (b:ℂ) < r/34) (hw : ‖w‖ < 2) :
    dist (chord v w) (b:ℂ) < r := by
  rw [dist_eq_norm] at hv ⊢
  have ha : |v.re-b| < r/34 := by
    simpa using (Complex.abs_re_le_norm _).trans_lt hv
  have hi : |v.im| < r/34 := by
    simpa using (Complex.abs_im_le_norm _).trans_lt hv
  rw [chord,add_sub_right_comm,← Complex.ofReal_sub]
  refine (norm_add_le _ _).trans_lt ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num
  nlinarith [abs_nonneg v.im,mul_le_mul_of_nonneg_right hw.le (abs_nonneg v.im)]

private def slice (v : Params) (w : ℂ) : Params := (chord v.1 w,chord v.2 w)

private theorem slice_at (v : Params) : slice v (Complex.I/16) = v := by
  have hh (x : ℂ) : chord x (Complex.I/16) = x := by
    unfold chord
    convert Complex.re_add_im x using 1
    ring
  simp [slice,hh]

theorem pair_propagate {f : Params → ℂ} {b z r B d : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hf : DifferentiableOn ℂ f (ball ((b:ℂ),(z:ℂ)) r))
    (hc : ∀ v ∈ ball ((b:ℂ),(z:ℂ)) r, ‖f v‖ ≤ B * Real.exp d)
    (hr : ∀ w ∈ ball (b,z) r, ‖f (w.1,w.2)‖ ≤ B * Real.exp (-3*d))
    {v : Params} (hv : v ∈ ball ((b:ℂ),(z:ℂ)) (r/34)) :
    ‖f v‖ ≤ B * Real.exp (-2*d) := by
  have hs : Set.MapsTo (slice v) (ball 0 2) (ball ((b:ℂ),(z:ℂ)) r) := by
    rw [mem_ball, Prod.dist_eq,max_lt_iff] at hv
    intro w hw
    simp only [mem_ball, dist_zero_right] at hw
    rw [mem_ball, Prod.dist_eq,max_lt_iff]
    exact ⟨chord_le hv.1 hw,chord_le hv.2 hw⟩
  have hB' := hs (show Complex.I/16 ∈ ball 0 2 by
    rw [mem_ball,dist_zero_right,norm_div,Complex.norm_I]; norm_num)
  rw [slice_at] at hB'
  rcases hB.eq_or_lt with he|he
  · simpa [← he] using hc v hB'
  have hline : Differentiable ℂ (slice v) := by unfold slice chord; fun_prop
  have hq := (hf.comp hline.differentiableOn hs).div_const (B:ℂ)
  have hstep {w : ℂ} {t : ℝ} (h : ‖f (slice v w)‖ ≤ B * Real.exp t) :
      ‖(f ∘ slice v) w / (B:ℂ)‖ ≤ Real.exp t := by
    rw [Function.comp_apply,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,
      div_le_iff₀ he,mul_comm]
    exact h
  have hdisk := half_estimate_line hd hq (fun w hw =>
    hstep (hc _ (hs (show w ∈ ball 0 2 by
      rw [mem_ball,dist_zero_right]; linarith)))) (fun x hx => by
      apply hstep
      let y := (v.1.re + 16*x*v.1.im, v.2.re + 16*x*v.2.im)
      have heq : slice v x = ((y.1:ℂ),(y.2:ℂ)) := by simp [slice,chord,y]
      rw [heq]
      apply hr
      have hxy := hs (show (x:ℂ) ∈ ball 0 2 by
        rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]; linarith)
      rw [heq,mem_ball,Prod.dist_eq] at hxy
      rw [mem_ball,Prod.dist_eq]
      simpa [dist_eq_norm,← Complex.ofReal_sub] using hxy)
  simpa only [Function.comp_apply,slice_at,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos he,div_le_iff₀ he,mul_comm B] using hdisk

#print axioms pair_propagate
end XXZ.AnnalsGibbs.Original
end
