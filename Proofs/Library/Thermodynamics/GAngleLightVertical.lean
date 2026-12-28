import XXZ.PhaseFourGAngleLightSecond
import XXZ.PhaseFourGAngleLightSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! Step 70, step70_fusion.md §7.1.
Use the second derivative estimate to compare secants to vertical
derivatives and to obtain uniformity in the horizontal coordinate.
The secants may be taken along a dense set of regular angles. -/
noncomputable section
open Real Set Metric Filter
open scoped Topology
namespace XXZ.Step70.Angles.Potential

variable {n : ℕ} {x y : ℝ} {z : ℂ} {r K : ℝ} {f : ℂ → ℂ}

def verticalRate (n : ℕ) (f : ℂ → ℂ) (z : ℂ) := -(logDeriv f z).im/(2*n)

def sectionLog (f : ℂ → ℂ) (n : ℕ) (x y : ℝ) :=
  log ‖f (x+y*Complex.I)‖/(2*n)

theorem section_derivative (h : LogBound n K f ((x:ℂ)+y*Complex.I)) :
    HasDerivAt (sectionLog f n x) (verticalRate n f (x+y*Complex.I)) y := by
  let w (t : ℂ) := (x:ℂ)+t*Complex.I
  let F (t : ℂ) := f t/f (w y)
  have hw : HasDerivAt w Complex.I (y:ℂ) := by
    simpa [w] using (((hasDerivAt_id' (y:ℂ)).mul_const Complex.I).const_add (x:ℂ))
  have hs : F (w y) ∈ Complex.slitPlane := by
    have hn : f (w y) ≠ 0 := h.ne
    simp [F,hn]
  have hd : HasDerivAt F (logDeriv f (w y)) (w y) :=
    h.analytic.differentiableAt.hasDerivAt.div_const _
  have he := (hd.clog hs)
  rw [show F (w y) = 1 from div_self h.ne,div_one] at he
  have ht := ((((he.comp _ hw).real_of_complex).add_const (log ‖f (w y)‖)).div_const
    (2*(n:ℝ)))
  rw [Complex.mul_I_re] at ht
  refine ht.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun t : ℝ => f (w t)) y :=
    h.analytic.continuousAt.comp (f:=fun t : ℝ => w t) hw.comp_ofReal.continuousAt
  filter_upwards [hc.eventually_ne h.ne] with u hu
  change log ‖f (w u)‖ / _ = ((Complex.log (F (w u))).re+log ‖f (w y)‖) / _
  rw [Complex.log_re,show F (w u) = f (w u)/f (w y) from rfl,norm_div,
    log_div (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr h.ne),sub_add_cancel]

theorem rate_oscillation (hn : 0 < n) (hr : 0 < r)
    (hb : ∀ w ∈ ball z r, LogBound n K f w) {w : ℂ} (hw : w ∈ ball z (r/2)) :
    |verticalRate n f w - verticalRate n f z| ≤
      4*(exp (2*K)+1)/(r/2)^2 * dist w z := by
  let B := 8*(exp (2*K)+1)/(r/2)^2
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h0 (v : ℂ) (hv : v ∈ ball z (r/2)) :
      ∀ u ∈ ball v (r/2), LogBound n K f u := by
    intro u hu
    exact hb u (mem_ball.mpr (by linarith [dist_triangle u v z,mem_ball.mp hv,mem_ball.mp hu]))
  have h1 (v : ℂ) (hv : v ∈ ball z (r/2)) : ‖deriv (logDeriv f) v‖ ≤ B*n :=
    (div_le_iff₀ hn').mp (logDeriv_second hn (half_pos hr) (h0 v hv))
  have h2 := (convex_ball z (r/2)).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (h0 v hv v (mem_ball_self (half_pos hr))).differentiable)
    h1 (mem_ball_self (half_pos hr)) hw
  have h3 := (Complex.abs_im_le_norm _).trans h2
  rw [Complex.sub_im] at h3
  rw [verticalRate,verticalRate,←sub_div,abs_div,neg_sub_neg,abs_sub_comm,
    abs_of_pos (by positivity : 0 < 2*(n:ℝ)),div_le_iff₀ (by positivity : 0 < 2*(n:ℝ)),
    dist_eq_norm]
  exact h3.trans_eq (by unfold B; ring)

theorem rate_uniform_radius (K : ℝ) (hr : 0 < r) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {f : ℂ → ℂ} {z : ℂ}, 0 < n →
      (∀ w ∈ ball z r, LogBound n K f w) → ∀ w ∈ ball z δ,
        LogBound n K f w ∧ |verticalRate n f w-verticalRate n f z| < ε := by
  let B := 4*(exp (2*K)+1)/(r/2)^2
  have hB : 0 < B := by unfold B;positivity
  refine ⟨min (r/2) (ε/B),lt_min (half_pos hr) (div_pos he hB),?_⟩
  intro n f z hn hb w hw
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (mem_ball.mp hw)
  exact ⟨hb w (mem_ball.mpr (h1.trans (half_lt_self hr))),
    (rate_oscillation hn hr hb (mem_ball.mpr h1)).trans_lt ((lt_div_iff₀' hB).mp h2)⟩

def Secants (F : ℕ → ℂ → ℂ) (u : ℕ → ℝ) (x D : ℝ) : Prop :=
  ∃ A : ℝ → ℝ, HasDerivAt A D 0 ∧ ∀ δ : ℝ, 0 < δ → ∃ y : ℝ, 0 < y ∧ y < δ ∧
    Tendsto (fun n => sectionLog (F n) n x (u n+y)) atTop (𝓝 (A y)) ∧
    Tendsto (fun n => sectionLog (F n) n x (u n-y)) atTop (𝓝 (A (-y)))

variable {F : ℕ → ℂ → ℂ} {u : ℕ → ℝ} {D : ℝ}

theorem vertical_tendsto (hr : 0 < r) (hu : Tendsto u atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, ∀ z ∈ ball (x:ℂ) r, LogBound n K (F n) z)
    (hs : Secants F u x D) :
    Tendsto (fun n => verticalRate n (F n) x) atTop (𝓝 D) := by
  obtain ⟨A,hd,hp⟩ := hs
  refine moving_slope (F:=fun n => sectionLog (F n) n x) hd hu ?_ hp
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := rate_uniform_radius K hr hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with n hn hp' y hy
  obtain ⟨h1,h2⟩ := h hp' hn ((x:ℂ)+y*Complex.I) (by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    exact hy)
  have he := section_derivative h1
  exact ⟨he.differentiableAt,by rw [he.deriv];exact h2⟩

theorem vertical_uniform {S : Set ℝ} (hc : IsCompact S) (hr : 0 < r)
    (hu : Tendsto u atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, ∀ x ∈ S, ∀ z ∈ ball (x:ℂ) r, LogBound n K (F n) z)
    {g : ℝ → ℝ} (hg : ∀ x ∈ S, ContinuousAt g x)
    (hs : ∀ x ∈ S, ∀ δ : ℝ, 0 < δ → ∃ y ∈ ball x δ, Secants F u y (g y)) :
    TendstoUniformlyOn (fun n (x:ℝ) => verticalRate n (F n) x) g atTop S := by
  refine compact_convergence hc hg ?_ ?_
  · intro x hx ε hε
    obtain ⟨δ,hδ,h⟩ := rate_uniform_radius K hr hε
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hb,eventually_gt_atTop 0] with n hn hp y hy
    rw [Real.dist_eq]
    exact (h hp (hn x hx) y (by
      rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,←dist_eq_norm]
      exact hy)).2
  intro x hx δ hδ
  obtain ⟨y,hy,hsec⟩ := hs x hx _ (lt_min hδ (half_pos hr))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (mem_ball.mp hy)
  refine ⟨y,h1,vertical_tendsto (K:=K) (half_pos hr) hu ?_ hsec⟩
  filter_upwards [hb] with n hn z hz
  have he : dist (y:ℂ) (x:ℂ) < r/2 := by
    rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,←dist_eq_norm]
    exact h2
  exact hn x hx z (mem_ball.mpr (by linarith [mem_ball.mp hz,dist_triangle z (y:ℂ) (x:ℂ)]))

end XXZ.Step70.Angles.Potential
end
