import CurvatureRay
import Mathlib.Analysis.Analytic.Order

/-! Restrict the analytic germ to a ray and divide by the real positive
radial power. Passing to the limit compares its first nonzero term on
that ray with the value on the projected ray. -/
noncomputable section
open Filter Set
open scoped Real Topology
namespace XXZ.AnnalsGibbs.Original
namespace Curvature

variable {z : ℝ} {f g : ℂ → ℂ} {n : ℕ}

theorem ray_tendsto (z : ℝ) (a : ℂ) :
    Tendsto (fun t : ℝ => (z : ℂ) + t * a) (𝓝[>] 0) (𝓝 (z : ℂ)) := by
  have h : Continuous fun t : ℝ => (z : ℂ) + t * a := by fun_prop
  simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

theorem nonzero_germ
    (h : ∀ᶠ w in 𝓝 (z : ℂ), w.im ≠ 0 → (f w).re < (f w.re).re) :
    ¬ ∀ᶠ w in 𝓝 (z : ℂ), f w = 0 := by
  intro hf
  have h0 := hf.self_of_nhds
  obtain ⟨t,ht,he,hd⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((ray_tendsto z Complex.I).eventually (hf.and h))).exists
  have hn : 0 < t := ht
  have hh := hd (by simp [hn.ne'])
  simp [he,h0] at hh

theorem projected_leading_term (hg : ContinuousAt g (z : ℂ))
    (he : ∀ᶠ w in 𝓝 (z : ℂ), f w = (w - z) ^ n * g w)
    (h : ∀ᶠ w in 𝓝 (z : ℂ), w.im ≠ 0 → (f w).re < (f w.re).re)
    (a : ℂ) :
    (a ^ n * g z).re ≤ ((a.re : ℂ) ^ n * g z).re := by
  by_cases hi : a.im = 0
  · rw [show (a.re : ℂ) = a from Complex.ext rfl hi.symm]
  have ht (u : ℂ) :
      Tendsto (fun t : ℝ => (u ^ n * g ((z : ℂ) + t * u)).re)
        (𝓝[>] 0) (𝓝 (u ^ n * g z).re) :=
    (Complex.continuous_re.tendsto _).comp
      (tendsto_const_nhds.mul (hg.tendsto.comp (ray_tendsto z u)))
  apply le_of_tendsto_of_tendsto (ht a) (ht (a.re : ℂ))
  filter_upwards [self_mem_nhdsWithin,(ray_tendsto z a).eventually (he.and h),
    (ray_tendsto z a.re).eventually he] with t ht he1 he2
  have hp : 0 < t := ht
  have hs := he1.2 (by simp [mul_ne_zero hp.ne' hi])
  have hr : (((z : ℂ) + t * a).re : ℂ) = (z : ℂ) + t * (a.re : ℂ) := by
    simp
  rw [hr,he1.1,he2,add_sub_cancel_left,add_sub_cancel_left,mul_pow,mul_pow,
    mul_assoc,mul_assoc ((t : ℂ) ^ n),← Complex.ofReal_pow,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hs
  exact le_of_lt (lt_of_mul_lt_mul_left hs (pow_nonneg hp.le _))

end Curvature

end XXZ.AnnalsGibbs.Original
