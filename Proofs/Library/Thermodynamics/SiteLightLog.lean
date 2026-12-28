import XXZ.PhaseFourSiteLightGradient
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! For a nonzero holomorphic function all real directional
derivatives of its logarithmic modulus are given by f'/f.
Normalize by 2n, the length of the physical chain. -/
noncomputable section
open Real Filter
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single
variable {f : ℂ → ℂ} {z : ℂ}

theorem directional_log (ha : DifferentiableAt ℂ f z) (hn : f z ≠ 0) :
    Directional (fun y => log ‖f y‖) (logDeriv f) z := by
  intro w
  let h := fun t : ℂ => z+t*w
  let g := fun y : ℂ => f y/f z
  have h₀ : h 0 = z := by simp [h]
  have hw : HasDerivAt h w (0:ℂ) := by
    simpa [h] using (((hasDerivAt_id' (0:ℂ)).mul_const w).const_add z)
  have hs : g (h 0) ∈ Complex.slitPlane := by simp [g,h₀,hn]
  have hd : HasDerivAt g (logDeriv f z) (h 0) := by
    rw [h₀]
    exact ha.hasDerivAt.div_const _
  have he := hd.clog hs
  rw [show g (h 0) = 1 by simp [g,h₀,hn],div_one] at he
  have ht := he.comp (h:=h) 0 hw
  have ht' : HasDerivAt (fun t => Complex.log (g (h t))) (logDeriv f z*w) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]; exact ht
  refine (ht'.real_of_complex.add_const (log ‖f z‖)).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun t : ℝ => f (z+t*w)) 0 :=
    ha.continuousAt.comp_of_eq (by fun_prop) (by simp)
  filter_upwards [hc.eventually_ne (show f (z+((0:ℝ):ℂ)*w) ≠ 0 by simp [hn])] with t he
  change log ‖f (z+t*w)‖ = (Complex.log (f (z+t*w)/f z)).re + _
  rw [Complex.log_re,norm_div,log_div (norm_ne_zero_iff.mpr he)
    (norm_ne_zero_iff.mpr hn),sub_add_cancel]

variable {v v' : ℂ → ℝ} {g g' : ℂ → ℂ}

theorem Directional.add (h : Directional v g z) (h' : Directional v' g' z) :
    Directional (v+v') (g+g') z := by
  intro w
  simp only [Pi.add_apply,add_mul,Complex.add_re]
  exact (h w).add (h' w)

theorem Directional.scale (h : Directional v g z) (c : ℝ) :
    Directional (fun y => c * v y) (fun y => c * g y) z := by
  intro w
  rw [mul_assoc,Complex.re_ofReal_mul]
  exact (h w).const_mul c

theorem Directional.divide (h : Directional v g z) (c : ℝ) :
    Directional (fun y => v y / c) (fun y => g y / c) z := by
  intro w
  rw [div_mul_eq_mul_div,Complex.div_ofReal_re]
  exact (h w).div_const c

def values (F : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) := log ‖F n z‖ / (2*n)
def gradients (F : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) := logDeriv (F n) z / (2*n:ℂ)

theorem log_normed {F : ℕ → ℂ → ℂ} {n : ℕ}
    (ha : DifferentiableAt ℂ (F n) z) (hn : F n z ≠ 0) :
    Directional (values F n) (gradients F n) z := by
  unfold values gradients
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast]
    using! (directional_log ha hn).divide (2*n)

end XXZ.Step70.Fusion.Band.Single
end

