import XXZ.PhaseFourMirror

/-! Covariance of (F) under η ↦ η+iπ and the induced Jacobian relation. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Mirror
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison Det
variable {n : ℕ}

open Step61.Orbit
def move (z : ℂ) := z + Real.pi*I

theorem c_move (z : ℂ) : cosh (move z) = -cosh z := cosh_add_pi_mul_I z
theorem s_move (z : ℂ) : sinh (move z) = -sinh z := sinh_add_pi_mul_I z

theorem twice_s (v : ℂ) : cosh (2*v) = 1+2*s v := by
  rw [s,cosh_two_mul]
  linear_combination cosh_sq_sub_sinh_sq v

theorem s_plus (v z : ℂ) : s (v + move z / 2) = -1 - s (v+z/2) := by
  have h := cosh_add_pi_mul_I (2*(v+z/2))
  rw [show 2*(v+z/2)+Real.pi*I=2*(v+move z/2) by unfold move;ring,
    twice_s,twice_s] at h
  linear_combination h/2

theorem s_minus (v z : ℂ) : s (v - move z / 2) = -1 - s (v-z/2) := by
  have h := cosh_sub_pi_mul_I (2*(v-z/2))
  rw [show 2*(v-z/2)-Real.pi*I=2*(v-move z/2) by unfold move;ring,
    twice_s,twice_s] at h
  linear_combination h/2

theorem s_triple (v z : ℂ) : s (v + 3*move z / 2) = -1 - s (v+3*z/2) := by
  rw [show v+3*move z/2 = (v+z+move z/2)+Real.pi*I by unfold move; ring,
    show s (v+z+move z/2+Real.pi*I)=s (v+z+move z/2) by simp [s,sinh_add_pi_mul_I],
    s_plus,show v+z+z/2=v+3*z/2 by ring]

theorem reverse_arg (p : ℂ[X]) (v : ℂ) :
    (reflect n p).eval (-1-v) = (-1:ℂ)^n * p.eval v := by
  rw [eval_reflect,show -1-(-1-v)=v by ring]

variable {z : ℂ}
theorem flip_site (hs : sinh z ≠ 0) (w : Index n → ℂ) :
    site n (cosh (move z)) (transform w) = site n (cosh z) w := by
  apply Step60.Fusion.positive_ext
  intro v hv
  have h := Step61.Chart.shifted_ne hs hv
  have hm := Step61.Chart.shifted_ne (show sinh (move z) ≠ 0 by rw [s_move];exact neg_ne_zero.mpr hs) hv
  rw [site_eval_rapidity n _ v _ (sub_ne_zero.mp hm),
    site_eval_rapidity n _ v _ (sub_ne_zero.mp h),flipQ,flipT,s_plus,s_minus]
  simp only [eval_neg,reverse_arg]
  rw [show -1-s (v+z/2)-(-1-s (v-z/2)) = -(s (v+z/2)-s (v-z/2)) by ring,div_neg]
  rcases neg_one_pow_eq_or ℂ n with he|he <;> rw [he] <;> ring

theorem flip_map (hs : sinh z ≠ 0) (w : Index n → ℂ) :
    mapCoeff n (cosh (move z)) (transform w) = mapCoeff n (cosh z) w := by
  funext i
  rw [mapCoeff,flip_site hs,mapCoeff]

def slope (n : ℕ) := Matrix.of (fun i j : Index n => diff (Pi.single j 1) i)

open WeightedMap in
theorem reflection_jac (hs : sinh z ≠ 0) (w : Index n → ℂ) :
    jacobianAt (coordinate (cosh (move z))) (transform w) * slope n =
      jacobianAt (coordinate (cosh z)) w := by
  ext i j
  let v : Index n → ℂ := Pi.single j 1
  have hf (i) := centered_map (cosh (move z)) (transform w) (diff v) i
  have hg (i) := centered_map (cosh z) w v i
  have ha : transform (w+v) = transform w+diff v := by simpa using affine w v 1
  have hb : transform (w-v) = transform w-diff v := by simpa [sub_eq_add_neg] using affine w v (-1)
  have hu := hf i
  rw [←ha,←hb,flip_map hs,flip_map hs,←hg,fderiv_mapCoeff,fderiv_mapCoeff] at hu
  simp only [v,Matrix.mulVec_single_one] at hu
  exact hu

theorem flip_det (hs : sinh z ≠ 0) (w : Index n → ℂ) :
    (J (cosh (move z)) (transform w)).det * (slope n).det =
      (J (cosh z) w).det := by
  rw [det_J,det_J,←det_mul,reflection_jac hs]

end XXZ.Step65.Mirror
end
