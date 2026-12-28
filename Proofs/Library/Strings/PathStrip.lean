import StringsIX.OpSegCoordinates
import StringsIX.OpSegSubdivision
import AnnalsGibbs.PVIIIWidth
import Mathlib.Algebra.Order.Round

/-! From a strict segment of the actual height function to the two
strip tests in Proposition 3.2. Comparing the two symmetric interior
points with the corresponding endpoints gives both signs and the
distance to the nearest multiple of π, without a classification of
the continued fractions of α/π. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs.Inversion.Reorder.Fusion Real Finset
open Step61.Site.Fusion.Spin.MetricForm.Line
set_option maxHeartbeats 1500000

def Window (a : ℝ) (M : ℕ) (w : ℂ) : Prop :=
  ∃ (s : Bool) (δ : ℝ), w ∈ Twisted.strip M s a δ ∧
    (∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < cos (phase s) * sin (k*a) * sin (((M+2-k:ℕ):ℝ)*a)) ∧
    (∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*a-j*π|)

theorem cos_comparison {x y : ℂ} (hr : x.re = y.re) (hx : x.re ≠ 0)
    (h : Real.log ‖Complex.sinh x‖ < Real.log ‖Complex.sinh y‖) :
    cos (2*y.im) < cos (2*x.im) := by
  rw [← edgeHeight_sinh,← edgeHeight_sinh,edgeHeight,edgeHeight,cos_angle,cos_angle,← hr] at h
  by_contra! hc
  have hp : 0 < (cosh (2*x.re) - cos (2*y.im))/2 :=
    half_pos (sub_pos.mpr ((cos_le_one _).trans_lt
      (one_lt_cosh.mpr (mul_ne_zero two_ne_zero hx))))
  exact h.not_ge (Real.log_le_log (Real.sqrt_pos.mpr hp)
    (Real.sqrt_le_sqrt (by linarith)))

theorem symmetric_angles {m r d : ℝ}
    (h : cos (m+r+d) < cos (m+r-d))
    (h' : cos (m-r-d) < cos (m-r+d)) :
    0 < cos m * sin r * sin d ∧ sin m ^ 2 < sin r ^ 2 := by
  have hp : 0 < sin (m+r) * sin d := by
    rw [cos_add,cos_sub] at h
    linarith
  have hn : sin (m-r) * sin d < 0 := by
    rw [cos_sub,cos_add (m-r)] at h'
    linarith
  constructor
  · rw [sin_add] at hp
    rw [sin_sub] at hn
    linarith
  have ht : sin (m+r) * sin (m-r) < 0 := by
    have hmul := mul_neg_of_pos_of_neg hp hn
    rw [mul_mul_mul_comm,← sq] at hmul
    exact neg_of_mul_neg_left hmul (sq_nonneg _)
  rw [sin_add,sin_sub] at ht
  linarith [congrArg (fun z => sin m ^ 2 * z) (sin_sq_add_cos_sq r),
    congrArg (fun z => sin r ^ 2 * z) (sin_sq_add_cos_sq m)]

theorem nearest_pi (x : ℝ) :
    |x-(round (x/π):ℝ)*π| ≤ π/2 ∧ ∀ j : ℤ, |x-(round (x/π):ℝ)*π| ≤ |x-j*π| := by
  have he (j : ℤ) : |x/π-(j:ℝ)| * π = |x-j*π| := by
    rw [show |x/π-(j:ℝ)| * π = |(x/π-j)*π| by rw [abs_mul,abs_of_pos Real.pi_pos],
      sub_mul,div_mul_cancel₀ _ Real.pi_pos.ne']
  constructor
  · have h := mul_le_mul_of_nonneg_right (abs_sub_round (x/π)) Real.pi_pos.le
    rw [he] at h
    linarith
  intro j
  rw [← he,← he j]
  exact mul_le_mul_of_nonneg_right (round_le _ _) Real.pi_pos.le

theorem sin_sq_shift (x : ℝ) (j : ℤ) : sin (x-j*π)^2 = sin x^2 := by
  have h := cos_sub_int_mul_two_pi (2*x) j
  rw [show 2*x-j*(2*π)=2*(x-j*π) by ring,cos_two_mul_eq_one_sub,
    cos_two_mul_eq_one_sub] at h
  linarith

theorem sine_distance {x z : ℝ} (hx : |x| ≤ π/2) (h : sin x ^ 2 < sin z ^ 2) :
    |x| < |z| := by
  by_contra! hc
  have he (u : ℝ) : sin |u| ^ 2 = sin u ^ 2 := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,sin_neg,neg_sq]
  have hs : 0 ≤ sin |z| := sin_nonneg_of_nonneg_of_le_pi
    (abs_nonneg _) ((hc.trans hx).trans (half_le_self pi_pos.le))
  have hle := sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans (abs_nonneg _)) hx hc
  exact h.not_ge (by rw [← he,← he x]; exact pow_le_pow_left₀ hs hle 2)

theorem choose_phase (x : ℝ) :
    ∃ (s : Bool) (j : ℤ), |x - j*(2*π) - phase s| ≤ π/2 ∧
      cos x = cos (phase s) * cos (x - j*(2*π) - phase s) ∧
      sin x ^ 2 = sin (x - j*(2*π) - phase s) ^ 2 := by
  let n := round (x/π)
  let j := n / 2
  have hp : |x-(n:ℝ)*π| ≤ π/2 := (nearest_pi _).1
  have he : n = 2*j ∨ n = 2*j+1 := by unfold j; omega
  rcases he with h | h
  · have hh : (n:ℝ)*π = j*(2*π) := by rw [h]; push_cast; ring
    refine ⟨false,j,?_⟩
    rw [hh] at hp
    simpa [phase,cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi] using hp
  have hh : x - j*(2*π)-π = x-(n:ℝ)*π := by rw [h]; push_cast; ring
  refine ⟨true,j,?_⟩
  rw [← hh] at hp
  simpa [phase,cos_sub_pi,sin_sub_pi,cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi] using hp

variable {z : Point} {b i M : ℕ} (e : Ends)

theorem strict_symmetric (hz : z.1 ≠ 0)
    (hs : Strict (shifted (H e.α z) b) i (i+(M+2))) (k : ℕ)
    (hk : 0 < k) (hl : k ≤ M+1) :
    let m := 2*(e.u (initial e.α z b) i).im + (M+2:ℝ)*e.α
    0 < cos m * sin (k*e.α) * sin (((M+2-k:ℕ):ℝ)*e.α) ∧ sin m ^ 2 < sin (k*e.α) ^ 2 := by
  let u := e.u (initial e.α z b)
  have hr (j : ℕ) : (u j).re ≠ 0 := by
    unfold u
    rw [e.u_re]; exact fun h => hz (by rw [← initial_re e.α z b,h,mul_zero])
  have hc (j l : ℕ) (h : shifted (H e.α z) b j < shifted (H e.α z) b l) :
      cos (2*(u l).im) < cos (2*(u j).im) := by
    rw [← initial_height e,← initial_height e] at h
    exact cos_comparison (by rw [e.u_re,e.u_re]) (hr j) h
  have hu (j : ℕ) : (u (i+j)).im = (u i).im + j*e.α := by
    unfold u
    simp [Ends.u,Ends.η,Complex.mul_im]
    ring
  have h₁ := hc _ _ (hs.2 (i+k) (by omega) (by omega)).2
  have h₂ := hc _ _ (hs.2 (i+(M+2-k)) (by omega) (by omega)).1
  rw [hu,hu] at h₁
  rw [hu] at h₂
  dsimp only
  apply symmetric_angles
  · unfold u at h₁
    rw [Nat.cast_sub (by omega : k ≤ M+2)] at *
    push_cast at *
    convert h₁ using 2 <;> ring
  unfold u at h₂
  rw [Nat.cast_sub (by omega : k ≤ M+2)] at h₂ ⊢
  push_cast at h₂ ⊢
  convert h₂ using 2 <;> ring

theorem strict_window (hz : z.1 ≠ 0)
    (hs : Strict (shifted (H e.α z) b) i (i+(M+2))) :
    ∃ (w : ℂ) (j : ℤ), e.u (initial e.α z b) i = w + j*(π:ℂ)*Complex.I ∧
      Window e.α M w := by
  let v := e.u (initial e.α z b) i
  let m := 2*v.im + (M+2:ℝ)*e.α
  obtain ⟨s,j,hx,hc,hq⟩ := choose_phase m
  let w := v - j*(π:ℂ)*Complex.I
  have hw : w.re ≠ 0 := by
    have he : w.re = (initial e.α z b).re := by simp [w,v,Complex.mul_re,Ends.u_re]
    exact fun h => hz (by rw [← initial_re e.α z b,← he,h,mul_zero])
  have ht : Twisted.height M s e.α w = m - j*(2*π) - phase s := by
    simp [Twisted.height,m,w,Complex.mul_im]
    ring
  let dist (k : ℕ) := |k*e.α-(round (k*e.α/π):ℝ)*π|
  have hne : (Icc 1 (M+1)).Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨r,hr,hd⟩ := exists_min_image _ dist hne
  obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
  refine ⟨w,j,(sub_add_cancel _ _).symm,s,dist r,⟨hw,?_⟩,?_,?_⟩
  · rw [ht]
    apply sine_distance hx
    rw [← hq,sin_sq_shift]
    exact (strict_symmetric e hz hs r hr₁ hr₂).2
  · intro k hk hl
    have hp : 0 < cos m * sin (k*e.α) * sin (((M+2-k:ℕ):ℝ)*e.α) :=
      (strict_symmetric e hz hs k hk hl).1
    rw [hc,mul_comm (cos (phase s)),mul_assoc,mul_assoc] at hp
    rw [mul_assoc]
    exact pos_of_mul_pos_right hp (cos_nonneg_of_mem_Icc (abs_le.mp hx))
  · intro k hk hl n
    exact (hd k (mem_Icc.mpr ⟨hk,hl⟩)).trans ((nearest_pi _).2 n)

#print axioms XXZ.StringsIX.Segment.Plane.strict_window
#print axioms XXZ.StringsIX.Segment.Plane.symmetric_angles
#print axioms XXZ.StringsIX.Segment.Plane.choose_phase
#print axioms XXZ.StringsIX.Segment.Plane.strict_symmetric
end XXZ.StringsIX.Segment.Plane
end
