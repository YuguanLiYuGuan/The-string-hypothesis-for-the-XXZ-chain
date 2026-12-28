import XXZ.PhaseFourSiteLightAngles
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Step 68 roots §2 (3)–(5) and step 69 §7. Use twice the
one-site partial trace, so that no 1/2 appears at each gate.
M+1 is the auxiliary dimension and a is measured in radians. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single
variable {M : ℕ} {b : Bool} {a x s : ℝ}

def angle (M : ℕ) (a : ℝ) (k : ℕ) := ((M:ℝ)-2*k)*a
def diag (M : ℕ) (b : Bool) (a : ℝ) (k : ℕ) := sign b * cos (angle M a k)
def link (M : ℕ) (b : Bool) (a : ℝ) (k : ℕ) :=
  sign b * sin (k*a) * sin (((M:ℝ)+1-k)*a)
def center (M : ℕ) (b : Bool) (a x : ℝ) :=
  cosh x - sign b * cos (((M:ℝ)+1)*a)
def slope (M : ℕ) (b : Bool) (a : ℝ) :=
  (∑ k ∈ range (M+1), diag M b a k)/((M:ℝ)+1)
def diagonal (M : ℕ) (b : Bool) (a x s : ℝ) (k : ℕ) :=
  cosh x - diag M b a k * cos s

theorem link_zero (M : ℕ) (b : Bool) (a : ℝ) : link M b a 0=0 := by simp [link]

theorem link_last (M : ℕ) (b : Bool) (a : ℝ) : link M b a (M+1)=0 := by simp [link]

theorem link_cos (M : ℕ) (b : Bool) (a : ℝ) (k : ℕ) :
    2*link M b a k = sign b * (cos (angle M a k+a)-cos (((M:ℝ)+1)*a)) := by
  rw [cos_sub_cos,show (angle M a k+a+((M:ℝ)+1)*a)/2=((M:ℝ)+1-k)*a by
        unfold angle;ring,
      show (angle M a k+a-((M:ℝ)+1)*a)/2=-(k*a) by unfold angle;ring,sin_neg,link]
  ring

theorem row_sum (M : ℕ) (b : Bool) (a x s : ℝ) (k : ℕ) :
    diagonal M b a x s k + link M b a k + link M b a (k+1) =
      center M b a x + (cos a - cos s)*diag M b a k := by
  have h₁ := link_cos M b a k
  have h₂ := link_cos M b a (k+1)
  rw [show angle M a (k+1)+a = angle M a k-a by unfold angle;push_cast;ring,
    cos_sub] at h₂
  rw [cos_add] at h₁
  unfold diagonal center diag
  linarith

theorem sum_diag (M : ℕ) (b : Bool) (a : ℝ) :
    (∑ k ∈ range (M+1), diag M b a k)*sin a = sign b*sin (((M:ℝ)+1)*a) := by
  let F := fun k : ℕ => sign b * sin (angle M a k+a)
  have he (k : ℕ) : diag M b a k * sin a = (F k-F (k+1))/2 := by
    rw [diag,show F (k+1) = sign b * sin (angle M a k-a) by
      unfold F;rw [show angle M a (k+1)+a = angle M a k-a by
        unfold angle;push_cast;ring]]
    unfold F
    rw [sin_sub,sin_add]
    ring
  rw [Finset.sum_mul]
  simp_rw [he]
  rw [←Finset.sum_div,Finset.sum_range_sub' F]
  unfold F
  rw [show angle M a 0+a=((M:ℝ)+1)*a by unfold angle;push_cast;ring,
    show angle M a (M+1)+a=-(((M:ℝ)+1)*a) by unfold angle;push_cast;ring,sin_neg]
  ring

theorem slope_eq (M : ℕ) (b : Bool) (a : ℝ) :
    slope M b a * sin a = sign b * sin (((M:ℝ)+1)*a)/((M:ℝ)+1) := by
  rw [slope,div_mul_eq_mul_div,sum_diag]

theorem center_pos (M : ℕ) (b : Bool) (a : ℝ) (hx : x≠0) : 0 < center M b a x := by
  unfold center
  cases b <;> simp [sign] <;>
    linarith [one_lt_cosh.mpr hx,cos_le_one (((M:ℝ)+1)*a),neg_one_le_cos (((M:ℝ)+1)*a)]

theorem slope_le (M : ℕ) (b : Bool) (a : ℝ) : |slope M b a| ≤ 1 := by
  have hp : 0<(M:ℝ)+1 := by positivity
  rw [slope,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ range (M+1), (1:ℝ) := by
      apply sum_le_sum
      intro k _
      rw [diag,abs_mul,show |sign b|=1 by cases b <;> simp [sign],one_mul]
      exact abs_cos_le_one _
    _ = _ := by simp

end XXZ.Step70.Fusion.Band.Single
end

