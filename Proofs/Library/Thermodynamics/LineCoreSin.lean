import XXZ.PhaseFourFusionReverse
/-! Step 70 §6. Uniform separation of the limiting logarithmic heights. -/
noncomputable section
open Real Filter Set 
open scoped Topology
namespace XXZ.Step70.Angular
open Fusion
set_option maxHeartbeats 650000

-- The coefficient used in the left-child comparison must be uniform
-- even as the starting angle approaches a tie. Two chords in the sine
-- comparison depend only on index differences, not on the starting angle.
def Oriented (a : ℝ) (z : ℤ → ℝ) :=
  ∀ i j k l : ℤ, |sin (π*((z i+z j-(z k+z l))/2))| =
    |sin (π*((i:ℝ)+j-(k+l))*a)|

variable {a : ℝ} {z : ℤ → ℝ}
lemma Oriented.neg (h : Oriented a z) : Oriented a (-z) := by
  intro i j k l
  rw [← h]
  simp only [Pi.neg_apply,show π*((-z i + -z j-(-z k+ -z l))/2) =
    -(π*((z i+z j-(z k+z l))/2)) by ring,sin_neg,abs_neg]

lemma Oriented.rev (h : Oriented a z) : Oriented a (fun i => z (-i)) := by
  intro i j k l
  rw [h];push_cast
  rw [show π*(-(i:ℝ) + -j - (-k + -l))*a = -(π*((i:ℝ)+j-(k+l))*a) by ring,
    sin_neg,abs_neg]

lemma Oriented.steps (h : Oriented a z) (i k j : ℤ)
    (hp : 0 < (z j-z i)/2) (hq : (z j-z i)/2 < z k-(z i+z j)/2)
    (hr : z k-(z i+z j)/2 < 1) :
    sin (π*((z j-z i)/2))=|sin (π*((j:ℝ)-i)*a)| ∧
    sin (π*(z k-(z i+z j)/2))=|sin (π*((k:ℝ)+k-(i+j))*a)| := by
  have hx := Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hp)
    (mul_lt_of_lt_one_right pi_pos (hq.trans hr))
  have hy := Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (hp.trans hq))
    (mul_lt_of_lt_one_right pi_pos hr)
  have he := h j 0 i 0
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,abs_of_pos hx] at he
  refine ⟨he,?_⟩
  rw [←h,show (z k+z k-(z i+z j))/2=z k-(z i+z j)/2 by ring,abs_of_pos hy]

def gain (a : ℝ) (i e k j : ℤ) :=
  let B := bias i e+bias e k
  let Q := (bias k j-bias i j)*|sin (π*((j:ℝ)-i)*a)| / |sin (π*((k:ℝ)+k-(i+j))*a)|
  if 0 < Q ∧ Q < B then (B-Q)/2 else B/2

lemma gain_mem (a : ℝ) {i e k j : ℤ} (h : i < e) (h' : e < k) :
    gain a i e k j ∈ Ioo (0:ℝ) (bias i e+bias e k) := by
  have ht := split_bias h h'
  unfold gain;dsimp only
  split_ifs with hg
  · constructor <;> linarith [hg.1,hg.2]
  constructor <;> linarith [ht.1,ht.2.1,ht.2.2]

lemma strict_sin {x y A B : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (ha : 0 < A) (hab : A*(1-x)=B*(1-y)) :
    A*sin (π*x) < B*sin (π*y) := by
  have h1 : 0 < π*(1-y) := mul_pos pi_pos (by linarith)
  have h2 : 0 < π*(1-x) := mul_pos pi_pos (by linarith)
  have hh : π*(1-y) < π*(1-x) := by gcongr
  have hi := strictConcaveOn_sin_Icc.2 ⟨le_rfl,pi_pos.le⟩
    ⟨h2.le,show π*(1-x) ≤ π by nlinarith [pi_pos]⟩ h2.ne
    (sub_pos.mpr ((div_lt_one h2).mpr hh)) (div_pos h1 h2) (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero,div_mul_cancel₀ _ h2.ne'] at hi
  rw [div_mul_eq_mul_div] at hi
  have hi' := (div_lt_iff₀ h2).mp hi
  rw [show π*(1-x)=π-π*x by ring,show π*(1-y)=π-π*y by ring,
    sin_pi_sub, sin_pi_sub] at hi'
  apply lt_of_mul_lt_mul_right _ h1.le
  nlinarith only [mul_lt_mul_of_pos_left hi' ha,
    congrArg (fun z => π*z*sin (π*y)) hab]

end XXZ.Step70.Angular
end

