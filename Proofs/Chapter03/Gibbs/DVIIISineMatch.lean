import AnnalsGibbs.DVIIIResult

/-! Relate the sine weights on the two auxiliary spaces to the
normalized action on endomorphisms used in sine_bounds. The two
local factors each contribute i. Their product and the denominator
therefore acquire the same minus sign. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Sine
open Complex Finset Matrix
open Step61.Site.Fusion.Spin
set_option maxHeartbeats 900000

variable {m : ℕ}

/-- The sine L matrix in the auxiliary spin basis, before dualizing
the second auxiliary space. -/
def trigL (m : ℕ) (η v : ℂ) : Matrix (Step61.Site.Fusion.Spin.State m)
    (Step61.Site.Fusion.Spin.State m) ℂ :=
  Matrix.of fun q r =>
    sin (v + (m-depth q : ℕ)*η) * (if q=r then 1 else 0) +
    sin (depth q*η) * (if opposite q=r then 1 else 0)

def trigG (m : ℕ) (η v : ℂ) := sin (v+(m+1:ℕ)*η) * sin v

def trigPair (m : ℕ) (η v : ℂ) (f : Before m) (a b : Bool) : Before m := fun q =>
  ∑ c : Bool, ∑ k : Fin (m+1), trigL m η (v+η) (q.1,a) (k,c) *
    ∑ l : Fin (m+1), trigL m η v (q.2,c) (l,b) * f (k,l)

def trigK (m : ℕ) (η v : ℂ) (a b : Bool) (f : Before m) : Before m :=
  (trigG m η v)⁻¹ • trigPair m η v f a b

theorem trigL_mul_I (m : ℕ) (η v : ℂ) :
    trigL m (η*I) (v*I) = I • L m η v := by
  ext q r
  simp only [trigL,L,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,S,p,
    ← mul_assoc,← add_mul,sin_mul_I]
  ring

theorem trigG_mul_I (m : ℕ) (η v : ℂ) :
    trigG m (η*I) (v*I) = -scalar m η v := by
  rw [trigG,← mul_assoc,← add_mul,sin_mul_I,sin_mul_I,mul_mul_mul_comm,I_mul_I,
    mul_neg_one,Step61.Site.Fusion.Spin.scalar,S]

theorem trigPair_mul_I (η v : ℂ) (f : Before m) (a b : Bool) :
    trigPair m (η*I) (v*I) f a b = -coupled m m η v f a b := by
  funext q
  simp only [trigPair,← add_mul,trigL_mul_I,Matrix.smul_apply,smul_eq_mul,coupled,
    Pi.neg_apply,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  have h (u w z : ℂ) : I * u * (I * w * z) = -(u * (w * z)) := by
    rw [mul_assoc I w z,mul_mul_mul_comm,I_mul_I,neg_one_mul]
  exact h _ _ _

theorem trigK_mul_I (η v : ℂ) (a b : Bool) (f : Before m) :
    trigK m (η*I) (v*I) a b f = (scalar m η v)⁻¹ • coupled m m η v f a b := by
  rw [trigK,trigG_mul_I,trigPair_mul_I,inv_neg,neg_smul,smul_neg,neg_neg]

def trigPoint (m : ℕ) (t x y : ℝ) : ℂ :=
  ((x:ℂ) + y*I - (m+1:ℂ)*(I*t))/2

theorem trigPoint_eq (m : ℕ) (t x y : ℝ) :
    trigPoint m t x y = pt m t x y * I := by
  unfold trigPoint pt
  ring_nf
  simp [I_sq]
  ring

theorem trigG_ne (m : ℕ) (t y : ℝ) {x : ℝ} (hx : Real.sin (x/2) ≠ 0) :
    trigG m (I*t) (trigPoint m t x y) ≠ 0 := by
  rw [trigPoint_eq,mul_comm I,trigG_mul_I]
  exact neg_ne_zero.mpr ((pt_shifts m t y hx).scalar_ne m)

/-- At D = m+1 and ζ = x+iy, pack identifies the second auxiliary
space with the dual. The resulting map is the K of action_sn. -/
theorem trigK_eq {t : ℝ} (ht : 0 < t) (x y : ℝ) (a b : Bool) (A : EndSpace m) :
    trigK m (I*t) (trigPoint m t x y) a b (pack m t A) =
      pack m t (PassNorm.K t (pt m t x y) a b A) := by
  rw [trigPoint_eq,mul_comm I,trigK_mul_I,dual_action (reg m ht),PassNorm.K,map_smul]

theorem trigK_sn {t : ℝ} (ht : 0 < t) (x y : ℝ) {n : ℕ} (u w : Pass.Bits n)
    (a b : Bool) (A : EndSpace m) :
    trigK m (I*t) (trigPoint m t x y) a b
        (pack m t (action m t (pt m t x y) u w A)) =
      pack m t (action m t (pt m t x y) (PassNorm.sn u a) (PassNorm.sn w b) A) := by
  rw [trigK_eq ht,PassNorm.action_sn]

#print axioms trigL_mul_I
#print axioms trigG_mul_I
#print axioms trigPair_mul_I
#print axioms trigK_mul_I
#print axioms trigPoint_eq
#print axioms trigG_ne
#print axioms trigK_eq
#print axioms trigK_sn
end XXZ.AnnalsGibbs.Product.Sine
end
