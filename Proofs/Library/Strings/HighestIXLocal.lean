import StringsIX.HighestIXRaise

/-! The two local identities written uniformly for both possible
output spins. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

theorem hi (e v : ℂ) (x : Bool) :
    step c e v x false * B c =
    r c x • (B c * step c e v x false +
      (exp v * w c x) • (Z c * step c e v false false) -
      (exp (v+e/2) * qt c 0) • (W c * step c e v x true)) := by
  cases x
  · rw [ab,one_step]
    simp only [r,w,Bool.false_eq_true,ite_false,mul_zero,zero_smul,add_zero,smul_sub,smul_smul]
    rw [mul_assoc]
  simp only [r,w,ite_true,one_smul]
  exact sub_eq_iff_eq_add'.mp (cb_diff c e v) |>.trans (add_sub_assoc _ _ _).symm

theorem lo (e v : ℂ) (x : Bool) :
    q c • (step c e v x true * B c) =
    r c x • (B c * step c e v x true +
      (exp v * w c x) • (Z c * step c e v false true)) := by
  cases x
  · simp [r,w,one_step]
  simp [db,r,w,one_step]

theorem qa (e v : ℂ) (x : Bool) :
    q c • (step c e v x false * Z c) =
    (r c x*t c x^2) • (Z c * step c e v x false) := by
  rw [za,smul_smul]
  cases x <;> simp [r,t,sq]

theorem qb (e v : ℂ) (x : Bool) :
    q c ^ 2 • (step c e v x true * Z c) =
    (r c x*t c x^2) • (Z c * step c e v x true) := by
  rw [sq,← smul_smul,zb,smul_smul]
  cases x <;> simp [r,t,sq]

#print axioms hi
#print axioms lo
#print axioms qa
#print axioms qb
end XXZ.StringsIX.Highest.Ends
end
