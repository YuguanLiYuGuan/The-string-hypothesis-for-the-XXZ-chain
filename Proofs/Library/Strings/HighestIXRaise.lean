import StringsIX.HighestIXCommute

/-! Local identities for increasing the input height by one. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

theorem ab (e v : ℂ) :
    step c e v false false * B c = q c • (B c * step c e v false false) -
      (q c * exp (v+e/2) * qt c 0) • (W c * B c) := by
  ext i k
  rw [a,B,W,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.mul_diagonal,Matrix.diagonal_mul,b,qt_0,q]
  by_cases hi : i.val=k.val+1
  · rw [ite_eq_left hi,hi,smul_eq_mul,smul_eq_mul]
    have h := diff_mid (c.eta 0) (v+e/2-k.val*c.eta 0)
    rw [show v+e/2-k.val*c.eta 0-c.eta 0=v+e/2-((k.val+1:ℕ):ℂ)*c.eta 0 by
      push_cast;ring] at h
    have he : exp (v+e/2-k.val*c.eta 0) =
        exp (c.eta 0) * exp (v+e/2) * exp (-(((k.val+1:ℕ):ℂ)*c.eta 0)) := by
      rw [← exp_add,← exp_add]
      congr 1
      push_cast
      ring
    rw [he] at h
    linear_combination -sinh (((k.val+1:ℕ):ℂ)*c.eta 0) * h
  simp [hi]

theorem db (e v : ℂ) :
    q c • (step c e v true true * B c) =
    B c * step c e v true true + (exp v * qt c 0) • (Z c * B c) := by
  ext i k
  rw [d,B,Z,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_mul,b,qt_0,q]
  by_cases hi : i.val=k.val+1
  · rw [ite_eq_left hi,hi,smul_eq_mul,smul_eq_mul]
    have h := diff_lo (v+k.val*c.eta 0) (c.eta 0)
    rw [show v+k.val*c.eta 0+c.eta 0=v+((k.val+1:ℕ):ℂ)*c.eta 0 by push_cast;ring,
      exp_add v] at h
    linear_combination sinh (((k.val+1:ℕ):ℂ)*c.eta 0) * h
  simp [hi]

theorem cb_diff (e v : ℂ) :
    step c e v true false * B c - B c * step c e v true false =
      (exp v * qt c 0) • (Z c * step c e v false false) -
        (exp (v+e/2) * qt c 0) • (W c * step c e v true true) := by
  rw [← one_step c e v,cb,bc,Z,W,a,d,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  ext i k
  by_cases h : i=k
  · subst k
    simp only [Matrix.sub_apply,Matrix.diagonal_apply,Matrix.smul_apply,ite_true,
      smul_eq_mul,qt_0]
    have hd := Spin.difference (e/2-i.val*c.eta 0) (i.val*c.eta 0) (c.eta 0)
    rw [show e/2-i.val*c.eta 0+c.eta 0=e/2+c.eta 0-i.val*c.eta 0 by ring] at hd
    have ht := diff_mid (v+i.val*c.eta 0) (v+e/2-i.val*c.eta 0)
    rw [show v+e/2-i.val*c.eta 0-(v+i.val*c.eta 0)=e/2-i.val*c.eta 0-i.val*c.eta 0 by ring,
      exp_add v,show exp (v+e/2-i.val*c.eta 0)=exp (v+e/2)*exp (-(i.val*c.eta 0)) by
        rw [← exp_add];rfl] at ht
    linear_combination hd - sinh (c.eta 0) * ht
  simp [Matrix.diagonal_apply,h]

#print axioms ab
#print axioms db
#print axioms cb_diff
end XXZ.StringsIX.Highest.Ends
end
