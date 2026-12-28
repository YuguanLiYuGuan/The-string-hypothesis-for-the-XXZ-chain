import AnnalsGibbs.DVIIIAdjoint

/-! Set the sinh parameter equal to −i times the sine parameter. Both L factors pick up i and so does each scalar weight in the denominator. The common signs cancel. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Sine
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm
open Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 1100000
variable {M k : ℕ} {η v w : ℂ} {G : EndSpace M} {Q : EndSpace M → ℝ}


variable {a x t : ℝ}

def pt (M : ℕ) (a x t : ℝ) : ℂ :=
  ((t:ℂ) - x*I - (M+1:ℂ)*a)/2

theorem sine_shift (M k : ℕ) (a x t : ℝ) :
    sin (((x:ℂ) + t*I - (M+1:ℂ)*(I*a))/2 + k*(I*a)) = S a (pt M a x t) k * I := by
  rw [S,←sin_mul_I]
  unfold pt
  congr 1
  ring_nf
  simp [I_sq]
  ring

theorem sine_p (a : ℝ) (k : ℕ) : sin (k*(I*a)) = p a k * I := by
  rw [p,←sin_mul_I]
  congr 1
  ring

theorem pt_shifts (M : ℕ) (a t : ℝ) (hx : Real.sin (x/2) ≠ 0) :
    Shifts a (pt M a x t) := by
  intro k he
  have h := sine_shift M k a x t
  rw [he,zero_mul] at h
  obtain ⟨j,hj⟩ := Complex.sin_eq_zero_iff.mp h
  have hh := congrArg Complex.re hj
  simp [mul_re,mul_im] at hh
  exact hx (Real.sin_eq_zero_iff.mpr ⟨j,hh.symm⟩)

theorem mirror_pt (M : ℕ) (a x t : ℝ) :
    Mirror M a (-1) (pt M a x t) (pt M a x (-t)) := by
  intro k hk
  rw [S,S,←sinh_conj,neg_one_mul,←sinh_neg]
  congr 1
  unfold pt
  rw [Nat.cast_sub hk]
  push_cast
  simp only [map_add,map_sub,map_mul,map_div₀,map_natCast,map_one,map_ofNat,conj_I,conj_ofReal]
  ring

theorem delta (M : ℕ) (a x t : ℝ) : pt M a x t - pt M a x (-t) = t := by
  unfold pt
  push_cast
  ring

def den (M : ℕ) (a : ℝ) (k : ℕ) := ∏ j ∈ range k,
  Real.sinh (((M-j:ℕ):ℝ)*a) / Real.sinh (((j+1:ℕ):ℝ)*a)

theorem den_pos (ha : 0 < a) (hk : k ≤ M) : 0 < den M a k := by
  apply prod_pos
  intro j hj
  have hh : 0 < M-j := by have := mem_range.mp hj; omega
  exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.sinh_pos_iff.mpr (by positivity))

theorem reg (M : ℕ) (ha : 0 < a) : Regular M a := by
  intro j hj _
  rw [p,←ofReal_natCast,←ofReal_mul,←ofReal_sinh,ofReal_ne_zero,Real.sinh_ne_zero]
  positivity

theorem bal (M : ℕ) (ha : 0 < a) : Weights M a (-1) (den M a) := by
  refine ⟨fun _ => den_pos ha,?_,by simp,by simp,by simp⟩
  intro k hk
  have hn : Real.sinh (((k+1:ℕ):ℝ)*a) ≠ 0 := Real.sinh_ne_zero.mpr (by positivity)
  rw [den,prod_range_succ,p,p,neg_neg,one_mul,←ofReal_natCast,←ofReal_natCast,
    ←ofReal_mul,←ofReal_mul,←ofReal_sinh,←ofReal_sinh,←ofReal_mul,←ofReal_mul]
  exact congrArg (fun r : ℝ => (r:ℂ)) (by rw [mul_assoc,div_mul_cancel₀ _ hn]; rfl)

theorem rad_unit (M : ℕ) (ht : |t| < a) : IsUnit (matrix M M a t) := by
  have ha : 0 < a := (abs_nonneg _).trans_lt ht
  have hh (k : ℕ) (hk : 0 < k) : a ≤ k*a :=
    le_mul_of_one_le_left ha.le (by exact_mod_cast hk)
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro F G he
  rw [matrix,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at he
  apply (exchange_bijective (M:=M) (N:=M) (r:=t) (η:=a) (sinh_off ha.ne') _ _).1 he
  · intro j
    have e := hh (M-j.val) (by omega)
    rw [Nat.cast_sub j.isLt.le] at e
    apply sinh_off
    simp only [sub_re,add_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,natCast_re]
    linarith [(abs_lt.mp ht).1]
  · intro j
    have e := hh (j.val+1) (by omega)
    rw [Nat.cast_succ] at e
    apply sinh_off
    simp only [sub_re,add_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,natCast_re,one_re]
    linarith [(abs_lt.mp ht).2]

def value (M : ℕ) (a t : ℝ) := form (den M a) (matrix M M a t)

theorem conserved (M : ℕ) (ht : |t| < a) (hx : Real.sin (x/2) ≠ 0) :
    Conservation a (pt M a x t) (value M a t) := by
  have ha := (abs_nonneg _).trans_lt ht
  have hu := rad_unit M ht
  rw [←delta M a x t] at hu
  have hc := Sine.conservation (bal M ha) (mirror_pt M a x t) hu (sinh_off ha.ne')
    (pt_shifts M a (-t) hx)
  rw [delta] at hc
  exact hc

#print axioms sine_shift
#print axioms sine_p
#print axioms pt_shifts
#print axioms mirror_pt
#print axioms delta
#print axioms den_pos
#print axioms reg
#print axioms bal
#print axioms rad_unit
#print axioms conserved
end XXZ.AnnalsGibbs.Product.Sine
end