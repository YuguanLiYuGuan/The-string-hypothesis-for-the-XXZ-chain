import StringsIX.HighestIXPairs

/-! The induced action on the antisymmetric quotient of two spins,
for arbitrary variation ε including the root of unity cutoff. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

def detWeight (e v : ℂ) := sinh v * sinh (v+c.eta 0+e/2)

theorem sub (e v t : ℂ) :
    sinh (v+t) * sinh (v+c.eta 0+e/2-t) -
    sinh t * sinh (e/2+c.eta 0-t) = detWeight c e v := by
  have h := Spin.difference (v+t) v (e/2+c.eta 0-t)
  rw [add_sub_cancel_left,show v+t+(e/2+c.eta 0-t)=v+c.eta 0+e/2 by ring,
    show v+(e/2+c.eta 0-t)=v+c.eta 0+e/2-t by ring] at h
  unfold detWeight
  linear_combination h

def diff (e v : ℂ) (x y : Bool) :=
  step c e v true x * step c e (v+c.eta 0) false y -
    step c e v false x * step c e (v+c.eta 0) true y

theorem du (e v : ℂ) : diff c e v true false = detWeight c e v • (1 : Mat c.s) := by
  rw [diff,bc,a,d]
  ext i k
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.diagonal_apply,Matrix.diagonal_apply,
    Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases hi : i=k
  · subst k
    simp only [ite_true,mul_one]
    exact sub c e v _
  simp [hi]

theorem ud (e v : ℂ) : diff c e v false true = -(detWeight c e v • (1 : Mat c.s)) := by
  rw [diff,cb,a,d]
  ext i k
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.diagonal_apply,Matrix.diagonal_apply,
    Matrix.neg_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases hi : i=k
  · subst k
    simp only [ite_true,mul_one]
    have h := sub c e v (i.val*c.eta 0+c.eta 0)
    rw [show e/2+c.eta 0-(i.val*c.eta 0+c.eta 0)=e/2-i.val*c.eta 0 by ring,
        show v+c.eta 0+e/2-(i.val*c.eta 0+c.eta 0)=v+e/2-i.val*c.eta 0 by ring,
        show v+(i.val*c.eta 0+c.eta 0)=v+c.eta 0+i.val*c.eta 0 by ring] at h
    linear_combination -h
  simp [hi]

theorem equal_pair (e v : ℂ) (x : Bool) : diff c e v x x = 0 := by
  cases x
  · rw [diff,a,a]
    ext i k
    rw [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,lower,lower,Matrix.zero_apply]
    split
    · rename_i h
      rw [h]
      push_cast
      ring_nf
    ring
  rw [diff,d,d]
  ext i k
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,b,b,Matrix.zero_apply]
  split
  · rename_i h
    rw [h]
    push_cast
    ring_nf
  ring

theorem antisymmetric (e v : ℂ) (x y : Bool) :
    diff c e v x y =
    if x=y then 0 else if x then detWeight c e v • (1 : Mat c.s)
    else -(detWeight c e v • (1 : Mat c.s)) := by
  cases x <;> cases y <;> simp [equal_pair,du,ud]

#print axioms antisymmetric
end XXZ.StringsIX.Highest.Ends
end
