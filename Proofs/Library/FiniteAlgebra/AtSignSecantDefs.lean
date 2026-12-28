import XXZ.PhaseThreeFrozenShift
import XXZ.PhaseThreeAnchorActual

/-! Endpoint difference quotients at the real anchor, BETTER_PROOFS,
last section. The coefficients use H-(H/2), allowing the exact
identity before imposing evenness of the row heights. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused
open FusionPhysicalFrozenShift
variable {n : ℕ}

def tip (f : Fin (2*n) → ℤ) (p : Line n) (j : ℕ) :=
  p.baxter (-(p.q^(j+1))) / p.q^(height f j / 2)

def scaledT (f : Fin (2*n) → ℤ) (p : Line n) (j : ℕ) :=
  p.q^(height f j) * p.transfer (-(p.q^(j-1)))

theorem tip_zero {f : Fin (2*n) → ℤ} (h : height f 0 = 2*n) (p : Line n) :
    tip f p 0 = Anchor.globalValue p := by
  rw [tip,h,Anchor.globalValue,show 2*n/2 = n by omega,pow_one,div_eq_mul_inv,mul_comm]

namespace Endpoint
variable {f : Fin (2*n) → ℤ} {j : ℕ} {q : ℂ}

def power (f : Fin (2*n) → ℤ) (j k : ℕ) := height f j - height f j/2 + height f k/2

def left (f : Fin (2*n) → ℤ) (j : ℕ) (q : ℂ) :=
  q^(power f j (j-2)) * (leftFactor (2*n) q).eval (-(q^(j-1)))

def right (f : Fin (2*n) → ℤ) (j : ℕ) (q : ℂ) :=
  q^(power f j (j+2)) * (rightFactor (2*n) q).eval (-(q^(j-1)))

private theorem weighted (nq : q ≠ 0) (h a b : ℕ) (S x y z l r : ℂ)
    (eq : S*y = l*x+r*z) :
    q^h * S * (y/q^(h/2)) =
      q^(h-h/2+a)*l*(x/q^a) + q^(h-h/2+b)*r*(z/q^b) := by
  conv_lhs => rw [show h = (h-h/2)+h/2 by omega]
  rw [show (h-h/2+h/2)/2 = h/2 by omega,pow_add,pow_add,pow_add]
  field_simp
  rw [eq]

theorem scaled (f : Fin (2*n) → ℤ) (p : Line n) (hj : 2 ≤ j) :
    scaledT f p j * tip f p j =
      left f j p.q * tip f p (j-2) + right f j p.q * tip f p (j+2) := by
  apply weighted p.q_ne
  have eq := p.tq (-(p.q^(j-1)))
  rw [mul_neg,mul_neg,← pow_add,← pow_add,show 2+(j-1)=j+1 by omega,
    show 4+(j-1)=j+2+1 by omega] at eq
  rw [show j-2+1=j-1 by omega]
  exact eq

theorem continuous_left (f : Fin (2*n) → ℤ) (j : ℕ) : Continuous (left f j) := by
  unfold left
  simp only [leftFactor,eval_mul,eval_add,eval_one,eval_sub,eval_pow,eval_C,eval_X]
  fun_prop

theorem continuous_right (f : Fin (2*n) → ℤ) (j : ℕ) : Continuous (right f j) := by
  unfold right
  simp only [rightFactor,eval_mul,eval_add,eval_one,eval_sub,eval_pow,eval_C,eval_X]
  fun_prop

theorem left_zero (h : 0 < height f j ∨ 2 ≤ height f (j-2)) : left f j 0 = 0 := by
  rw [left,zero_pow (by unfold power; omega),zero_mul]

theorem right_zero (h : 0 < height f j) : right f j 0 = 0 := by
  rw [right,zero_pow (by unfold power; omega),zero_mul]

theorem previous_pos (hj : 2 ≤ j) (active : ∃ i, (j:ℤ)-1 ≤ f i) :
    2 ≤ height f (j-2) := by
  obtain ⟨i,hi⟩ := active
  unfold height
  apply le_trans _ (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i))
  rw [ite_eq_left (by omega),ite_eq_left (by omega)]

theorem difference (f : Fin (2*n) → ℤ) (p p' : Line n) (hj : 2 ≤ j)
    (hq : p.q = p'.q) (δ : ℂ) :
    (scaledT f p j - scaledT f p' j)/δ * tip f p j +
      scaledT f p' j * ((tip f p j-tip f p' j)/δ) =
    left f j p.q * ((tip f p (j-2)-tip f p' (j-2))/δ) +
      right f j p.q * ((tip f p (j+2)-tip f p' (j+2))/δ) := by
  have h' := scaled f p' hj
  rw [← hq] at h'
  simp only [div_eq_mul_inv]
  linear_combination δ⁻¹ * scaled f p hj - δ⁻¹ * h'

end Endpoint
end XXZ.Step61.Fixed.Comparison.Fused
