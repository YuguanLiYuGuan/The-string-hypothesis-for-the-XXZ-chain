import XXZ.PhaseFourDetGramWeighted
import XXZ.PhaseFourMinorBridge

/-! The endpoint factors and the interpolation estimates give all
coordinate bounds except the global Jacobian and the compressed product.
The two center lists are allowed to use independent permutations. -/
noncomputable section
open Matrix Polynomial Finset Real
namespace XXZ.Step70.Volume
open Step68.Shift
variable {n q b p a : ℕ} {A B C B₀ l M : ℝ}

namespace Window
variable {w : Window n q b p a} {g : Fin q → ℝ}

def weight (w : Window n q b p a) (g : Fin q → ℝ) (j : Fin (2*q)) :=
  g (inputOrder q j).1 + g (w.enum j).1

namespace Weights
variable (s : w.Weights g A)
include s

theorem transfer_bound (i : Fin q) :
    ‖w.t i‖ ≤ (basePrice A g i^n)^5 ∧ ‖motion w.speed w.t' i‖ ≤ (basePrice A g i^n)^5 := by
  have ht : ∀ j, ‖w.T.coeff j‖ ≤ basePrice A g i^n := fun j => (s.coeff j).trans (s.constant i)
  obtain ⟨ha,hb⟩ := transfer_eval s.degree (s.base_one i) (s.variable_bound i
    (u:=w.v i) rfl).1 (s.n_le i) ht
  have hh := one_le_pow₀ (s.base_one i) (n:=n)
  refine ⟨ha.trans (pow_le_pow_right₀ hh (by decide)),?_⟩
  rw [motion,norm_mul,norm_neg]
  have h₀ := zero_le_one.trans hh
  exact (mul_le_mul hb (s.speed_bound i) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem source (j : Fin (2*q)) (i : Fin (n+n)) :
    ‖w.sourceMatrix i j‖ ≤ (basePrice A g (inputOrder q j).1^n)^7 := by
  let k := (inputOrder q j).1
  have hc := s.constant k
  have hq : (q:ℝ) ≤ n := by exact_mod_cast (show q ≤ n by have := w.count;omega)
  have hb : (b:ℝ) ≤ n := by exact_mod_cast (show b ≤ n by have := w.count;omega)
  have hr := (factorCost_le w.r).trans ((exp_le_exp.mpr (show b+omittedSum w.r ≤ A*n by
    linarith only [hb,s.outside])).trans hc)
  have hf := (factorCost_le w.root).trans ((exp_le_exp.mpr (show q+omittedSum w.root ≤ A*n by
    linarith only [hq,s.selected])).trans hc)
  exact source_cost w.r s.injective w.speed w.t w.t' (one_le_pow₀ (s.base_one k))
    (hq.trans (s.n_le k)) hr hf (w.ui i) j (s.speed_bound k)
    ((s.denominator k).trans hc) (s.transfer_bound k).1 (s.transfer_bound k).2

theorem target (j : Fin (2*q)) (i : Fin (n+n)) :
    ‖w.targetMatrix j i‖ ≤ (basePrice A g (w.enum j).1^n)^7 := by
  let G := fun j => (basePrice A g (w.enum j).1^n)^4
  let x := fun j => (normalize w.cvals * evaluate w.yvals (2*b)) j (w.vi i)
  have hx (j) : ‖x j‖ ≤ G j := by
    let k := w.enum j
    have hu : (w.v k.1 + if k.2 then w.η/2 else -(w.η/2)).re=(w.v k.1).re := by
      split <;> simp [s.imag]
    obtain ⟨ha,hb⟩ := s.variable_bound k.1 hu
    exact normalized_cost w.yvals n b w.count j (w.vi i) (s.base_one k.1) ha hb
  have he (k : Fin p) : G (w.pairs (.inl (.inl k)))=G (w.pairs (.inl (.inr k))) := by
    simp only [G,basePrice,s.pairSame k]
  have hm := mix_bound w.pairs w.γ G s.pairSmall he x hx j
  apply le_trans hm
  have hl := s.base_one (w.enum j).1
  have hb := (s.base_large (w.enum j).1).trans (le_self_pow₀ hl (Nat.ne_of_gt s.npos))
  have hh := one_le_pow₀ hl (n:=n)
  unfold G
  apply (mul_le_mul_of_nonneg_right hb (pow_nonneg (zero_le_one.trans hh) 4)).trans
  rw [←pow_succ']
  exact pow_le_pow_right₀ hh (by decide)

theorem bound {j : Fin (2*q)} (hC : 7*A ≤ C) (hB : 0 ≤ B)
    (i : Fin q) (hi : g i ≤ w.weight g j) :
    (basePrice A g i^n)^7 ≤ poly B n * price C n * exp (C*n*w.weight g j) := by
  have ha : 0 ≤ A := by linarith only [s.floor]
  have hc : 0 ≤ C := by linarith only [ha,hC]
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast s.npos
  have hp : 1 ≤ poly B n*price C n := by
    unfold poly price
    exact one_le_mul_of_one_le_of_one_le
      (one_le_exp_iff.mpr (mul_nonneg hB (log_nonneg hn)))
      (one_le_exp_iff.mpr (by positivity))
  apply le_trans _ (le_mul_of_one_le_left (exp_pos _).le hp)
  rw [basePrice,←exp_nat_mul,←exp_nat_mul,exp_le_exp]
  push_cast
  have hg : 0 ≤ g i := zero_le_one.trans (s.one i)
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (show 0 ≤ C*n by positivity))
  exact le_trans (le_of_eq (show 7*(n*(A*g i))=7*A*(n*g i) by ring))
    ((mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (by ring))

theorem coordinates {J I : Matrix (Fin (n+n)) (Fin (n+n)) ℂ}
    (hC : 7*A ≤ C) (hB : 0 ≤ B) (h₀ : 195*B₀ ≤ B)
    (r : w.Regular l M (poly B₀ n)) (he : w.Equations)
    (hJ : Entry J (price C n * price C n)) (hi : J*I=1)
    (hI : Entry I (price C n * price C n))
    (hA : Entry (w.targetMatrix*J*w.sourceMatrix) (poly B n * poly B n)) :
    Coordinates n b C B (w.weight g) J w.sourceMatrix w.targetMatrix := by
  obtain ⟨hu,hv,hu',hv'⟩ := interpolation_estimates r he
  have ht : scale (195*B₀) n ≤ scale B n := by
    unfold scale
    have h : 0 ≤ log n := log_nonneg (by exact_mod_cast s.npos)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg _)) h)
  have hg (i) := zero_le_one.trans (s.one i)
  refine ⟨by simp [two_mul],by simp;have := w.count;omega,
    fun i => add_nonneg (hg _) (hg _),hJ,hA,?_,?_,
    ⟨I,w.left,w.right,hi,hu,hv,hI,fun i j => (hu' i j).trans ht,
      fun i j => (hv' i j).trans ht⟩⟩
  · exact fun i j => (s.target i j).trans (s.bound hC hB _ (le_add_of_nonneg_left (hg _)))
  · exact fun i j => (s.source j i).trans (s.bound hC hB _ (le_add_of_nonneg_right (hg _)))

end Weights
end Window
end XXZ.Step70.Volume
