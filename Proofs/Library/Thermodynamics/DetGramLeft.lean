import XXZ.PhaseFourDetGramBalance
import XXZ.PhaseFourMinorLower

/-! Step70_det §4.1. Recover the input increments by evaluation at the
selected roots. The cross term recovers the change of the evaluation
point of T. All bounds are on individual matrix entries. -/
noncomputable section
open Matrix Polynomial Finset
namespace XXZ.Step70.Volume
variable {q b d h : ℕ} {F : ℂ[X]} {r ξ t t' : Fin q → ℂ}

def evaluation (r : Fin q → ℂ) (d h : ℕ) : Matrix (Fin q) (Fin d ⊕ Fin h) ℂ :=
  Matrix.of fun i j => powers d h (r i) j

def denominator (r : Fin q → ℂ) (i : Fin q) := ∏ j ∈ univ.erase i, (r i-r j)
def slope (F : ℂ[X]) (r ξ : Fin q → ℂ) (i : Fin q) :=
  F.eval (r i)*(-ξ i*denominator r i)
def motion (ξ t' : Fin q → ℂ) (i : Fin q) := -t' i*ξ i

theorem root_diagonal (hd : F.natDegree ≤ b) (r ξ : Fin q → ℂ) :
    evaluation r b q * (multiply b q F * differential r ξ) = diagonal (slope F r ξ) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [evaluation,Matrix.of_apply,mul_comm (powers _ _ _ _),input_columns hd,
    diagonal_apply,slope,denominator]
  by_cases h : i=j
  · subst j;simp
  rw [ite_eq_right h,prod_eq_zero (mem_erase.mpr ⟨h,mem_univ i⟩) (sub_self _),mul_zero,mul_zero]

theorem t_diagonal (b : ℕ) (hr : Function.Injective r) (t : Fin q → ℂ) :
    evaluation r q b * fromRows (interpolation r t) (0:Matrix (Fin b) (Fin q) ℂ) =
    diagonal t := by
  rw [←interpolate hr t]
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_sum_type,evaluation,powers,vandermonde_apply]

theorem diagonal_cancel (x : Fin q → ℂ) (hx : ∀ i, x i ≠ 0) :
    diagonal (fun i => (x i)⁻¹) * diagonal x = 1 := by
  rw [diagonal_mul_diagonal]
  simp [hx]

def recoverQ (b : ℕ) (F : ℂ[X]) (r ξ : Fin q → ℂ) :=
  diagonal (fun i => (slope F r ξ i)⁻¹) * evaluation r b q

def recoverT (b : ℕ) (r t : Fin q → ℂ) :=
  diagonal (fun i => (t i)⁻¹) * evaluation r q b

def recover (b : ℕ) (F : ℂ[X]) (r ξ t t' : Fin q → ℂ) :=
  fromBlocks (recoverQ b F r ξ) 0
    (-(diagonal (fun i => (t i)⁻¹) * diagonal (motion ξ t')) * recoverQ b F r ξ)
    (recoverT b r t)

theorem recover_mul (hd : F.natDegree ≤ b) (hr : Function.Injective r)
    (hs : ∀ i, slope F r ξ i ≠ 0) (ht : ∀ i, t i ≠ 0) (t' : Fin q → ℂ) :
    recover b F r ξ t t' * inputMap b F r ξ t t' = 1 := by
  have hq : recoverQ b F r ξ * (multiply b q F * differential r ξ) = 1 := by
    rw [recoverQ,Matrix.mul_assoc,root_diagonal hd,diagonal_cancel _ hs]
  have hm : changeT r ξ t' = interpolation r (motion ξ t') := rfl
  rw [recover,inputMap,source,hm,fromBlocks_multiply,hq,Matrix.mul_assoc _ (recoverQ _ _ _ _),
    hq,recoverT,Matrix.mul_assoc _ (evaluation _ _ _),t_diagonal b hr,
    Matrix.mul_assoc _ (evaluation _ _ _),t_diagonal b hr,diagonal_cancel _ ht]
  simp

theorem evaluation_bound {K : ℝ} (hK : 1 ≤ K) (hr : ∀ i, ‖r i‖ ≤ K) (d h : ℕ) :
    Entry (evaluation r d h) (K^(d+h)) := by
  intro i j
  have ht (k : ℕ) (hk : k ≤ d+h) : ‖r i ^ k‖ ≤ K^(d+h) := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hr i) k).trans (pow_le_pow_right₀ hK hk)
  rcases j with j|j
  · exact ht j.val (by omega)
  · exact ht (d+j.val) (by omega)

theorem recover_bound {K H : ℝ} (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hr : ∀ i, ‖r i‖ ≤ K) (hs : ∀ i, ‖(slope F r ξ i)⁻¹‖ ≤ H)
    (ht : ∀ i, ‖(t i)⁻¹‖ ≤ H) (hm : ∀ i, ‖motion ξ t' i‖ ≤ H) (b : ℕ) :
    Entry (recover b F r ξ t t') (H^3 * K^(b+q)) := by
  have hK₀ : 0 ≤ K := by linarith
  have hH₀ : 0 ≤ H := by linarith
  have hh : H ≤ H^3 := le_self_pow₀ hH (by decide)
  have hq : Entry (recoverQ b F r ξ) (H*K^(b+q)) := by
    intro i j
    rw [recoverQ,diagonal_mul,norm_mul]
    exact mul_le_mul (hs i) (evaluation_bound hK hr b q i j) (norm_nonneg _) hH₀
  have hq' := mul_le_mul_of_nonneg_right hh (show 0 ≤ K^(b+q) by positivity)
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · exact (hq i j).trans hq'
  · simp only [recover,fromBlocks_apply₁₂,Matrix.zero_apply,norm_zero]
    positivity
  · rw [recover,fromBlocks_apply₂₁,Matrix.neg_mul,Matrix.neg_apply,diagonal_mul_diagonal,diagonal_mul,norm_neg,
      norm_mul,norm_mul]
    apply (mul_le_mul (mul_le_mul (ht i) (hm i) (norm_nonneg _) hH₀)
      (hq i j) (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  rw [recover,fromBlocks_apply₂₂,recoverT,diagonal_mul,norm_mul]
  apply (mul_le_mul (ht i) (evaluation_bound hK hr q b i j) (norm_nonneg _) hH₀).trans
  rw [Nat.add_comm q b]
  exact hq'

namespace Window
variable {n p a : ℕ} (w : Window n q b p a)

def left : Matrix (Fin (2*q)) (Fin (n+n)) ℂ :=
  (recover b w.Q₀ w.root w.speed w.t w.t').submatrix (uj q) w.ui

theorem left_mul (hr : Function.Injective w.root) (hs : ∀ i, slope w.Q₀ w.root w.speed i ≠ 0)
    (ht : ∀ i, w.t i ≠ 0) : w.left*w.sourceMatrix=1 := by
  rw [left,sourceMatrix,submatrix_mul_equiv,recover_mul (show w.Q₀.natDegree ≤ b from (monic_product w.r).1.le) hr hs ht]
  simp

theorem left_bound {K H : ℝ} (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hr : ∀ i, ‖w.root i‖ ≤ K) (hs : ∀ i, ‖(slope w.Q₀ w.root w.speed i)⁻¹‖ ≤ H)
    (ht : ∀ i, ‖(w.t i)⁻¹‖ ≤ H) (hm : ∀ i, ‖motion w.speed w.t' i‖ ≤ H) :
    Entry w.left (H^3 * K^n) := by
  intro i j
  have h := recover_bound hK hH hr hs ht hm b (uj q i) (w.ui j)
  rw [show b+q=n from (Nat.add_comm _ _).trans w.count.symm] at h
  exact h

end Window
end XXZ.Step70.Volume
