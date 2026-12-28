import XXZ.PhaseFourDetGramNeighbor
import XXZ.PhaseFourDetGramRate

/-! Step70_det §4.1. Left and right inverses in exactly the matrix
order of Volume.Conditions. The same scalar price H^39 suffices for both. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step70.Volume
open Step68.Shift
variable {n q b p a : ℕ} {K H : ℝ}

namespace Window
variable {w : Window n q b p a}

theorem speed_ne (hg : Step68.Shift.gap w.η w.v ≠ 0) (i : Fin q) : w.speed i ≠ 0 := by
  rw [gap_factor] at hg
  have hh := prod_ne_zero_iff.mp (right_ne_zero_of_mul hg) i (mem_univ i)
  exact div_ne_zero (norm_ne_zero_iff.mp hh) (by norm_num)

namespace Separation
variable (s : w.Separation K H)
include s

theorem lower_Q (i : Fin q) :
    w.Q₀.eval (w.root i) ≠ 0 ∧ ‖(w.Q₀.eval (w.root i))⁻¹‖ ≤ H := by
  refine ⟨?_,(monic_separated s.one w.r (w.root i) (fun j => (s.omitted i j).2)).trans s.count_b⟩
  simp only [Q₀,monicProduct,eval_prod,eval_sub,eval_X,eval_C]
  exact prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (s.omitted i j).1

theorem lower_R (i : Fin q) : ‖(denominator w.root i)⁻¹‖ ≤ H :=
  (denominator_separated s.one i (s.regular i)).trans s.count_q

theorem lower_slope (hr : Function.Injective w.root) (hg : Step68.Shift.gap w.η w.v ≠ 0) (i : Fin q) :
    slope w.Q₀ w.root w.speed i ≠ 0 ∧ ‖(slope w.Q₀ w.root w.speed i)⁻¹‖ ≤ H^3 := by
  have h₀ := zero_le_one.trans s.base_one
  obtain ⟨hQ,hQ'⟩ := s.lower_Q i
  refine ⟨mul_ne_zero hQ (mul_ne_zero (neg_ne_zero.mpr (speed_ne hg i))
    (denominator_ne hr i)),?_⟩
  rw [slope,mul_inv,mul_inv,←neg_inv,norm_mul,norm_mul,norm_neg]
  exact (mul_le_mul hQ' (mul_le_mul (s.speed i) (s.lower_R i) (norm_nonneg _) h₀)
    (by positivity) h₀).trans_eq (by ring)

theorem lower_y (he : w.Equations) (hr : Function.Injective w.root)
    (hg : Step68.Shift.gap w.η w.v ≠ 0) (hc : center w.η w.v ≠ 0) (j : Fin (2*q)) :
    ‖(denominator w.yvals j)⁻¹‖ ≤ H^12 := by
  have h₁ : H ≤ H^2 := le_self_pow₀ s.base_one (by decide)
  rw [show 12=2*6 by decide,pow_mul]
  exact w.denominator_bound (s.base_one.trans h₁) he hr hg hc
    (fun i => (s.transfer i).trans h₁) (fun i e => (s.upper_y i e).trans h₁)
    s.upper_Q (fun i => (s.gap i).trans h₁) (fun i => (s.lower_R i).trans h₁)
    (fun j => (s.cvals j).2.trans h₁) j

theorem input (he : w.Equations) (hr : Function.Injective w.root)
    (hg : Step68.Shift.gap w.η w.v ≠ 0) (hc : center w.η w.v ≠ 0) :
    w.left*w.sourceMatrix=1 ∧ Entry w.left (H^39) := by
  obtain ⟨ht,_,_,_⟩ := necessary w.v w.Q₀ hc he
  refine ⟨w.left_mul hr (fun i => (s.lower_slope hr hg i).1) ht,?_⟩
  have h₀ := zero_le_one.trans s.base_one
  have h₁ := le_self_pow₀ s.base_one (show 5≠0 by decide)
  have h₂ : H^3 ≤ H^5 := pow_le_pow_right₀ s.base_one (by decide)
  have hb := w.left_bound s.one (s.base_one.trans h₁) s.roots
    (fun i => (s.lower_slope hr hg i).2.trans h₂) (s.transfer_inverse he hc)
    (fun i => (s.motion i).trans h₁)
  intro i j
  apply (hb i j).trans
  calc
    _ ≤ (H^5)^3 * H := mul_le_mul_of_nonneg_left s.power (by positivity)
    _ = H^16 := by ring
    _ ≤ _ := pow_le_pow_right₀ s.base_one (by decide)

theorem output (he : w.Equations) (hr : Function.Injective w.root)
    (hg : Step68.Shift.gap w.η w.v ≠ 0) (hc : center w.η w.v ≠ 0) :
    w.targetMatrix*w.right=1 ∧ Entry w.right (H^39) := by
  obtain ⟨_,_,_,hs⟩ := necessary w.v w.Q₀ hc he
  have hγ := s.pair_inverse he hc
  refine ⟨w.mul_right (fun i => (hγ i).1) (shifted_injective w.enum hr hg hs) (w.cvals_ne hc),?_⟩
  have h₀ := zero_le_one.trans s.base_one
  have h₁ := le_self_pow₀ s.base_one (show 12≠0 by decide)
  have h₂ : H^7 ≤ H^12 := pow_le_pow_right₀ s.base_one (by decide)
  have hb := w.right_bound s.one (s.base_one.trans h₁) (fun i => (hγ i).2.trans h₂)
    (fun i => s.yvals (w.enum i).1 (w.enum i).2)
    (fun i => (s.cvals i).1.trans h₁) (s.lower_y he hr hg hc)
  have ht : K^(2*q) ≤ H^2 := by
    rw [Nat.mul_comm 2,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans s.one) _) s.count_q 2
  have hq : (↑(2*q):ℝ) ≤ H := by
    have hf : (q:ℝ) ≤ n := by exact_mod_cast (show q ≤ n by have := w.count;omega)
    push_cast
    exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans s.card
  intro i j
  apply (hb i j).trans
  have hk₀ := zero_le_one.trans s.one
  calc
    _ ≤ H * ((H^2*H^12*H^12)*H^12) := by gcongr
    _ = _ := by ring

end Separation

theorem inverse_estimates {C B : ℝ} (h : w.Geometry C B)
    (s : w.Separation K (scale B n)) :
    w.left*w.sourceMatrix=1 ∧ w.targetMatrix*w.right=1 ∧
    Entry w.left (scale (39*B) n) ∧ Entry w.right (scale (39*B) n) := by
  obtain ⟨he,hr,hc,hη,hs,_,l,M,hl,hm,h₀,h₁,_⟩ := h
  have hg := (w.strip_bound hl hm hη hs h₀ h₁).2.2.1
  obtain ⟨ha,hb⟩ := s.input he hr hg hc
  obtain ⟨hu,hv⟩ := s.output he hr hg hc
  have hf : scale (39*B) n = scale B n ^ 39 := by
    rw [scale,scale,←Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hf]
  exact ⟨ha,hu,hb,hv⟩

end Window
end XXZ.Step70.Volume
