import XXZ.PhaseFourDetFixedScaleData

noncomputable section
open Polynomial Matrix Finset Real
namespace XXZ.Step68.Selected
open Step68.Shift Step70.Volume
variable {n M q b p a : ℕ} {l L K H : ℝ} {w : Window M q b p a}

theorem equation_at (he : Equations w n) (i : Fin q) (e : Bool) :
    c w n (w.enum.symm (i,e)) =
    -w.t i * ((1+y w.η (w.v i) e)*(w.Q₀*omitted w.v i).eval (z w.η (w.v i) e)) := by
  rw [c,Window.yvals,Function.comp_apply,Equiv.apply_symm_apply,values]
  exact he i e

theorem denominator_identity (he : Equations w n) (i : Fin q) (e : Bool) :
    denominator w.yvals (w.enum.symm (i,e)) *
      (-w.t i*(1+y w.η (w.v i) e)*w.Q₀.eval (z w.η (w.v i) e)) =
      difference w.η (w.v i) e * denominator w.root i * c w n (w.enum.symm (i,e)) := by
  rw [Window.yvals,denominator_shift,equation_at he,eval_mul,Window.root]
  ring

theorem denominator_inverse (he : Equations w n) (hr : Function.Injective w.root)
    (hg : gap w.η w.v ≠ 0) (hc : center w.η w.v ≠ 0) (i : Fin q) (e : Bool) :
    (denominator w.yvals (w.enum.symm (i,e)))⁻¹ =
    (-w.t i*(1+y w.η (w.v i) e)*w.Q₀.eval (z w.η (w.v i) e)) *
    ((difference w.η (w.v i) e)⁻¹ * (denominator w.root i)⁻¹ *
      (c w n (w.enum.symm (i,e)))⁻¹) := by
  have ht : difference w.η (w.v i) e ≠ 0 := by
    rw [←norm_ne_zero_iff,difference_norm]
    exact prod_ne_zero_iff.mp hg i (mem_univ i)
  have hd := denominator_ne hr i
  have hz := c_ne hc n (w.enum.symm (i,e))
  apply inv_eq_of_mul_eq_one_right
  rw [←mul_assoc,denominator_identity he]
  simp only [←mul_inv, mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero ht hd) hz)]

theorem denominator_bound {H : ℝ} (hH : 1 ≤ H) (he : Equations w n)
    (hr : Function.Injective w.root) (hg : gap w.η w.v ≠ 0) (hc : center w.η w.v ≠ 0)
    (ht : ∀ i, ‖w.t i‖ ≤ H) (hy : ∀ i e, ‖1+y w.η (w.v i) e‖ ≤ H)
    (hQ : ∀ i e, ‖w.Q₀.eval (z w.η (w.v i) e)‖ ≤ H)
    (hd : ∀ i, ‖(y w.η (w.v i) true-y w.η (w.v i) false)⁻¹‖ ≤ H)
    (hf : ∀ i, ‖(denominator w.root i)⁻¹‖ ≤ H) (hz : ∀ j, ‖(c w n j)⁻¹‖ ≤ H)
    (j : Fin (2*q)) : ‖(denominator w.yvals j)⁻¹‖ ≤ H^6 := by
  have h₀ := zero_le_one.trans hH
  obtain ⟨⟨i,e⟩,rfl⟩ := w.enum.symm.surjective j
  rw [denominator_inverse he hr hg hc]
  simp only [norm_mul,norm_neg,norm_inv,difference_norm]
  simp only [norm_inv] at hd hf hz
  rw [show H^6=H*H*H*(H*H*H) by ring]
  exact mul_le_mul
    (mul_le_mul (mul_le_mul (ht i) (hy i e) (norm_nonneg _) h₀)
      (hQ i e) (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul (hd i) (hf i) (by positivity) h₀)
      (hz _) (by positivity) (by positivity))
    (by positivity) (by positivity)

end XXZ.Step68.Selected

end

noncomputable section
open Polynomial Matrix Finset Real
namespace XXZ.Step68.Selected
open Step68.Shift Step70.Volume
variable {n M q b p a : ℕ} {l L K H : ℝ} {w : Window M q b p a}

theorem mul_right (hγ : ∀ i, w.γ i ≠ 0) (hy : Function.Injective w.yvals)
    (hc : ∀ i, c w n i ≠ 0) : output w n*back w n=1 := by
  rw [back,output,submatrix_mul_equiv,target_restore w.pairs hγ _ hy hc]
  simp

theorem right_bound (hK : 1 ≤ K) (hH : 1 ≤ H) (hγ : ∀ i, ‖(w.γ i)⁻¹‖ ≤ H)
    (hy : ∀ i, 1+‖w.yvals i‖ ≤ K) (hc : ∀ i, ‖c w n i‖ ≤ H)
    (hd : ∀ i, ‖(denominator w.yvals i)⁻¹‖ ≤ H) :
    Entry (back w n) ((↑(2*q):ℝ) * ((K^(2*q)*H*H)*H)) :=
  fun i j => restore_bound w.pairs hK hH hγ (2*b) hy hc hd (w.vi i) j

namespace Bounds
variable (s : w.Separation K H) (hcost : ∀ j, ‖c w n j‖ ≤ H ∧ ‖(c w n j)⁻¹‖ ≤ H)
include s hcost

theorem transfer_inverse (he : Equations w n) (hc : center w.η w.v ≠ 0) (i : Fin q) :
    ‖(w.t i)⁻¹‖ ≤ H^5 := by
  let j := w.enum.symm (i,true)
  refine (reciprocal_estimate (z:=w.t i) 4 (c_ne hc n j)
    s.base_one (hcost j).2 ?_).2
  have hH := zero_le_one.trans s.base_one
  unfold j
  rw [equation_at he,eval_mul,norm_mul,norm_neg,norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (mul_le_mul (s.upper_y i true) (mul_le_mul (s.upper_Q i true) (s.upper_omit i)
    (norm_nonneg _) (by positivity)) (by positivity) hH).trans
  exact le_of_eq (by ring)

theorem pair_inverse (he : Equations w n) (hc : center w.η w.v ≠ 0) (l : Fin p) :
    w.γ l ≠ 0 ∧ ‖(w.γ l)⁻¹‖ ≤ H^7 := by
  obtain ⟨i,j,hij,hg⟩ := s.pairs l
  let k := w.enum.symm (i,true)
  refine reciprocal_estimate 6 (c_ne hc n k) s.base_one (hcost k).2 ?_
  have hH := zero_le_one.trans s.base_one
  unfold k
  rw [equation_at he,eval_mul,norm_mul,norm_neg,norm_mul,norm_mul,hg]
  apply (mul_le_mul (s.transfer i) (mul_le_mul (s.upper_y i true)
    (mul_le_mul (s.upper_Q i true) (s.shortened i j hij) (norm_nonneg _) (by positivity))
    (by positivity) hH) (by positivity) hH).trans
  exact le_of_eq (by ring)

theorem lower_y (he : Equations w n) (hr : Function.Injective w.root)
    (hg : Step68.Shift.gap w.η w.v ≠ 0) (hc : center w.η w.v ≠ 0) (j : Fin (2*q)) :
    ‖(denominator w.yvals j)⁻¹‖ ≤ H^12 := by
  have h₁ : H ≤ H^2 := le_self_pow₀ s.base_one (by decide)
  rw [show 12=2*6 by decide,pow_mul]
  exact denominator_bound (s.base_one.trans h₁) he hr hg hc
    (fun i => (s.transfer i).trans h₁) (fun i e => (s.upper_y i e).trans h₁)
    s.upper_Q (fun i => (s.gap i).trans h₁) (fun i => (s.lower_R i).trans h₁)
    (fun j => (hcost j).2.trans h₁) j

theorem input (he : Equations w n) (hr : Function.Injective w.root)
    (hg : Step68.Shift.gap w.η w.v ≠ 0) (hc : center w.η w.v ≠ 0) :
    w.left*w.sourceMatrix=1 ∧ Entry w.left (H^39) := by
  obtain ⟨ht,_,_,_⟩ := necessary w.v w.Q₀ hc he
  refine ⟨w.left_mul hr (fun i => (s.lower_slope hr hg i).1) ht,?_⟩
  have h₀ := zero_le_one.trans s.base_one
  have h₁ := le_self_pow₀ s.base_one (show 5≠0 by decide)
  have h₂ : H^3 ≤ H^5 := pow_le_pow_right₀ s.base_one (by decide)
  have hb := w.left_bound s.one (s.base_one.trans h₁) s.roots
    (fun i => (s.lower_slope hr hg i).2.trans h₂) (transfer_inverse s hcost he hc)
    (fun i => (s.motion i).trans h₁)
  intro i j
  apply (hb i j).trans
  calc
    _ ≤ (H^5)^3 * H := mul_le_mul_of_nonneg_left s.power (by positivity)
    _ = H^16 := by ring
    _ ≤ _ := pow_le_pow_right₀ s.base_one (by decide)

theorem output_inverse (he : Equations w n) (hr : Function.Injective w.root)
    (hg : Step68.Shift.gap w.η w.v ≠ 0) (hc : center w.η w.v ≠ 0) :
    output w n*back w n=1 ∧ Entry (back w n) (H^39) := by
  obtain ⟨_,_,_,hs⟩ := necessary w.v w.Q₀ hc he
  have hγ := pair_inverse s hcost he hc
  refine ⟨mul_right (fun i => (hγ i).1) (shifted_injective w.enum hr hg hs) (c_ne hc n),?_⟩
  have h₀ := zero_le_one.trans s.base_one
  have h₁ := le_self_pow₀ s.base_one (show 12≠0 by decide)
  have h₂ : H^7 ≤ H^12 := pow_le_pow_right₀ s.base_one (by decide)
  have hb := right_bound s.one (s.base_one.trans h₁) (fun i => (hγ i).2.trans h₂)
    (fun i => s.yvals (w.enum i).1 (w.enum i).2)
    (fun i => (hcost i).1.trans h₁) (lower_y s hcost he hr hg hc)
  have ht : K^(2*q) ≤ H^2 := by
    rw [Nat.mul_comm 2,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans s.one) _) s.count_q 2
  have hq : (↑(2*q):ℝ) ≤ H := by
    have hf : (q:ℝ) ≤ M := by exact_mod_cast (show q ≤ M by have := w.count;omega)
    push_cast
    exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans s.card
  intro i j
  apply (hb i j).trans
  have hk₀ := zero_le_one.trans s.one
  calc
    _ ≤ H * ((H^2*H^12*H^12)*H^12) := by gcongr
    _ = _ := by ring


end Bounds

namespace Data
variable (r : Data w n l L K)
include r

theorem inverses :
    w.left*w.sourceMatrix=1 ∧ output w n*back w n=1 ∧
    Entry w.left ((K^n)^195) ∧ Entry (back w n) ((K^n)^195) := by
  obtain ⟨hl,hl'⟩ := Bounds.input r.separation (r.c_bound n le_rfl)
    r.equation r.injective r.gap_ne r.center_ne
  obtain ⟨hr,hr'⟩ := Bounds.output_inverse r.separation (r.c_bound n le_rfl)
    r.equation r.injective r.gap_ne r.center_ne
  rw [show 195=5*39 by decide,pow_mul]
  exact ⟨hl,hr,hl',hr'⟩

end Data

end XXZ.Step68.Selected
