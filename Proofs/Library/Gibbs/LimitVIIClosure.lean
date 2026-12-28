import AnnalsGibbs.LimitVIIPhysical
import AnnalsGibbs.FactorClosure

/-! Every nonzero coefficient vector determines a point in the periodic
projective closure. At scale zero the degree may drop. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
set_option maxHeartbeats 850000
variable {L M : ℕ} {l : List (Fin L)}

def products (M : ℕ) (z : ℂ) : Set (Fin (M+1) → ℂ) :=
  {q | ∃ (d : ℂ) (_ : d ≠ 0) (v : Fin M → ℂ), ∀ w : ℂ,
    (∑ j, (s z (w/2)^j.val * c z (w/2)^(M-j.val)) * q j) =
      d * ∏ i, s z (w/2 - v i)}

theorem products_zero (q : Fin (M+1) → ℂ) : q ∈ closure (products M 0) := by
  let f := fun (t : ℂ) (j : Fin (M+1)) => q j + if j = Fin.last M then t else 0
  have hc : Continuous f := by
    apply continuous_pi
    intro j
    dsimp only [f]
    split <;> fun_prop
  have ht : Tendsto f (𝓝[≠] 0) (𝓝 q) := by
    have h : f 0 = q := by funext j; simp [f]
    rw [← h]
    exact hc.continuousAt.continuousWithinAt
  apply mem_closure_of_tendsto ht
  filter_upwards [perturbed_ne (q (Fin.last M)) 1 one_ne_zero] with t ht'
  have hn : f t (Fin.last M) ≠ 0 := by simpa [f] using ht'
  obtain ⟨x,hx⟩ := roots_coeff (f t) hn
  refine ⟨_,hn,x,fun w => ?_⟩
  simp only [s_zero,c_zero,id_eq,one_pow,mul_one]
  rw [← hx]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

def scale (z : ℂ) (q : Fin (M+1) → ℂ) (j : Fin (M+1)) := z^j.val * q j

theorem scale_products {z : ℂ} (hz : z ≠ 0) :
    Set.MapsTo (scale z) (finiteProducts M) (products M z) := by
  intro q hq
  obtain ⟨d,hd,v,hv⟩ := hq
  refine ⟨d*z^M,mul_ne_zero hd (pow_ne_zero _ hz),fun i => v i / z,fun w => ?_⟩
  have hp (i : Fin M) : s z (w/2 - v i / z) = z⁻¹ * sinh (z*w/2 - v i) := by
    rw [s_ne hz,mul_sub,mul_div_cancel₀ _ hz,← mul_div_assoc]
  simp_rw [hp]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← mul_assoc,mul_assoc d,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hz),mul_one,← hv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [scale,s_ne hz,c,← mul_div_assoc,mul_pow,inv_pow]
  field_simp

theorem products_closure (z : ℂ) (q : Fin (M+1) → ℂ) : q ∈ closure (products M z) := by
  by_cases hz : z = 0
  · rw [hz]; exact products_zero _
  have hc : Continuous (scale (M := M) z) := by unfold scale; fun_prop
  have h := (scale_products hz).closure hc (projective_closure (scale z⁻¹ q))
  have he : scale z (scale z⁻¹ q) = q := by
    funext j
    simp only [scale,← mul_assoc,← mul_pow,mul_inv_cancel₀ hz,one_pow,one_mul]
  rwa [he] at h

#print axioms products_zero
#print axioms scale_products
#print axioms products_closure
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
end
