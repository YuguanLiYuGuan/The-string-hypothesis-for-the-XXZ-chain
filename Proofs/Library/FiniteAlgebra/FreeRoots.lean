import XXZ.PhaseThreeFreePoint
import XXZ.PhaseThreeFreeRatio

/-! Step 60, free point §§1,5,6. Values and spectral derivatives in
(8) from the Slater eigenpolynomials, including the removable pole.
The ratio is in w coordinates, as in the sign-product estimates. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step60.Free
open Step33 Step34 Step37 Step61.Fixed Step61.Fixed.OddPower
variable {n : ℕ} {p : Pairing n} {a : Fin (2*n)} {z : ℂ}

def eigenC (p : Pairing n) (w : Word n) := (freeEigen p w).map Complex.ofRealHom
def signedNode (p : Pairing n) (a : Fin (2*n)) := -2 / (node p a : ℂ)
def singleValue (n : ℕ) (z : ℂ) := vacuumSlope n z * (2*(1+z^2)) / ((z^2-1)/z)

namespace SpectralPoint

private def D (p : Pairing n) (i : Fin (2*n)) : ℂ[X] := 1 + X^2 - C (node p i : ℂ) * X
private def N (p : Pairing n) (i : Fin (2*n)) : ℂ[X] := 1 + X^2 + C (node p i : ℂ) * X

private theorem eigen_factor (p : Pairing n) (w : Word n) :
    eigenC p w * (∏ i ∈ singles p w, D p i) =
      vacuumC n * (∏ i ∈ singles p w, N p i) := by
  have e := congrArg (Polynomial.map Complex.ofRealHom) (freeEigen_factor p w)
  simpa only [D,N,eigenC,vacuumC,numerator,denominator,Polynomial.map_prod,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_pow,Polynomial.map_one,map_C,map_X,Complex.ofRealHom_eq_coe] using e

private theorem D_zero (h : SpectralPoint p a z) (i : Fin (2*n)) :
    (D p i).eval z = 0 ↔ i = a := by
  simp only [D,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_one,
    h.node_eq,sub_eq_zero,mul_left_inj' h.ne,Complex.ofReal_inj,(node_injective p).eq_iff]
  exact eq_comm

private theorem N_zero (h : SpectralPoint p a z) (i : Fin (2*n)) :
    (N p i).eval z = 0 ↔ i = partner p a := by
  have he : (N p i).eval z = (D p (partner p i)).eval z := by
    rw [N,D,node_partner,Complex.ofReal_neg,C_neg,neg_mul,sub_neg_eq_add]
  rw [he,h.D_zero]
  constructor
  · intro e
    rw [←e,partner_partner]
  · intro e
    rw [e,partner_partner]

private theorem node_ne (p : Pairing n) (a : Fin (2*n)) : (node p a : ℂ) ≠ 0 := by
  exact_mod_cast node_ne_zero p a

private theorem ND (h : SpectralPoint p a z) (i : Fin (2*n)) :
    (N p i).eval z / (D p i).eval z = ratio (signedNode p i) (signedNode p a) := by
  simp only [D,N,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_one,h.node_eq]
  have hi := node_ne p i
  have ha := node_ne p a
  rw [← add_mul,←sub_mul,mul_div_mul_right _ _ h.ne,ratio,signedNode,signedNode]
  rw [show -2/(node p i:ℂ) + -2/(node p a:ℂ) =
      ((node p a:ℂ) + node p i) * (-2/((node p i:ℂ)*node p a)) by field_simp; ring,
      show -2/(node p i:ℂ) - -2/(node p a:ℂ) =
      ((node p a:ℂ) - node p i) * (-2/((node p i:ℂ)*node p a)) by field_simp; ring]
  exact (mul_div_mul_right _ _ (div_ne_zero (by norm_num) (mul_ne_zero hi ha))).symm

private theorem prod_D_ne (h : SpectralPoint p a z) {s : Finset (Fin (2*n))} (ha : a ∉ s) :
    (∏ i ∈ s, (D p i).eval z) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  rw [Ne,h.D_zero]
  exact fun e => ha (e ▸ hi)

private theorem ratios (h : SpectralPoint p a z) (s : Finset (Fin (2*n))) :
    (∏ i ∈ s, ratio (signedNode p i) (signedNode p a)) =
      (∏ i ∈ s, (N p i).eval z) / (∏ i ∈ s, (D p i).eval z) := by
  simp only [← h.ND, prod_div_distrib]

theorem ratios_ne (h : SpectralPoint p a z) {s : Finset (Fin (2*n))}
    (ha : a ∉ s) (hb : partner p a ∉ s) :
    (∏ i ∈ s, ratio (signedNode p i) (signedNode p a)) ≠ 0 := by
  rw [h.ratios]
  refine div_ne_zero (prod_ne_zero_iff.mpr ?_) (h.prod_D_ne ha)
  intro i hi
  rw [Ne,h.N_zero]
  exact fun e => hb (e ▸ hi)

theorem eval_zero_of_not_mem (h : SpectralPoint p a z) (w : Word n)
    (ha : a ∉ singles p w) : (eigenC p w).eval z = 0 := by
  have e := congrArg (eval z) (eigen_factor p w)
  simp only [eval_mul,eval_prod,h.vac_zero,zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_right (h.prod_D_ne ha)

theorem derivative_of_not_mem (h : SpectralPoint p a z) (w : Word n)
    (ha : a ∉ singles p w) :
    (derivative (eigenC p w)).eval z =
      vacuumSlope n z * ∏ i ∈ singles p w, ratio (signedNode p i) (signedNode p a) := by
  have e := congrArg (fun P => (derivative P).eval z) (eigen_factor p w)
  simp only [derivative_mul,eval_add,eval_mul,eval_prod,h.vac_zero,h.vac_slope,
    h.eval_zero_of_not_mem w ha,zero_mul,add_zero] at e
  rw [h.ratios,←mul_div_assoc,eq_div_iff (h.prod_D_ne ha)]
  exact e

theorem derivative_zero_of_partner (h : SpectralPoint p a z) (w : Word n)
    (hb : partner p a ∈ singles p w) : (derivative (eigenC p w)).eval z = 0 := by
  have ha : a ∉ singles p w := fun e => sep_singles_partner p w a e hb
  rw [h.derivative_of_not_mem w ha,h.ratios,prod_eq_zero hb ((h.N_zero _).mpr rfl),
    zero_div,mul_zero]

theorem derivative_ne_of_pair (h : SpectralPoint p a z) (w : Word n)
    (ha : a ∉ singles p w) (hb : partner p a ∉ singles p w) :
    (derivative (eigenC p w)).eval z ≠ 0 := by
  rw [h.derivative_of_not_mem w ha]
  exact mul_ne_zero h.vac_slope_ne (h.ratios_ne ha hb)

private theorem D_diff (h : SpectralPoint p a z) :
    (derivative (D p a)).eval z = (z^2-1)/z := by
  simp only [D,map_sub,map_add,derivative_mul,derivative_C,derivative_one,
    derivative_X_sq,derivative_X,zero_add,zero_mul,mul_one,eval_sub,eval_mul,
    eval_C,eval_X,eq_div_iff h.ne]
  linear_combination h.node_eq

theorem singleValue_ne (h : SpectralPoint p a z) : singleValue n z ≠ 0 := by
  have h₂ : (2:ℂ) ≠ 0 := by norm_num
  rw [singleValue,h.node_eq]
  exact div_ne_zero (mul_ne_zero h.vac_slope_ne (mul_ne_zero h₂ (mul_ne_zero (node_ne p a) h.ne)))
    (div_ne_zero h.denom_ne h.ne)

theorem eval_of_mem (h : SpectralPoint p a z) (w : Word n)
    (ha : a ∈ singles p w) : (eigenC p w).eval z = singleValue n z *
    ∏ i ∈ (singles p w).erase a, ratio (signedNode p i) (signedNode p a) := by
  have hN : (N p a).eval z = 2*(1+z^2) := by
    simp only [N,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one,h.node_eq,two_mul]
  have e := eigen_factor p w
  rw [←mul_prod_erase _ (D p) ha,←mul_prod_erase _ (N p) ha] at e
  have e' := congrArg (fun P => (derivative P).eval z) e
  simp only [derivative_mul,eval_add,eval_mul,eval_prod,h.vac_zero,h.vac_slope,
    (h.D_zero a).mpr rfl,h.D_diff,hN,zero_mul,mul_zero,add_zero,zero_add] at e'
  have hD := h.prod_D_ne (notMem_erase a (singles p w))
  rw [singleValue,h.ratios,div_mul_div_comm,eq_div_iff (mul_ne_zero (div_ne_zero h.denom_ne h.ne) hD)]
  simpa only [mul_assoc] using e'

theorem eval_ne_iff (h : SpectralPoint p a z) (w : Word n) :
    (eigenC p w).eval z ≠ 0 ↔ a ∈ singles p w := by
  refine ⟨fun hn => Classical.byContradiction fun ha => hn (h.eval_zero_of_not_mem w ha), fun ha => ?_⟩
  rw [h.eval_of_mem w ha]
  exact mul_ne_zero h.singleValue_ne (h.ratios_ne (notMem_erase _ _)
    (fun he => sep_singles_partner p w a ha (mem_of_mem_erase he)))

end SpectralPoint
end XXZ.Step60.Free
