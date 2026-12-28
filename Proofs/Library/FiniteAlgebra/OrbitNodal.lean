import XXZ.PhaseThreeOrbitDerivative
import Mathlib.LinearAlgebra.Lagrange

/-! The nodes of a full orbit give the complete fibre of Z.
Step 60 finitebranch (7), third identity. -/
noncomputable section
open Polynomial Complex Lagrange Finset
open scoped Real
namespace XXZ.Step60.Fusion
open Step37 FcWronskian

variable {m : ℕ} {x : Fin m → ℂ} {z : ℂ}

theorem orbit_nodal (hm : 0 < m) (hx : Function.Injective x)
    (h : ∀ i,(orbitZ m).eval (x i) = z) :
    nodal univ x = orbitZ m - C z := by
  obtain ⟨hM,hD⟩ := orbitZ_monic hm
  have hz : (C z).degree < (orbitZ m).degree :=
    degree_lt_degree (by rw [natDegree_C,hD];exact hm)
  refine eq_of_degree_le_of_eval_index_eq univ hx.injOn ?_ ?_ ?_ ?_
  · exact degree_nodal.le
  · rw [degree_nodal,degree_sub_eq_left_of_degree_lt hz,degree_eq_natDegree hM.ne_zero,hD,
      card_univ,Fintype.card_fin]
  · exact nodal_monic.trans (hM.sub_of_left hz).symm
  intro i hi
  rw [eval_nodal_at_node hi,eval_sub,h i,eval_C,sub_self]

theorem derivative_ne (hm : 0 < m) (hx : Function.Injective x)
    (h : ∀ i,(orbitZ m).eval (x i) = z) (i : Fin m) :
    (derivative (orbitZ m)).eval (x i) ≠ 0 := by
  have he := nodalWeight_ne_zero hx.injOn (mem_univ i)
  rw [nodalWeight_eq_eval_derivative_nodal (mem_univ i),orbit_nodal hm hx h,
    derivative_sub,derivative_C,sub_zero] at he
  intro e;rw [e,inv_zero] at he;exact he rfl

theorem orbit_pole (hm : 0 < m) (hx : Function.Injective x)
    (h : ∀ i,(orbitZ m).eval (x i) = z) (hz : z ≠ (orbitZ m).eval (-1)) :
    ∑ i, 1 / ((1+x i) * (derivative (orbitZ m)).eval (x i)) =
      1 / (z - (orbitZ m).eval (-1)) := by
  have hn : ∀ i ∈ univ, (-1:ℂ) ≠ x i := by
    intro i _ e
    exact hz ((h i).symm.trans (congrArg (fun v => (orbitZ m).eval v) e.symm))
  have hs : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  have ht := eval_interpolate_not_at_node (1 : Fin m → ℂ) hn
  rw [interpolate_one hx.injOn hs,eval_one,orbit_nodal hm hx h,eval_sub,eval_C] at ht
  apply (eq_div_iff (sub_ne_zero.mpr hz)).mpr
  rw [← neg_sub, mul_neg,mul_comm,← mul_neg]
  refine Eq.trans ?_ ht.symm
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [nodalWeight_eq_eval_derivative_nodal hi,orbit_nodal hm hx h,derivative_sub,
    derivative_C,sub_zero,one_div,mul_inv,show -1-x i = -(1+x i) by ring,inv_neg,Pi.one_apply]
  ring

theorem orbit_slope (hm : 0 < m) (hx : Function.Injective x)
    (h : ∀ i,(orbitZ m).eval (x i) = z) :
    ∑ i, (orbitB m).eval (x i) / (derivative (orbitZ m)).eval (x i) = 1 := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he (i : Fin m) :
      (orbitB m).eval (x i) / (derivative (orbitZ m)).eval (x i) = (m:ℂ)⁻¹ := by
    rw [div_eq_iff (derivative_ne hm hx h i),orbit_derivative,eval_mul,eval_C,inv_mul_cancel_left₀ hn]
  simp [he,hn]

end XXZ.Step60.Fusion

