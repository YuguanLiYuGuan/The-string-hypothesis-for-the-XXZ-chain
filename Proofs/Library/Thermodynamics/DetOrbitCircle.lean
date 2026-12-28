import XXZ.PhaseFourDetOrbitRadius

/-! Step 65 orbit §2 (6), in the variable w=exp(2v).
The substitution agrees with PhaseThreePrimitiveCentered.centered_eval.
Factoring over the roots keeps the transformed polynomial monic. -/
noncomputable section
open Polynomial
namespace XXZ.Step65.Orbits.Annulus

def x (w : ℂ) := (w+w⁻¹-2)/4

def factor (u : ℂ) : ℂ[X] := C 1 * X^2 + C (-(2+4*u)) * X + C 1

theorem factor_monic (u : ℂ) : (factor u).Monic :=
  leadingCoeff_quadratic (by norm_num)

theorem factor_eval (u : ℂ) {w : ℂ} (hw : w ≠ 0) :
    (factor u).eval w = 4*w*(x w-u) := by
  simp only [factor,eval_add,eval_mul,eval_pow,eval_X,eval_C,x]
  field_simp
  ring

theorem lift_eval (u : Multiset ℂ) {w : ℂ} (hw : w ≠ 0) :
    (u.map factor).prod.eval w = (4*w)^u.card * (u.map (x w-·)).prod := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,eval_mul,factor_eval _ hw,ih,Multiset.card_cons,
      pow_succ,Multiset.map_cons,Multiset.prod_cons]
    ring

theorem circle {R : ℂ[X]} (hr : R.Monic) :
    ∃ t ∈ Set.Icc (32:ℝ) 40, ∀ w : ℂ, ‖w‖ = t →
      1 ≤ (160:ℝ)^R.natDegree * ‖R.eval (x w)‖ := by
  have hm := monic_multiset_prod_of_monic R.roots factor (fun i _ => factor_monic i)
  obtain ⟨t,ht,he⟩ := monic_circle hm
  refine ⟨t,ht,fun w hw => ?_⟩
  have hw' : w ≠ 0 := norm_pos_iff.mp (by linarith [ht.1])
  have hp := IsAlgClosed.splits R
  specialize he w hw
  rw [lift_eval R.roots hw',←hp.natDegree_eq_card_roots,
    ←hp.eval_eq_prod_roots_of_monic hr,norm_mul,norm_pow,norm_mul,hw] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (by linarith [ht.1]))
  norm_num
  linarith [ht.2]

end XXZ.Step65.Orbits.Annulus
