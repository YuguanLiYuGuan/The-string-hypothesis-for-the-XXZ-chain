import XXZ.PhaseFourDetNodePolynomial
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Step 61, branches §§3.1–3.2. Norm of the first Sylvester
determinant, including multiple roots. -/
noncomputable section
open Polynomial Complex Matrix
open scoped Classical
namespace XXZ.Step61.Pivot
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Step65.Orbits.Nodes
variable {P T Z R : ℂ[X]} {k m n d b r : ℕ}

theorem fibres (hZ : Z.natDegree ≠ 0) (a : ℂ) :
    ((Z - C a).roots.map (T.comp Z).eval).prod = T.eval a ^ Z.natDegree := by
  have hh : Z-C a ≠ 0 := fun h => hZ (by rw [sub_eq_zero.mp h,natDegree_C])
  have hu : (Z-C a).roots.map (T.comp Z).eval =
      (Z-C a).roots.map (fun _ => T.eval a) := by
    apply Multiset.map_congr rfl
    intro x hx
    have he := (mem_roots hh).mp hx
    rw [IsRoot.def,eval_sub,eval_C,sub_eq_zero] at he
    rw [eval_comp,he]
  rw [hu,Multiset.map_const',Multiset.prod_replicate,
    ←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_sub_C]

theorem pullback (hZ : Z.natDegree ≠ 0) (a : Multiset ℂ) :
    ((((a.map fun c => X-C c).prod.comp Z).roots.map (T.comp Z).eval).prod) =
      (a.map T.eval).prod ^ Z.natDegree := by
  induction a using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have hh : Z-C a ≠ 0 := fun h => hZ (by rw [sub_eq_zero.mp h,natDegree_C])
    have hh' : (s.map fun c => X-C c).prod.comp Z ≠ 0 := by
      intro h
      have hg := congrArg leadingCoeff h
      rw [leadingCoeff_comp hZ,(monic_multisetProd_X_sub_C s).leadingCoeff,
        one_mul,leadingCoeff_zero] at hg
      have : Z ≠ 0 := fun hz => hZ (by rw [hz,natDegree_zero])
      exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr this) hg
    rw [Multiset.map_cons,Multiset.prod_cons,mul_comp,sub_comp,X_comp,C_comp,
      roots_mul (mul_ne_zero hh hh'),Multiset.map_add,Multiset.prod_add,
      fibres hZ a,ih,Multiset.map_cons,Multiset.prod_cons,mul_pow]

theorem composite (hP : P.Monic) (hZ : Z.Monic)
    (hp : P.natDegree = k) (hz : Z.natDegree = m) (hm : 0 < m)
    (ht : T.natDegree ≤ k) (hn : k*m ≤ n) :
    (P.comp Z).resultant (T.comp Z) (k*m) n = (P.resultant T k k)^m := by
  have ho : Z.natDegree ≠ 0 := by rw [hz];exact hm.ne'
  have he : (P.comp Z).natDegree = k*m := by rw [natDegree_comp,hp,hz]
  have hr := pullback (T:=T) ho P.roots
  rw [←(IsAlgClosed.splits P).eq_prod_roots_of_monic hP,hz] at hr
  rw [←he,resultant_eq_prod_eval _ _ _
    (by rw [natDegree_comp,hz];exact (Nat.mul_le_mul_right m ht).trans hn) (IsAlgClosed.splits _),
    leadingCoeff_comp ho,hZ.leadingCoeff,hP.leadingCoeff,one_pow,mul_one,one_pow,one_mul,hr]
  have hh := resultant_eq_prod_eval P T k ht (IsAlgClosed.splits P)
  rw [hp,hP.leadingCoeff,one_pow,one_mul] at hh
  rw [hh]

end XXZ.Step61.Pivot
end
