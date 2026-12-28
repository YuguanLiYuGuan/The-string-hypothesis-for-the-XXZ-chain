import StringsIX.SelectFixed

/-! Split off powers of X. The remaining nonzero roots are enumerated
with multiplicity. Their principal logarithms specify representatives
of the finite roots on the hyperbolic cylinder. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Polynomial
variable {P : ℂ[X]}

theorem extract_zero (h : P ≠ 0) :
    ∃ R : ℂ[X], P = X ^ P.natTrailingDegree * R ∧ R.eval 0 ≠ 0 ∧
      P.natDegree = P.natTrailingDegree + R.natDegree := by
  obtain ⟨R,he,hn⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h 0
  rw [dvd_iff_isRoot,IsRoot] at hn
  rw [map_zero,sub_zero,rootMultiplicity_eq_natTrailingDegree'] at he
  have hR : R ≠ 0 := fun h' => hn (by rw [h',eval_zero])
  refine ⟨R,he,hn,?_⟩
  exact (congrArg natDegree he).trans ((natDegree_X_pow_mul _ hR).trans (Nat.add_comm _ _))

theorem split_all (h : P ≠ 0) :
    ∃ x : Fin P.natDegree → ℂ, P.leadingCoeff ≠ 0 ∧
      ∀ z : ℂ, P.eval z = P.leadingCoeff * ∏ i, (z - x i) := by
  have hs := IsAlgClosed.splits P
  obtain ⟨x,hx⟩ := ABA.enumerate P.roots hs.natDegree_eq_card_roots.symm
  exact ⟨x,leadingCoeff_ne_zero.mpr h,fun z => by rw [hs.eval_eq_prod_roots,hx]⟩

theorem finite_roots (h : P ≠ 0) :
    ∃ (r : ℕ) (A : ℂ) (u : Fin r → ℂ), A ≠ 0 ∧
      P.natDegree = P.natTrailingDegree + r ∧
      (∀ i, -Real.pi < (u i).im ∧ (u i).im ≤ Real.pi) ∧
      ∀ w : ℂ, P.eval (exp w) =
        exp w ^ P.natTrailingDegree * (A * ∏ i, (exp w - exp (u i))) := by
  obtain ⟨R,hR,hn,hd⟩ := extract_zero h
  obtain ⟨x,hA,hx⟩ := split_all (show R ≠ 0 from fun e => hn (by rw [e,eval_zero]))
  have hne (i) : x i ≠ 0 := by
    intro hi
    apply hn
    rw [hx,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),mul_zero]
  refine ⟨R.natDegree,R.leadingCoeff,fun i => log (x i),hA,hd,fun i =>
    by simp only [log_im,neg_pi_lt_arg,arg_le_pi,and_self],fun w => ?_⟩
  calc
    _ = (X ^ P.natTrailingDegree * R).eval (exp w) := congrArg (fun p => eval (exp w) p) hR
    _ = _ := by simp only [eval_mul,eval_pow,eval_X,hx,exp_log (hne _)]

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.extract_zero
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.split_all
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.finite_roots
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
