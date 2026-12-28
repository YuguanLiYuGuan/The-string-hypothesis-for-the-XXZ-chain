import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Reverse

/-! Ordered pairs of roots, with multiplicity (arith_distribution §5).

Package the discriminants and pairwise resultants together by translating
one copy of the polynomial.  The lowest nonzero coefficient ignores all
equal pairs, including coincidences from repeated factors. -/

noncomputable section
open Polynomial
namespace XXZ.Arithmetic

private def paired (P : ℤ[X]) : ℤ[X] :=
  let F : ℤ[X][X] := P.map C
  resultant F (F.comp (X + C X)) P.natDegree P.natDegree

private theorem shifted_prod (P : ℤ[X]) :
    let p := P.map (Int.castRingHom ℂ)
    (paired P).map (Int.castRingHom ℂ) =
    (C p.leadingCoeff)^p.natDegree * (p.roots.map (fun z =>
      C p.leadingCoeff * (p.roots.map (fun w => C z + X - C w)).prod)).prod := by
  intro p
  let φ := Int.castRingHom ℂ
  let F : ℤ[X][X] := P.map C
  let f : ℂ[X][X] := p.map C
  have hφ : Function.Injective φ := Int.cast_injective
  have hF : F.map (mapRingHom φ) = f := by
    change (P.map C).map (mapRingHom φ) = (P.map φ).map C
    rw [map_map, map_map]
    congr 1
    ext z : 1
    change (C z).map φ = C (φ z)
    exact map_C φ
  have hs : p.Splits := IsAlgClosed.splits p
  have hr : f.roots = p.roots.map C :=
    (roots_map_of_injective_of_card_eq_natDegree C_injective
      hs.natDegree_eq_card_roots.symm).symm
  have hd : f.natDegree = p.natDegree := natDegree_map_eq_of_injective C_injective p
  have hc : f.leadingCoeff = C p.leadingCoeff :=
    leadingCoeff_map_of_injective C_injective p
  have he : (F.comp (X + C X)).map (mapRingHom φ) = f.comp (X + C X) := by
    rw [map_comp, hF, Polynomial.map_add, map_X, map_C]
    change f.comp (X + C (X.map φ)) = _
    rw [map_X]
  have hdeg : (f.comp (X + C X)).natDegree ≤ p.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, hd]
  have h := resultant_eq_prod_eval f (f.comp (X + C X)) p.natDegree hdeg (hs.map C)
  rw [hd, hc, hr, Multiset.map_map] at h
  change mapRingHom φ (resultant F (F.comp (X + C X)) P.natDegree P.natDegree) = _
  rw [← resultant_map_map, hF, he, ← natDegree_map_eq_of_injective hφ P]
  refine h.trans ?_
  congr 2
  apply Multiset.map_congr rfl
  intro z _
  simp only [Function.comp_apply, eval_comp, eval_add, eval_X, eval_C]
  rw [(hs.map C).eval_eq_prod_roots]
  change f.leadingCoeff * (f.roots.map _).prod = _
  rw [hc, hr, Multiset.map_map]
  rfl

private theorem tr_constant (a : ℂ) : (C a).trailingCoeff = a := by
  rw [trailingCoeff, natTrailingDegree_C, coeff_C_zero]

private theorem tr_shift (x y : ℂ) :
    (C x + X - C y).trailingCoeff ≠ 0 ∧
    Real.log ‖(C x + X - C y).trailingCoeff‖ = Real.log ‖x - y‖ := by
  by_cases h : x = y
  · subst y
    have ht : (X : ℂ[X]).trailingCoeff = 1 := by
      simpa only [pow_one] using (trailingCoeff_X_pow (R := ℂ) 1)
    rw [add_sub_cancel_left, ht]
    simp
  · have ht : (C x + X - C y).coeff 0 = x - y := by simp
    rw [trailingCoeff_eq_coeff_zero (ht ▸ sub_ne_zero.mpr h), ht]
    exact ⟨sub_ne_zero.mpr h, rfl⟩

private theorem tr_log_prod {ι : Type*} (s : Multiset ι) (F : ι → ℂ[X]) (f : ι → ℝ)
    (h : ∀ z, (F z).trailingCoeff ≠ 0 ∧ Real.log ‖(F z).trailingCoeff‖ = f z) :
    (s.map F).prod.trailingCoeff ≠ 0 ∧
    Real.log ‖(s.map F).prod.trailingCoeff‖ = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    have ht : (1 : ℂ[X]).trailingCoeff = 1 := by simpa using (tr_constant 1)
    simp [ht]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, trailingCoeff_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (h a).1) (norm_ne_zero_iff.mpr ih.1),
      ih.2, (h a).2, Multiset.map_cons, Multiset.sum_cons]
    exact ⟨mul_ne_zero (h a).1 ih.1, rfl⟩

private theorem integer_tr_log {P : ℤ[X]}
    (h : (P.map (Int.castRingHom ℂ)).trailingCoeff ≠ 0) :
    0 ≤ Real.log ‖(P.map (Int.castRingHom ℂ)).trailingCoeff‖ := by
  apply Real.log_nonneg
  let n := (P.map (Int.castRingHom ℂ)).natTrailingDegree
  have ht : (P.map (Int.castRingHom ℂ)).trailingCoeff = (P.coeff n : ℂ) :=
    coeff_map (Int.castRingHom ℂ) n
  rw [ht] at h ⊢
  have hc : P.coeff n ≠ 0 := by exact_mod_cast h
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hc

/-- Sum over ordered pairs, weighted by both multiplicities. Equal values contribute
zero by the convention for real logarithms. The polynomial need not be squarefree. -/
theorem log_pairs_lower (P : ℤ[X]) (hp : P ≠ 0) :
    let p := P.map (Int.castRingHom ℂ);
    -(2 * (P.natDegree : ℝ)) * Real.log ‖p.leadingCoeff‖ ≤
    (p.roots.map (fun z => (p.roots.map (fun w => Real.log ‖z - w‖)).sum)).sum := by
  intro p
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hp' : p ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  have ha : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp'
  have hd : p.natDegree = P.natDegree := natDegree_map_eq_of_injective hinj P
  have hr : p.roots.card = P.natDegree :=
    (IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans hd
  let F := fun z : ℂ =>
    C p.leadingCoeff * (p.roots.map (fun w => C z + X - C w)).prod
  let f := fun z : ℂ => Real.log ‖p.leadingCoeff‖ +
    (p.roots.map (fun w => Real.log ‖z - w‖)).sum
  have hs : ∀ z, (F z).trailingCoeff ≠ 0 ∧ Real.log ‖(F z).trailingCoeff‖ = f z := by
    intro z
    have hu := tr_log_prod p.roots (fun w => C z + X - C w)
      (fun w => Real.log ‖z - w‖) (tr_shift z)
    unfold F f
    rw [trailingCoeff_mul, tr_constant, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hu.1), hu.2]
    exact ⟨mul_ne_zero ha hu.1, rfl⟩
  have hu := tr_log_prod p.roots F f hs
  have ht : ((paired P).map (Int.castRingHom ℂ)).trailingCoeff =
      p.leadingCoeff ^ p.natDegree * (p.roots.map F).prod.trailingCoeff := by
    rw [shifted_prod, trailingCoeff_mul, ← map_pow, tr_constant]
  have hi := integer_tr_log (P := paired P)
    (ht.symm ▸ mul_ne_zero (pow_ne_zero _ ha) hu.1)
  rw [ht, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero _ ha))
    (norm_ne_zero_iff.mpr hu.1), norm_pow, Real.log_pow, hu.2, hd] at hi
  unfold f at hi
  rw [Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hr] at hi
  linarith

end XXZ.Arithmetic
