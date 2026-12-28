import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! Extract algebraic multiplicity and a strict spectral gap from normalized traces of powers. -/

set_option autoImplicit false
noncomputable section
open Filter Module
open scoped Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.AFC

private theorem trace_powers {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : End ℂ V) (r : ℂ) (hn : IsNilpotent (f - algebraMap ℂ _ r)) (k : ℕ) :
    LinearMap.trace ℂ V (f ^ k) = (finrank ℂ V : ℂ) * r ^ k := by
  induction k with
  | zero => simp [LinearMap.trace_one]
  | succ k ih =>
    rw [pow_succ, End.mul_eq_comp,
      LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent r ((Commute.refl f).pow_left k) hn, ih, pow_succ]
    ring

private theorem trace_sum {J : Type} [Fintype J] [DecidableEq J] (A : Matrix J J ℂ) :
    ∃ s : Finset ℂ, (∀ x ∉ s, A.charpoly.rootMultiplicity x = 0) ∧
      ∀ n : ℕ, (A ^ n).trace = ∑ x ∈ s, (A.charpoly.rootMultiplicity x : ℂ) * x ^ n := by
  classical
  let f : End ℂ (J → ℂ) := A.toLin'
  have hf : {x | f.maxGenEigenspace x ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  have hd := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.independent_maxGenEigenspace f.iSup_maxGenEigenspace_eq_top
  have hm (x : ℂ) : A.charpoly.rootMultiplicity x = finrank ℂ (f.maxGenEigenspace x) := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, show f.charpoly = A.charpoly from A.charpoly_toLin']
  refine ⟨hf.toFinset, fun x hx => ?_, fun n => ?_⟩
  · have hz : f.maxGenEigenspace x = ⊥ := by simpa using hx
    rw [hm, hz, finrank_bot]
  · have h (x : ℂ) := f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) x
    have hp (x : ℂ) : Set.MapsTo (f ^ n) (f.maxGenEigenspace x) (f.maxGenEigenspace x) :=
      fun y hy => End.pow_apply_mem_of_forall_mem n (f' := f) (p := f.maxGenEigenspace x) (fun _ hz => h x hz) y hy
    rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_pow]
    change LinearMap.trace ℂ _ (f ^ n) = _
    rw [LinearMap.trace_eq_sum_trace_restrict' hd hf hp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hm, ← End.pow_restrict n (p := f.maxGenEigenspace x) (f' := f) (fun _ hz => h x hz) (hp x)]
    exact trace_powers _ x (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap x) n

/-- Subtracting (b/r) f(n) from f(n+1) removes the term belonging to b. -/
private theorem coefficient {a r : ℂ} (hr : r ≠ 0) (ha : ‖r‖ ≤ ‖a‖)
    (s : Finset ℂ) (hs : a ∉ s) (c : ℂ → ℂ)
    (h : Tendsto (fun n : ℕ => ∑ x ∈ insert a s, c x * (x / r) ^ n) atTop (𝓝 0)) :
    c a = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    simp only [insert_empty_eq, Finset.sum_singleton] at h
    by_contra hne
    obtain ⟨n, hn⟩ := (h.norm.eventually (gt_mem_nhds (by simpa using norm_pos_iff.mpr hne :
      ‖(0:ℂ)‖ < ‖c a‖))).exists
    rw [norm_mul, norm_pow] at hn
    exact hn.not_ge (le_mul_of_one_le_right (norm_nonneg _)
      (one_le_pow₀ (by rw [norm_div]; exact (one_le_div (norm_pos_iff.mpr hr)).2 ha)))
  | @insert b s hb ih =>
    have hab : a ≠ b := fun he => hs (Finset.mem_insert.mpr (.inl he))
    have hbs : b ∉ insert a s := by simp [hab.symm, hb]
    have h' := ((tendsto_add_atTop_iff_nat 1).2 h).sub (h.const_mul (b / r))
    rw [mul_zero, sub_zero] at h'
    have hc : c a * (a / r - b / r) = 0 := by
      refine ih (fun h₁ => hs (Finset.mem_insert_of_mem h₁)) (fun x => c x * (x / r - b / r)) ?_
      refine h'.congr fun n => ?_
      rw [Finset.insert_comm a b, Finset.sum_insert hbs, Finset.sum_insert hbs, mul_add,
        add_sub_add_comm, show c b * (b / r) ^ (n + 1) - b / r * (c b * (b / r) ^ n) = 0 by ring,
        zero_add, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    exact (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr fun e => hab (hr.isUnit.div_left_inj.mp e))

/-- If the normalized traces converge to one, the eigenvalue r is algebraically simple
and every other eigenvalue has strictly smaller modulus. -/
theorem spectrum_of_trace {J : Type} [Fintype J] [DecidableEq J] (A : Matrix J J ℂ)
    (r : ℂ) (hr : r ≠ 0)
    (h : Tendsto (fun n : ℕ => (A ^ n).trace / r ^ n - 1) atTop (𝓝 0)) :
    A.charpoly.rootMultiplicity r = 1 ∧
      ∀ x : ℂ, A.charpoly.IsRoot x → x ≠ r → ‖x‖ < ‖r‖ := by
  classical
  obtain ⟨s, hs, htr⟩ := trace_sum A
  let t := insert r s
  let c (x : ℂ) := (A.charpoly.rootMultiplicity x : ℂ) - if x = r then 1 else 0
  have ht : Tendsto (fun n : ℕ => ∑ x ∈ t, c x * (x / r) ^ n) atTop (𝓝 0) := by
    refine h.congr fun n => ?_
    simp only [htr, Finset.sum_div, c, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', t, Finset.mem_insert_self, ite_true, one_mul, div_self hr, one_pow]
    congr 1
    simp only [div_pow, ← mul_div_assoc]
    exact Finset.sum_subset (Finset.subset_insert _ _) fun x _ hx => by rw [hs x hx, Nat.cast_zero, zero_mul, zero_div]
  have hc (a : ℂ) (ha : a ∈ t) (ha' : ‖r‖ ≤ ‖a‖) : c a = 0 :=
    coefficient hr ha' (t.erase a) (Finset.notMem_erase _ _) c (by rw [Finset.insert_erase ha]; exact ht)
  constructor
  · have he := hc r (Finset.mem_insert_self _ _) le_rfl
    simpa [c, sub_eq_zero] using he
  · intro x hx hne
    by_contra! he
    have hm := (Polynomial.rootMultiplicity_pos A.charpoly_monic.ne_zero).2 hx
    have hx' : x ∈ t := Finset.mem_insert_of_mem (Classical.byContradiction fun hh => hm.ne' (hs x hh))
    have hz : A.charpoly.rootMultiplicity x = 0 := by simpa [c, hne] using hc x hx' he
    exact hm.ne' hz

#print axioms spectrum_of_trace
end XXZ.AnnalsGibbs.TBA.Bridge.AFC
end
