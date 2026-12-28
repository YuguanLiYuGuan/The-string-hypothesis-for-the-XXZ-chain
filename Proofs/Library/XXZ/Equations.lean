import Mathlib
import XXZ.Hermitian
import Mathlib.Algebra.MvPolynomial.Eval

/-! Polynomial equations for all the physical Jordan chains at fixed L,M.
Auxiliary coefficients impose the nonzero eigenvector condition over the field. -/

open MvPolynomial
noncomputable section
namespace XXZ

abbrev EPVariable (L M : ℕ) := Fin 2 ⊕ (Fin 3 × Sector L M)
abbrev EPPolynomial (L M : ℕ) := MvPolynomial (EPVariable L M) ℂ

def anisotropyVar {L M : ℕ} : EPVariable L M := Sum.inl 0
private def energyVar {L M : ℕ} : EPVariable L M := Sum.inl 1
private def component {L M : ℕ} (j : Fin 3) (s : Sector L M) : EPVariable L M := Sum.inr (j,s)

private def hPolynomial {K : Type*} [Field K] {L M : ℕ} (k : Fin 3) (s : Sector L M) :
    MvPolynomial (EPVariable L M) K :=
  ∑ j : Fin (L-1), let zz := C (1/2 : K) * X anisotropyVar * X (component k s)
                   match hop s j with
                   | none => -zz
                   | some t => zz - X (component k t)

private theorem eval_hPolynomial {L M : ℕ} (x : EPVariable L M → ℂ)
    (k : Fin 3) (s : Sector L M) :
    eval x (hPolynomial k s) = openXXZ (x anisotropyVar) (fun t => x (component k t)) s := by
  simp only [hPolynomial,map_sum,openXXZ]
  apply Finset.sum_congr rfl
  intro j _
  cases h : hop s j <;> simp only [map_neg,map_mul,map_sub,eval_C,eval_X,
    Option.map,bondContribution] <;> ring

private def eigenEquation {K : Type*} [Field K] {L M : ℕ} (s : Sector L M) :
    MvPolynomial (EPVariable L M) K :=
  hPolynomial 0 s - X energyVar * X (component 0 s)
private def chainEquation {K : Type*} [Field K] {L M : ℕ} (s : Sector L M) :
    MvPolynomial (EPVariable L M) K :=
  hPolynomial 1 s - X energyVar * X (component 1 s) - X (component 0 s)
private def normalization {K : Type*} [Field K] (L M : ℕ) : MvPolynomial (EPVariable L M) K :=
  (∑ s : Sector L M, X (component 2 s) * X (component 0 s)) - 1

def fieldEquations (K : Type*) [Field K] (L M : ℕ) : Finset (MvPolynomial (EPVariable L M) K) := by
  classical
  exact insert (normalization L M)
    ((Finset.univ.image eigenEquation) ∪ (Finset.univ.image chainEquation))

abbrev physicalEquations := fieldEquations ℂ

open scoped Classical in
theorem fieldEquations_map {K : Type*} [Field K] (f : K →+* ℂ) (L M : ℕ) :
    (fieldEquations K L M).image (MvPolynomial.map f) = physicalEquations L M := by
  classical
  have two : f 2 = 2 := by rw [show (2 : K) = 1+1 by norm_num, map_add, map_one]; norm_num
  have e (k : Fin 3) (s : Sector L M) :
      MvPolynomial.map f (hPolynomial k s) = hPolynomial k s := by
    simp only [hPolynomial,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    cases hop s j <;> simp [two]
  simp only [physicalEquations,fieldEquations,Finset.image_insert,Finset.image_union,
    Finset.image_image,Function.comp_def,eigenEquation,chainEquation,normalization,
    map_sub,map_one,map_sum,map_mul,map_X,e]
  rfl

theorem satisfies_fieldEquations_iff {K : Type*} [Field K] (f : K →+* ℂ) (L M : ℕ)
    (x : EPVariable L M → ℂ) :
    (∀ p ∈ fieldEquations K L M, eval₂ f x p = 0) ↔
      ∀ p ∈ physicalEquations L M, eval x p = 0 := by
  classical
  rw [← fieldEquations_map f,Finset.forall_mem_image]
  simp [eval_map]

private theorem equations_iff {L M : ℕ} (x : EPVariable L M → ℂ) :
    (∀ p ∈ physicalEquations L M, eval x p = 0) ↔
    (∑ s : Sector L M, x (component 2 s)*x (component 0 s)) = 1 ∧
    (∀ s, openXXZ (x anisotropyVar) (fun t => x (component 0 t)) s =
      x energyVar * x (component 0 s)) ∧
    (∀ s, openXXZ (x anisotropyVar) (fun t => x (component 1 t)) s =
      x energyVar * x (component 1 s) + x (component 0 s)) := by
  classical
  simp only [physicalEquations, fieldEquations, Finset.forall_mem_insert,Finset.forall_mem_union,
    Finset.forall_mem_image,Finset.mem_univ,true_implies, normalization, eigenEquation,
    chainEquation,map_sub,map_mul,map_sum,map_one,eval_X,sub_eq_zero,eval_hPolynomial]
  simp only [sub_eq_iff_eq_add]
  constructor
  · rintro ⟨h,h',h''⟩
    exact ⟨h,fun s => @h' s,fun s => (@h'' s).trans (add_comm _ _)⟩
  · rintro ⟨h,h',h''⟩
    exact ⟨h,fun {s} => h' s,fun {s} => (h'' s).trans (add_comm _ _)⟩

/-- Projection onto the anisotropy coordinate is exactly the finite Hamiltonian's
    defect locus. Ordinary repeated eigenvalues produce no points by themselves. -/
theorem physicalEP_iff_polynomial_solution (L M : ℕ) (d : ℂ) :
    IsPhysicalEP L M d ↔
    ∃ x : EPVariable L M → ℂ, x anisotropyVar = d ∧
      ∀ p ∈ physicalEquations L M, eval x p = 0 := by
  classical
  constructor
  · rintro ⟨e,v,w,hv,he,hw⟩
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    let x : EPVariable L M → ℂ :=
      Sum.elim ![d,e] (fun jt => ![v,w,(fun t => if t = i then (v i)⁻¹ else 0)] jt.1 jt.2)
    refine ⟨x,rfl,(equations_iff x).mpr ⟨?_,?_,?_⟩⟩
    · change (∑ s, (if s = i then (v i)⁻¹ else 0) * v s) = 1
      simp [ite_mul,hi]
    · exact fun s => congrFun he s
    · exact fun s => congrFun hw s
  · rintro ⟨x,rfl,h⟩
    obtain ⟨hn,he,hw⟩ := (equations_iff x).mp h
    refine ⟨x energyVar,fun s => x (component 0 s),fun s => x (component 1 s),?_,
      funext he,funext hw⟩
    intro hv
    have hv' (s : Sector L M) : x (component 0 s) = 0 := congrFun hv s
    simp [hv'] at hn

end XXZ
