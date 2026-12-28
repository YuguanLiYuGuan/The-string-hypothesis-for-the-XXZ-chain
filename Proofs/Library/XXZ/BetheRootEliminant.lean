import Mathlib

/-! Elimination of independently chosen ordered roots of a monic polynomial
family, with simultaneous polynomial equations on the same ordered tuple.
Adapted from the earlier BetheRootEliminant and BetheLiftedComponent.
The univariate resultant uses the degree before specialization in its
second argument, so a drop in that degree is harmless. -/

noncomputable section
open Polynomial
namespace XXZ.Bethe

variable {n : ℕ}

/-- The last coordinate is the scalar parameter. The other coordinates are
ordered, independently chosen roots of `Q` specialized at that parameter. -/
def IsLiftedRootTuple (Q : ℂ[X][X]) {n : ℕ} (s : ℂ) (u : Fin (n+1) → ℂ) : Prop :=
  u (Fin.last n) = s ∧ ∀ i : Fin n, (Q.map (evalRingHom s)).IsRoot (u i.castSucc)

private theorem resultant_eval_zero {A : Type} [CommRing A] (φ : A →+* ℂ) (Q W : A[X])
    (hm : Q.Monic) :
    φ (resultant Q W Q.natDegree W.natDegree) = 0 ↔
      ∃ x, (Q.map φ).IsRoot x ∧ (W.map φ).eval x = 0 := by
  classical
  rw [← resultant_map_map, ← hm.natDegree_map φ,
    resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hm.map φ).leadingCoeff, one_pow, one_mul, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  simp only [mem_roots (hm.map φ).ne_zero]

theorem eval_last_parameter (v : Fin (n+1) → ℂ) (p : ℂ[X]) :
    MvPolynomial.eval v ((aeval (MvPolynomial.X (Fin.last n) : MvPolynomial _ ℂ)) p) =
      p.eval (v (Fin.last n)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial j c => rw [← C_mul_X_pow_eq_monomial]; simp

/-- The parameters admitting a zero of `W` on an ordered tuple of roots are the
zeros of a single univariate polynomial. Repeated roots are allowed in each fibre. -/
theorem exists_lifted_root_eliminant (Q : ℂ[X][X]) (mon : Q.Monic) {n : ℕ}
    (W : MvPolynomial (Fin (n+1)) ℂ) :
    ∃ B : ℂ[X], ∀ s : ℂ, B.eval s = 0 ↔
      ∃ u, IsLiftedRootTuple Q s u ∧ MvPolynomial.eval u W = 0 := by
  classical
  induction n with
  | zero =>
    let B := MvPolynomial.eval₂Hom (C : ℂ →+* ℂ[X]) (fun _ : Fin 1 => X) W
    have spec (s : ℂ) : B.eval s = MvPolynomial.eval (fun _ => s) W := by
      change ((evalRingHom s).comp (MvPolynomial.eval₂Hom C (fun _ : Fin 1 => X))) W = _
      have e : (evalRingHom s).comp (MvPolynomial.eval₂Hom C (fun _ : Fin 1 => X)) =
          MvPolynomial.eval (fun _ : Fin 1 => s) := by
        apply MvPolynomial.ringHom_ext <;> simp
      rw [e]
    refine ⟨B,fun s => ?_⟩
    rw [spec]
    constructor
    · exact fun h => ⟨_,⟨rfl,Fin.elim0⟩,h⟩
    · rintro ⟨u,hu,h⟩
      have eu : (fun _ : Fin 1 => s) = u := by
        funext i
        rw [Subsingleton.elim i (Fin.last 0),hu.1]
      rwa [eu]
  | succ n ih =>
    let A := MvPolynomial (Fin (n+1)) ℂ
    let φ : ℂ[X] →+* A := (aeval (MvPolynomial.X (Fin.last n) : A)).toRingHom
    let q := Q.map φ
    let w := MvPolynomial.finSuccEquiv ℂ (n+1) W
    let E := resultant q w q.natDegree w.natDegree
    have qm : q.Monic := mon.map _
    have qspec (v : Fin (n+1) → ℂ) : q.map (MvPolynomial.eval v) =
        Q.map (evalRingHom (v (Fin.last n))) := by
      rw [show q=Q.map φ from rfl, Polynomial.map_map]
      congr 1
      exact RingHom.ext (eval_last_parameter v)
    have spec (v : Fin (n+1) → ℂ) : MvPolynomial.eval v E = 0 ↔
        ∃ x, (Q.map (evalRingHom (v (Fin.last n)))).IsRoot x ∧
          MvPolynomial.eval (Fin.cons x v) W = 0 := by
      unfold E
      rw [resultant_eval_zero _ _ _ qm, qspec]
      simp only [MvPolynomial.eval_eq_eval_mv_eval', w]
    obtain ⟨B,hB⟩ := ih E
    refine ⟨B,fun s => ?_⟩
    rw [hB]
    constructor
    · rintro ⟨v,hv,hE⟩
      obtain ⟨x,hx,hW⟩ := (spec v).mp hE
      rw [hv.1] at hx
      refine ⟨Fin.cons x v,⟨hv.1,?_⟩,hW⟩
      intro i
      exact Fin.cases hx (fun j => hv.2 j) i
    · rintro ⟨u,hu,hW⟩
      let v := Fin.tail u
      have hv : IsLiftedRootTuple Q s v := ⟨hu.1,fun i => hu.2 i.succ⟩
      refine ⟨v,hv,(spec v).mpr ⟨u 0,?_,?_⟩⟩
      · rw [hv.1]
        exact hu.2 0
      · rwa [show Fin.cons (u 0) v = u from Fin.cons_self_tail _]

/-- If a polynomial vanishes somewhere on the fibres over infinitely many
parameters, it vanishes somewhere on every fibre, including a singular fibre. -/
theorem lifted_root_zero_of_infinite (Q : ℂ[X][X]) (mon : Q.Monic) {n : ℕ}
    (W : MvPolynomial (Fin (n+1)) ℂ)
    (inf : Set.Infinite {s : ℂ | ∃ u, IsLiftedRootTuple Q s u ∧ MvPolynomial.eval u W = 0})
    (target : ℂ) : ∃ u, IsLiftedRootTuple Q target u ∧ MvPolynomial.eval u W = 0 := by
  obtain ⟨B,hB⟩ := exists_lifted_root_eliminant Q mon W
  have h : B = 0 := B.eq_zero_of_infinite_isRoot (inf.mono (fun s hs => (hB s).mpr hs))
  exact (hB target).mp (by simp [h])


/-- At a fixed parameter each of the first n entries belongs to the same
finite set of roots. This includes the case of a singular fibre. -/
theorem finite_lifted_root_tuples (Q : ℂ[X][X]) (mon : Q.Monic) (s : ℂ) :
    {u : Fin (n+1) → ℂ | IsLiftedRootTuple Q s u}.Finite := by
  let S := insert s {z : ℂ | (Q.map (evalRingHom s)).IsRoot z}
  have hs : S.Finite := (finite_setOfPred_isRoot (mon.map (evalRingHom s)).ne_zero).insert s
  refine (Set.Finite.pi' (t := fun _ : Fin (n+1) => S) (fun _ => hs)).subset ?_
  intro u hu
  change ∀ i, u i ∈ S
  refine Fin.lastCases ?_ ?_
  · rw [hu.1]
    exact Set.mem_insert _ _
  · intro i
    exact Set.mem_insert_of_mem _ (hu.2 i)

/-- All equations continue on one and the same tuple. The tuple definition
alone allows repetitions. Any further restrictions on its multiset of
coordinates must be included among the equations W. -/
theorem lifted_root_zeros_of_infinite (Q : ℂ[X][X]) (mon : Q.Monic) {n : ℕ} {κ : Type*}
    (W : κ → MvPolynomial (Fin (n+1)) ℂ)
    (inf : Set.Infinite {s : ℂ | ∃ u, IsLiftedRootTuple Q s u ∧
      ∀ k, MvPolynomial.eval u (W k) = 0})
    (target : ℂ) : ∃ u, IsLiftedRootTuple Q target u ∧
      ∀ k, MvPolynomial.eval u (W k) = 0 := by
  classical
  by_contra! h
  let F := {u : Fin (n+1) → ℂ // IsLiftedRootTuple Q target u}
  let _ : Fintype F := (finite_lifted_root_tuples (n := n) Q mon target).fintype
  let V := Submodule.span ℂ (Set.range W)
  let ev (u : Fin (n+1) → ℂ) : Module.Dual ℂ (MvPolynomial (Fin (n+1)) ℂ) :=
    (MvPolynomial.aeval u).toLinearMap
  have hf (u : F) : ∃ P ∈ V, ev u.val P ≠ 0 := by
    obtain ⟨k, hk⟩ := h u.val u.property
    exact ⟨W k, Submodule.subset_span (Set.mem_range_self k), hk⟩
  obtain ⟨P, hP, hne⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    V (fun u : F => ev u.val) hf
  have hp : Set.Infinite {s : ℂ | ∃ u, IsLiftedRootTuple Q s u ∧
      MvPolynomial.eval u P = 0} := by
    apply inf.mono
    rintro s ⟨u, hu, hw⟩
    have hV : V ≤ LinearMap.ker (ev u) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact LinearMap.mem_ker.mpr (hw k)
    exact ⟨u, hu, LinearMap.mem_ker.mp (hV hP)⟩
  obtain ⟨u, hu, hz⟩ := lifted_root_zero_of_infinite Q mon P hp target
  exact hne ⟨u, hu⟩ hz

def siteLiftQuartic (x : ℂ) : ℂ[X] := X^4-C (2*x)*X^2+1

@[simp] theorem siteLiftQuartic_eval (x y : ℂ) :
    (siteLiftQuartic x).eval y = y^4-2*x*y^2+1 := by simp [siteLiftQuartic]

theorem siteLiftQuartic_degree_monic (x : ℂ) :
    (siteLiftQuartic x).natDegree=4 ∧ (siteLiftQuartic x).Monic := by
  have cf : (siteLiftQuartic x).coeff 4=1 := by
    simp only [siteLiftQuartic,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_one]
    norm_num
  have nd : (siteLiftQuartic x).natDegree≤4 := by dsimp [siteLiftQuartic]; compute_degree
  have de := natDegree_eq_of_le_of_coeff_ne_zero nd (ne_zero_of_eq_one cf)
  exact ⟨de,by change (siteLiftQuartic x).coeff (siteLiftQuartic x).natDegree=1; rwa [de]⟩

open Complex in
theorem cosh_site_quartic (d : ℂ) :
    (siteLiftQuartic (cosh (2*d))).IsRoot (exp d) := by
  change (siteLiftQuartic _).eval _=0
  rw [siteLiftQuartic_eval,show 2*d=d+d from two_mul d,cosh,exp_neg,exp_add]
  field_simp [exp_ne_zero]
  ring

end XXZ.Bethe
