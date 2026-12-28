import AnnalsGibbs.ClaudeTBAThmA
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.List.FinRange

/-!
The list of the roots of a Baxter polynomial (01_statement.tex, (1.3); 02_spectrum.tex, 60-85).

Lemma 2.1 gives a nonzero solution Q of (eq:TQ), a combination of 𝗌(w/2)^j 𝖼(w/2)^{M-j} for periodic chains and a polynomial of
degree at most M in 𝗌(w/2)² for open chains, with Q(w̄) = conj Q(w).  In the coordinate e^w (Δ < 1), e^{iw} (Δ > 1) or w (Δ = 1)
this is a polynomial of degree at most n = rM up to a factor without zeros.  Hence Q is a constant times the product of n factors,
one for each root on the cylinder with its two ends or on the sphere, where the roots at the ends record the losses of degree.
The list is unique up to its order, and the reality of Q makes it invariant under conjugation.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter Polynomial
open scoped Topology Real ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bax
open Lim

/-! ### Lists of roots of polynomials -/

/-- The factor z - a of a finite root and the factor 1 of a root at infinity. -/
def lin (z : ℂ) (o : Option ℂ) : ℂ := o.elim 1 fun a => z - a

/-- Two functions on Fin n with the same multiset of values differ by a permutation. -/
theorem exists_perm {β : Type*} {n : ℕ} {f g : Fin n → β} (h : (Finset.univ.val.map f) = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f (σ i) = g i := by
  classical
  have h1 : ∀ b : β, Fintype.card {i // g i = b} = Fintype.card {i // f i = b} := fun b => by
    have h2 := congrArg (Multiset.count b) h
    rw [Multiset.count_map, Multiset.count_map] at h2
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [Finset.card, Finset.filter_val]
    simpa only [eq_comm] using h2.symm
  let e : ∀ b : β, {i // g i = b} ≃ {i // f i = b} := fun b => Fintype.equivOfCardEq (h1 b)
  let σ : Fin n ≃ Fin n := (Equiv.sigmaFiberEquiv g).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f))
  exact ⟨σ, fun i => (e (g i) ⟨i, rfl⟩).2⟩

/-- Every multiset with n elements is the list of values of a function on Fin n. -/
theorem exists_list {β : Type*} (m : Multiset β) {n : ℕ} (h : Multiset.card m = n) :
    ∃ f : Fin n → β, Finset.univ.val.map f = m := by
  have h1 : ∀ l : List β, ∃ f : Fin l.length → β, Finset.univ.val.map f = (l : Multiset β) := fun l => ⟨l.get, by
    rw [Fin.univ_val_map]
    exact congrArg _ (List.ofFn_get l)⟩
  obtain ⟨f, hf⟩ := h1 m.toList
  rw [Multiset.coe_toList] at hf
  have hl : m.toList.length = n := by rw [Multiset.length_toList, h]
  subst hl
  exact ⟨f, hf⟩

/-- A nonzero polynomial of degree at most n is a constant times the product of n factors, one for each root, where the missing
degree is recorded by roots at infinity. -/
theorem exists_roots {P : ℂ[X]} (hP : P ≠ 0) {n : ℕ} (hn : P.natDegree ≤ n) :
    ∃ x : Fin n → Option ℂ, ∀ z, P.eval z = P.leadingCoeff * ∏ i, lin z (x i) := by
  have hs := IsAlgClosed.splits P
  obtain ⟨x, hx⟩ := exists_list (P.roots.map some + Multiset.replicate (n - P.natDegree) none) (n := n) (by
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, ← hs.natDegree_eq_card_roots]
    omega)
  refine ⟨x, fun z => ?_⟩
  rw [hs.eval_eq_prod_roots]
  congr 1
  change _ = (Finset.univ.val.map fun i => lin z (x i)).prod
  rw [show (Finset.univ.val.map fun i => lin z (x i)) = (Finset.univ.val.map x).map (lin z) from
      (Multiset.map_map (lin z) x Finset.univ.val).symm, hx,
    Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_replicate, Multiset.prod_replicate]
  simp [lin, Function.comp_def]

/-- A multiset of finite and infinite roots is determined by its finite part and its number of elements. -/
theorem option_ext {m m' : Multiset (Option ℂ)} (h : m.filterMap id = m'.filterMap id) (hc : Multiset.card m = Multiset.card m') :
    m = m' := by
  have key : ∀ m : Multiset (Option ℂ), ∃ k, m = (m.filterMap id).map some + Multiset.replicate k none := by
    intro m
    induction m using Multiset.induction with
    | empty => exact ⟨0, by simp⟩
    | cons a m ih =>
      obtain ⟨k, hk⟩ := ih
      cases a with
      | none => exact ⟨k+1, by
          rw [Multiset.filterMap_cons_none (none : Option ℂ) m (f := id) rfl, Multiset.replicate_succ, Multiset.add_cons, ← hk]⟩
      | some a => exact ⟨k, by
          rw [Multiset.filterMap_cons_some (id : Option ℂ → Option ℂ) (some a) m (b := a) rfl, Multiset.map_cons,
            Multiset.cons_add, ← hk]⟩
  obtain ⟨k, hk⟩ := key m
  obtain ⟨k', hk'⟩ := key m'
  rw [hk, hk', h] at hc ⊢
  simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, add_right_inj] at hc
  rw [hc]

/-- The list of roots is unique up to its order. -/
theorem roots_unique {n : ℕ} {x y : Fin n → Option ℂ} {C C' : ℂ} (hC : C ≠ 0) (hC' : C' ≠ 0)
    (h : ∀ z, z ≠ 0 → C * ∏ i, lin z (x i) = C' * ∏ i, lin z (y i)) : ∃ σ : Equiv.Perm (Fin n), ∀ i, x (σ i) = y i := by
  let L : Option ℂ → ℂ[X] := fun o => o.elim 1 fun a => X - Polynomial.C a
  have hL : ∀ (o : Option ℂ) (z : ℂ), (L o).eval z = lin z o := fun o z => by cases o <;> simp [L, lin]
  have hL0 : ∀ o : Option ℂ, L o ≠ 0 := fun o => by
    cases o with
    | none => exact one_ne_zero
    | some a => exact X_sub_C_ne_zero a
  have hr : ∀ (D : ℂ) (_ : D ≠ 0) (x : Fin n → Option ℂ), (Polynomial.C D * ∏ i, L (x i)).roots =
      (Finset.univ.val.map x).filterMap id := by
    intro D hD x
    rw [roots_C_mul _ hD, roots_prod (fun i => L (x i)) Finset.univ (Finset.prod_ne_zero_iff.2 fun i _ => hL0 (x i))]
    generalize (Finset.univ : Finset (Fin n)).val = m
    induction m using Multiset.induction with
    | empty => simp
    | cons a m ih =>
      rw [Multiset.cons_bind, ih, Multiset.map_cons]
      cases hx : x a with
      | none => rw [Multiset.filterMap_cons_none (none : Option ℂ) _ (f := id) rfl]; simp [L]
      | some b => rw [Multiset.filterMap_cons_some (id : Option ℂ → Option ℂ) (some b) _ (b := b) rfl]; simp [L]
  have he : Polynomial.C C * ∏ i, L (x i) = Polynomial.C C' * ∏ i, L (y i) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {z : ℂ | z ≠ 0}) (fun z hz => ?_) ?_)
    · simp only [mem_ofPred_eq, eval_mul, eval_C, eval_prod, hL]
      exact h z hz
    · exact (Set.finite_singleton (0:ℂ)).infinite_compl
  refine exists_perm (option_ext ?_ (by simp))
  rw [← hr C hC x, ← hr C' hC' y, he]

/-! ### Coordinates on the cylinder and on the sphere -/

/-- Factors fac w a, a ∈ R, which in the coordinate z = E w are the factors `lin` at the root κ a, up to constants and up to the
common factor G w without zeros. -/
structure Coord {R : Type*} (fac : ℂ → R → ℂ) (κ : R → Option ℂ) (E G : ℂ → ℂ) : Prop where
  eq : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ ∀ w, fac w a = c * (G w * lin (E w) (κ a))
  surj : Function.Surjective κ
  onto : ∀ z : ℂ, z ≠ 0 → ∃ w, E w = z
  ne : ∀ w, G w ≠ 0

section Coord
variable {R : Type*} {fac : ℂ → R → ℂ} {κ : R → Option ℂ} {E G : ℂ → ℂ} {n : ℕ}

theorem Coord.prod (K : Coord fac κ E G) (r : Fin n → R) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ w, ∏ i, fac w (r i) = c * (G w ^ n * ∏ i, lin (E w) (κ (r i))) := by
  choose c h0 h using K.eq
  refine ⟨∏ i, c (r i), Finset.prod_ne_zero_iff.2 fun i _ => h0 _, fun w => ?_⟩
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A nonzero function G(w)^n P(E w) with deg P ≤ n is a constant times a product of n factors. -/
theorem Coord.exists_list (K : Coord fac κ E G) {P : ℂ[X]} (hP : P ≠ 0) (hn : P.natDegree ≤ n) :
    ∃ (r : Fin n → R) (C : ℂ), C ≠ 0 ∧ ∀ w, G w ^ n * P.eval (E w) = C * ∏ i, fac w (r i) := by
  obtain ⟨x, hx⟩ := exists_roots hP hn
  choose r hr using fun i => K.surj (x i)
  obtain ⟨c, h0, hc⟩ := K.prod r
  refine ⟨r, P.leadingCoeff * c⁻¹, mul_ne_zero (leadingCoeff_ne_zero.2 hP) (inv_ne_zero h0), fun w => ?_⟩
  rw [hc, hx]
  simp only [hr]
  field_simp

/-- The list of factors is unique up to its order and up to the choice of the lifts. -/
theorem Coord.unique (K : Coord fac κ E G) {r r' : Fin n → R} {C C' : ℂ} (hC : C ≠ 0) (hC' : C' ≠ 0)
    (h : ∀ w, C * ∏ i, fac w (r i) = C' * ∏ i, fac w (r' i)) : ∃ σ : Equiv.Perm (Fin n), ∀ i, κ (r (σ i)) = κ (r' i) := by
  obtain ⟨c, h0, hc⟩ := K.prod r
  obtain ⟨c', h0', hc'⟩ := K.prod r'
  refine roots_unique (x := fun i => κ (r i)) (y := fun i => κ (r' i)) (C := C * c) (C' := C' * c') (mul_ne_zero hC h0)
    (mul_ne_zero hC' h0') fun z hz => ?_
  obtain ⟨w, rfl⟩ := K.onto z hz
  have h1 := h w
  rw [hc, hc'] at h1
  refine mul_left_cancel₀ (pow_ne_zero n (K.ne w)) ?_
  linear_combination h1

/-- If the product is real, the list is invariant under conjugation. -/
theorem Coord.conj_perm (K : Coord fac κ E G) {cj : R → R} (hcj : ∀ w a, fac (conj w) (cj a) = conj (fac w a)) {F : ℂ → ℂ}
    (hF : ∀ w, F (conj w) = conj (F w)) {r : Fin n → R} {C : ℂ} (hC : C ≠ 0) (h : ∀ w, F w = C * ∏ i, fac w (r i)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, κ (r (σ i)) = κ (cj (r i)) := by
  refine K.unique hC (C' := conj C) ((_root_.map_ne_zero _).2 hC) fun w => ?_
  have h1 : F w = conj (F (conj w)) := by rw [hF, Complex.conj_conj]
  rw [← h w, h1, h (conj w), map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hcj, Complex.conj_conj]
end Coord

/-! ### The Baxter polynomials -/

/-- The functions of Lemma 2.1 with coefficients q_0, …, q_M: Σ_j q_j 𝗌(w/2)^j 𝖼(w/2)^{M-j}, the projective closure of
Π_i φ(w-w_i), for periodic chains, and Σ_j q_j 𝗌(w/2)^{2j} for open chains. -/
def poly (s c : ℂ → ℂ) {M : ℕ} (q : Fin (M+1) → ℂ) : Ends → ℂ → ℂ
  | .per _ _ => fun w => ∑ j : Fin (M+1), s (w/2) ^ (j:ℕ) * c (w/2) ^ (M - (j:ℕ)) * q j
  | .op _ _ => fun w => ∑ j : Fin (M+1), (s (w/2) ^ 2) ^ (j:ℕ) * q j

/-- In the coordinate z = E w the functions 𝗌(w/2) and 𝖼(w/2) are G(w) times polynomials of degree at most one, and 1 is G(w)²
times a polynomial of degree at most two. -/
structure Trig (s c E G : ℂ → ℂ) (A B D : ℂ[X]) : Prop where
  sA : ∀ w, s (w/2) = G w * A.eval (E w)
  cB : ∀ w, c (w/2) = G w * B.eval (E w)
  oD : ∀ w, 1 = G w ^ 2 * D.eval (E w)
  dA : A.natDegree ≤ 1
  dB : B.natDegree ≤ 1
  dD : D.natDegree ≤ 2

theorem sum_degree {A B : ℂ[X]} {a M : ℕ} (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ a) (q : Fin (M+1) → ℂ) :
    (∑ j : Fin (M+1), A ^ (j:ℕ) * B ^ (M - (j:ℕ)) * C (q j)).natDegree ≤ a * M := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  have h1 : (A ^ (j:ℕ)).natDegree ≤ j * a := natDegree_pow_le.trans (Nat.mul_le_mul_left _ hA)
  have h2 : (B ^ (M - (j:ℕ))).natDegree ≤ (M - j) * a := natDegree_pow_le.trans (Nat.mul_le_mul_left _ hB)
  have h3 : (j:ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
  calc _ ≤ (j:ℕ) * a + (M - j) * a := Nat.add_le_add h1 h2
    _ = a * M := by rw [← Nat.add_mul, Nat.add_sub_cancel' h3, Nat.mul_comm]

/-- The Baxter polynomial is G(w)^{rM} P(E w) with deg P ≤ rM. -/
theorem Trig.poly_eq {s c E G : ℂ → ℂ} {A B D : ℂ[X]} (T : Trig s c E G A B D) (e : Ends) {M : ℕ} (q : Fin (M+1) → ℂ) :
    ∃ P : ℂ[X], P.natDegree ≤ e.r * M ∧ ∀ w, poly s c q e w = G w ^ (e.r * M) * P.eval (E w) := by
  cases e with
  | per tw h =>
    refine ⟨∑ j : Fin (M+1), A ^ (j:ℕ) * B ^ (M - (j:ℕ)) * C (q j), sum_degree T.dA T.dB q, fun w => ?_⟩
    simp only [poly, Ends.r, one_mul, eval_finsetSum, eval_mul, eval_pow, eval_C, Finset.mul_sum, T.sA, T.cB]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : (j:ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
    have h4 : G w ^ M = G w ^ (j:ℕ) * G w ^ (M - (j:ℕ)) := by rw [← pow_add, Nat.add_sub_cancel' h3]
    rw [h4, mul_pow, mul_pow]; ring
  | op gm gp =>
    refine ⟨∑ j : Fin (M+1), (A ^ 2) ^ (j:ℕ) * D ^ (M - (j:ℕ)) * C (q j),
      sum_degree (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left 2 T.dA)) T.dD q, fun w => ?_⟩
    simp only [poly, Ends.r, eval_finsetSum, eval_mul, eval_pow, eval_C, Finset.mul_sum, T.sA]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : (j:ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
    have h4 : G w ^ (2 * M) = (G w ^ 2) ^ (j:ℕ) * (G w ^ 2) ^ (M - (j:ℕ)) := by
      rw [← pow_add, Nat.add_sub_cancel' h3, pow_mul]
    have h5 : (G w ^ 2) ^ (M - (j:ℕ)) * D.eval (E w) ^ (M - (j:ℕ)) = 1 := by rw [← mul_pow, ← T.oD, one_pow]
    rw [h4, mul_pow (G w)]
    linear_combination (-((G w ^ 2 * A.eval (E w) ^ 2) ^ (j:ℕ)) * q j) * h5

/-- **The roots of a Baxter polynomial.**  A nonzero function of the form of Lemma 2.1 is a constant times the product of rM
factors, one for each root, the roots at the ends included. -/
theorem Trig.exists_list {s c E G : ℂ → ℂ} {A B D : ℂ[X]} (T : Trig s c E G A B D) {R : Type*} {fac : ℂ → R → ℂ}
    {κ : R → Option ℂ} (K : Coord fac κ E G) (e : Ends) {M : ℕ} {q : Fin (M+1) → ℂ} (hq : poly s c q e ≠ 0) :
    ∃ (r : Fin (e.r * M) → R) (C : ℂ), C ≠ 0 ∧ ∀ w, poly s c q e w = C * ∏ i, fac w (r i) := by
  obtain ⟨P, hd, hP⟩ := T.poly_eq e q
  have h0 : P ≠ 0 := by
    rintro rfl
    exact hq (funext fun w => by rw [hP]; simp)
  obtain ⟨r, C, hC, h⟩ := K.exists_list h0 hd
  exact ⟨r, C, hC, fun w => by rw [hP, h]⟩

#print axioms exists_roots
#print axioms roots_unique
#print axioms Coord.exists_list
#print axioms Coord.conj_perm
#print axioms Trig.exists_list
end XXZ.AnnalsGibbs.TBA.Bax
end
