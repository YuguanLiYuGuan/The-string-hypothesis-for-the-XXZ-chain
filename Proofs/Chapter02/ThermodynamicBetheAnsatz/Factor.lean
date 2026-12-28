import AnnalsGibbs.ClaudeTBAPlC
import AnnalsGibbs.ClaudeTBAPrP
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
The Baxter polynomial as a product over its roots (09_segments.tex, 13-19 and 30), for φ(w) = w/2, sin(w/2) and sinh(w/2), and the
relations of the fused eigenvalues that follow from (eq:TQ) (02_spectrum.tex, 287 and 300-306).

Periodic chains.  Q is a nonzero polynomial of degree at most M in w at Δ = 1, Q(w) = e^{-Mw/2} P(e^w) for Δ < 1, and the same
with -iw in place of w for Δ > 1.  If j and k are the lowest and the highest power of P, then j roots lie at the negative end of
the cylinder and M-k at the positive end.  Open chains.  Q is a nonzero polynomial of degree at most M in φ(w)².  The identity
φ(w)² - φ(w')² = φ(w-w')φ(w+w') gives 2M roots: both lifts ±w' of each zero, and one root at each end for each missing degree.

In every case (rL)⁻¹ log|Q| is the potential V_L up to a constant.  The product determines its roots up to a permutation, so the
real structure Q(conj w) = conj Q(w) makes the roots invariant under conjugation.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Polynomial
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open Seg Axis
open scoped LogQuad

/-! ### The roots of a polynomial as points of the sphere -/

theorem list_table {α : Type*} [DecidableEq α] (l : List α) {M : ℕ} (h : l.length = M) :
    ∃ ρ : Fin M → α, (∀ f : α → ℂ, ∏ i, f (ρ i) = (l.map f).prod) ∧ ∀ a, {i | ρ i = a}.ncard = l.count a := by
  subst h
  have e : (Finset.univ.val.map fun i : Fin l.length => l.get i) = (l : Multiset α) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  refine ⟨fun i => l.get i, fun f => ?_, fun a => ?_⟩
  · have h1 := congrArg (fun s : Multiset α => (s.map f).prod) e
    simp
  · have h1 := congrArg (Multiset.count a) e
    rw [Multiset.count_map, Multiset.coe_count] at h1
    have h2 : ({i | l.get i = a} : Set (Fin l.length)) = ((Finset.univ.filter fun i => a = l.get i : Finset _) : Set _) := by
      ext i; simp [eq_comm]
    rw [h2, Set.ncard_coe_finset, ← h1]
    rfl

/-- A polynomial of degree at most M is a multiple of a product over M points of the sphere: x ∈ ℂ occurs as often as its
multiplicity as a root, and ∞, with the factor 1, occurs M - deg P times. -/
theorem proj_roots {M : ℕ} {P : ℂ[X]} (hd : P.natDegree ≤ M) : ∃ ρ : Fin M → OnePoint ℂ,
    (∀ z, P.eval z = P.leadingCoeff * ∏ i, (ρ i).elim 1 fun x => z - x) ∧
    (∀ x : ℂ, {i | ρ i = x}.ncard = P.rootMultiplicity x) ∧ {i | ρ i = OnePoint.infty}.ncard = M - P.natDegree := by
  classical
  have hs : P.Splits := IsAlgClosed.splits P
  have hn : P.roots.toList.length = P.natDegree := by rw [Multiset.length_toList]; exact hs.natDegree_eq_card_roots.symm
  obtain ⟨ρ, h1, h2⟩ := list_table (P.roots.toList.map ((↑) : ℂ → OnePoint ℂ) ++ List.replicate (M - P.natDegree) OnePoint.infty)
    (M := M) (by simp [hn]; omega)
  refine ⟨ρ, fun z => ?_, fun x => ?_, ?_⟩
  · rw [h1 fun p => p.elim 1 fun x => z - x, hs.eval_eq_prod_roots, List.map_append, List.prod_append, List.map_replicate,
      OnePoint.elim_infty, List.prod_replicate, one_pow, mul_one, List.map_map]
    congr 1
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rfl
  · rw [h2, List.count_append, List.count_replicate, List.count_map_of_injective _ _ OnePoint.coe_injective,
      ← Multiset.coe_count, Multiset.coe_toList, count_roots]
    simp
  · rw [h2, List.count_append, List.count_replicate]
    have : List.count (OnePoint.infty : OnePoint ℂ) (P.roots.toList.map ((↑) : ℂ → OnePoint ℂ)) = 0 := by
      rw [List.count_eq_zero]
      intro h
      obtain ⟨x, -, hx⟩ := List.mem_map.1 h
      exact OnePoint.coe_ne_infty x hx
    rw [this]
    simp

/-! ### Periodic chains -/

/-- 09_segments.tex, 13-14, at Δ = 1: a nonzero polynomial Q of degree at most M is a multiple of the product over M points of the
sphere, its zeros with their multiplicities and M - deg Q times the point ∞. -/
theorem baxter_line {M : ℕ} {P : ℂ[X]} (hP : P ≠ 0) (hd : P.natDegree ≤ M) : ∃ (r : Fin M → OnePoint ℂ) (c : ℂ), c ≠ 0 ∧
    (∀ w, P.eval w = c * Qline r w) ∧ (∀ x : ℂ, {i | r i = x}.ncard = P.rootMultiplicity x) ∧
    {i | r i = OnePoint.infty}.ncard = M - P.natDegree := by
  obtain ⟨ρ, h1, h2, h3⟩ := proj_roots hd
  have h4 : ∀ p : OnePoint ℂ, ∃ c : ℂ, c ≠ 0 ∧ ∀ w : ℂ, (p.elim 1 fun x => w - x) = c * p.elim 1 fun x => (w - x) / 2 := by
    intro p
    induction p using OnePoint.rec with
    | infty => exact ⟨1, one_ne_zero, fun w => by simp⟩
    | coe x => exact ⟨2, two_ne_zero, fun w => by simp only [OnePoint.elim_some]; ring⟩
  choose c hc h5 using h4
  refine ⟨ρ, P.leadingCoeff * ∏ i, c (ρ i), mul_ne_zero (leadingCoeff_ne_zero.2 hP) (Finset.prod_ne_zero_iff.2 fun i _ => hc _),
    fun w => ?_, h2, h3⟩
  rw [h1, mul_assoc]
  unfold Qline
  rw [← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => h5 _ w)

/-- The point e^{w'} of the sphere for a root of e^{-Mw/2} P(e^w); the ends Re w = -∞ and +∞ give 0 and ∞. -/
def expP : ℂ ⊕ Bool → OnePoint ℂ :=
  Sum.elim (fun w' => ((Complex.exp w' : ℂ) : OnePoint ℂ)) fun b => cond b OnePoint.infty ((0:ℂ) : OnePoint ℂ)

/-- The point e^{-iw'} of the sphere for a root of e^{iMw/2} P(e^{-iw}); the ends Im w = -∞ and +∞ give 0 and ∞. -/
def expC : ℂ ⊕ Bool → OnePoint ℂ :=
  Sum.elim (fun w' => ((Complex.exp (-(Complex.I * w')) : ℂ) : OnePoint ℂ)) fun b => cond b OnePoint.infty ((0:ℂ) : OnePoint ℂ)

theorem expP_surj : Function.Surjective expP := by
  intro p
  induction p using OnePoint.rec with
  | infty => exact ⟨.inr true, rfl⟩
  | coe x =>
    by_cases hx : x = 0
    · exact ⟨.inr false, by rw [hx]; rfl⟩
    · exact ⟨.inl (Complex.log x), by change ((Complex.exp _ : ℂ) : OnePoint ℂ) = _; rw [Complex.exp_log hx]⟩

theorem expC_surj : Function.Surjective expC := by
  intro p
  induction p using OnePoint.rec with
  | infty => exact ⟨.inr true, rfl⟩
  | coe x =>
    by_cases hx : x = 0
    · exact ⟨.inr false, by rw [hx]; rfl⟩
    · refine ⟨.inl (Complex.I * Complex.log x), ?_⟩
      change ((Complex.exp _ : ℂ) : OnePoint ℂ) = _
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg, Complex.exp_log hx]

theorem exp_half (z : ℂ) :
    Complex.exp (z/2) * Complex.exp (z/2) = Complex.exp z ∧ Complex.exp (-(z/2)) * Complex.exp (z/2) = 1 := by
  rw [← Complex.exp_add, ← Complex.exp_add, add_halves, neg_add_cancel, Complex.exp_zero]
  exact ⟨rfl, rfl⟩

/-- One factor for φ(w) = sinh(w/2). -/
theorem factor_plane (q : ℂ ⊕ Bool) : ∃ c : ℂ, c ≠ 0 ∧ ∀ w : ℂ,
    Complex.exp (-(w/2)) * ((expP q).elim 1 fun x => Complex.exp w - x) = c * facP w q := by
  rcases q with w' | b
  · refine ⟨2 * Complex.exp (w'/2), mul_ne_zero two_ne_zero (Complex.exp_ne_zero _), fun w => ?_⟩
    change Complex.exp (-(w/2)) * (Complex.exp w - Complex.exp w') = 2 * Complex.exp (w'/2) * Complex.sinh ((w - w')/2)
    obtain ⟨h1, h2⟩ := exp_half w
    obtain ⟨h3, h4⟩ := exp_half w'
    rw [Complex.sinh, show (w - w')/2 = w/2 + -(w'/2) by ring, Complex.exp_add,
      show -(w/2 + -(w'/2)) = -(w/2) + w'/2 by ring, Complex.exp_add]
    linear_combination -Complex.exp (-(w/2)) * h1 + Complex.exp (w/2) * h2 - Complex.exp (w/2) * h4 + Complex.exp (-(w/2)) * h3
  · refine ⟨1, one_ne_zero, fun w => ?_⟩
    cases b
    · change Complex.exp (-(w/2)) * (Complex.exp w - 0) = 1 * Complex.exp (1 * (w/2))
      rw [sub_zero, ← Complex.exp_add, one_mul, one_mul]
      congr 1; ring
    · change Complex.exp (-(w/2)) * 1 = 1 * Complex.exp (-1 * (w/2))
      rw [mul_one, one_mul, neg_one_mul]

/-- One factor for φ(w) = sin(w/2). -/
theorem factor_circ (q : ℂ ⊕ Bool) : ∃ c : ℂ, c ≠ 0 ∧ ∀ w : ℂ,
    Complex.exp (Complex.I * w / 2) * ((expC q).elim 1 fun x => Complex.exp (-(Complex.I * w)) - x) = c * facC w q := by
  rcases q with w' | b
  · obtain ⟨c, hc, h⟩ := factor_plane (.inl (-(Complex.I * w')))
    refine ⟨c * -Complex.I, mul_ne_zero hc (neg_ne_zero.2 Complex.I_ne_zero), fun w => ?_⟩
    have h1 := h (-(Complex.I * w))
    change Complex.exp (-(-(Complex.I * w)/2)) * (Complex.exp (-(Complex.I * w)) - Complex.exp (-(Complex.I * w'))) =
      c * Complex.sinh ((-(Complex.I * w) - -(Complex.I * w'))/2) at h1
    change Complex.exp (Complex.I * w / 2) * (Complex.exp (-(Complex.I * w)) - Complex.exp (-(Complex.I * w'))) =
      c * -Complex.I * Complex.sin ((w - w')/2)
    rw [show (-(Complex.I * w) - -(Complex.I * w'))/2 = -((w - w')/2 * Complex.I) by ring, Complex.sinh_neg, Complex.sinh_mul_I,
      show -(-(Complex.I * w)/2) = Complex.I * w / 2 by ring] at h1
    rw [h1]; ring
  · refine ⟨1, one_ne_zero, fun w => ?_⟩
    cases b
    · change Complex.exp (Complex.I * w / 2) * (Complex.exp (-(Complex.I * w)) - 0) = 1 * Complex.exp (-1 * (Complex.I * w / 2))
      rw [sub_zero, ← Complex.exp_add, one_mul]
      congr 1; ring
    · change Complex.exp (Complex.I * w / 2) * 1 = 1 * Complex.exp (1 * (Complex.I * w / 2))
      rw [mul_one, one_mul, one_mul]

section Cylinder
variable {F : ℂ → ℂ ⊕ Bool → ℂ} {E : ℂ ⊕ Bool → OnePoint ℂ} {g m : ℂ → ℂ}

theorem per_gen (hE : Function.Surjective E) (hF : ∀ q, ∃ c : ℂ, c ≠ 0 ∧ ∀ w, m w * ((E q).elim 1 fun x => g w - x) = c * F w q)
    {M : ℕ} {P : ℂ[X]} (hP : P ≠ 0) (hd : P.natDegree ≤ M) : ∃ (r : Fin M → ℂ ⊕ Bool) (c : ℂ), c ≠ 0 ∧
    (∀ w, m w ^ M * P.eval (g w) = c * ∏ i, F w (r i)) ∧ (∀ x : ℂ, {i | E (r i) = x}.ncard = P.rootMultiplicity x) ∧
    {i | E (r i) = OnePoint.infty}.ncard = M - P.natDegree := by
  obtain ⟨ρ, h1, h2, h3⟩ := proj_roots hd
  choose r hr using fun i => hE (ρ i)
  choose c hc h5 using hF
  refine ⟨r, P.leadingCoeff * ∏ i, c (r i), mul_ne_zero (leadingCoeff_ne_zero.2 hP) (Finset.prod_ne_zero_iff.2 fun i _ => hc _),
    fun w => ?_, fun x => by simp only [hr]; exact h2 x, by simp only [hr]; exact h3⟩
  have e : m w ^ M = ∏ _i : Fin M, m w := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1, e, mul_left_comm, ← Finset.prod_mul_distrib, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [← hr i]; exact h5 _ w)
end Cylinder

/-- 09_segments.tex, 14-16, for Δ < 1: let P ≠ 0 have degree at most M.  Then e^{-Mw/2} P(e^w) is a multiple of the product of
sinh((w-w_i)/2) over M roots; j of them lie at Re w = -∞ and M-k at Re w = +∞, where j and k are the lowest and the highest power
of P, and the others are the logarithms of the nonzero zeros of P with their multiplicities. -/
theorem baxter_plane {M : ℕ} {P : ℂ[X]} (hP : P ≠ 0) (hd : P.natDegree ≤ M) : ∃ (r : Fin M → ℂ ⊕ Bool) (c : ℂ), c ≠ 0 ∧
    (∀ w, Complex.exp (-(M * w / 2)) * P.eval (Complex.exp w) = c * Qplane r w) ∧
    (∀ x : ℂ, x ≠ 0 → {i | ∃ w', r i = .inl w' ∧ Complex.exp w' = x}.ncard = P.rootMultiplicity x) ∧
    {i | r i = .inr false}.ncard = P.natTrailingDegree ∧ {i | r i = .inr true}.ncard = M - P.natDegree := by
  obtain ⟨r, c, hc, h1, h2, h3⟩ := per_gen expP_surj factor_plane hP hd
  refine ⟨r, c, hc, fun w => ?_, fun x hx => ?_, ?_, ?_⟩
  · have := h1 w
    rw [← Complex.exp_nat_mul] at this
    rw [show -(M * w / 2) = M * -(w/2) by ring]; exact this
  · rw [← h2 x]; congr 1; ext i
    rcases h : r i with w' | b
    · simp [expP, h]
    · cases b <;> simp [expP, h, Ne.symm hx]
  · rw [← rootMultiplicity_eq_natTrailingDegree', ← h2 0]; congr 1; ext i
    rcases h : r i with w' | b
    · simp [expP, h, Complex.exp_ne_zero]
    · cases b <;> simp [expP, h]
  · rw [← h3]; congr 1; ext i
    rcases h : r i with w' | b
    · simp [expP, h]
    · cases b <;> simp [expP, h]

/-- 09_segments.tex, 14-17, for Δ > 1, with -iw in place of w: e^{iMw/2} P(e^{-iw}) is a multiple of the product of sin((w-w_i)/2)
over M roots; j of them lie at Im w = -∞ and M-k at Im w = +∞, where j and k are the lowest and the highest power of P. -/
theorem baxter_circ {M : ℕ} {P : ℂ[X]} (hP : P ≠ 0) (hd : P.natDegree ≤ M) : ∃ (r : Fin M → ℂ ⊕ Bool) (c : ℂ), c ≠ 0 ∧
    (∀ w, Complex.exp (Complex.I * M * w / 2) * P.eval (Complex.exp (-(Complex.I * w))) = c * Qcirc r w) ∧
    (∀ x : ℂ, x ≠ 0 → {i | ∃ w', r i = .inl w' ∧ Complex.exp (-(Complex.I * w')) = x}.ncard = P.rootMultiplicity x) ∧
    {i | r i = .inr false}.ncard = P.natTrailingDegree ∧ {i | r i = .inr true}.ncard = M - P.natDegree := by
  obtain ⟨r, c, hc, h1, h2, h3⟩ := per_gen expC_surj factor_circ hP hd
  refine ⟨r, c, hc, fun w => ?_, fun x hx => ?_, ?_, ?_⟩
  · have := h1 w
    rw [← Complex.exp_nat_mul] at this
    rw [show Complex.I * M * w / 2 = M * (Complex.I * w / 2) by ring]; exact this
  · rw [← h2 x]; congr 1; ext i
    rcases h : r i with w' | b
    · simp [expC, h]
    · cases b <;> simp [expC, h, Ne.symm hx]
  · rw [← rootMultiplicity_eq_natTrailingDegree', ← h2 0]; congr 1; ext i
    rcases h : r i with w' | b
    · simp [expC, h, Complex.exp_ne_zero]
    · cases b <;> simp [expC, h]
  · rw [← h3]; congr 1; ext i
    rcases h : r i with w' | b
    · simp [expC, h]
    · cases b <;> simp [expC, h]

/-! ### Open chains -/

/-- 09_segments.tex, 18: φ(w)² - φ(w')² = φ(w-w')φ(w+w') for φ(w) = w/2, sin(w/2) and sinh(w/2). -/
theorem doubling (w w' : ℂ) : (w/2)^2 - (w'/2)^2 = (w - w')/2 * ((w + w')/2) ∧
    Complex.sin (w/2)^2 - Complex.sin (w'/2)^2 = Complex.sin ((w - w')/2) * Complex.sin ((w + w')/2) ∧
    Complex.sinh (w/2)^2 - Complex.sinh (w'/2)^2 = Complex.sinh ((w - w')/2) * Complex.sinh ((w + w')/2) := by
  refine ⟨by ring, ?_, ?_⟩
  · have h1 := Complex.sin_sq_add_cos_sq (w/2)
    have h2 := Complex.sin_sq_add_cos_sq (w'/2)
    rw [sub_div, add_div, Complex.sin_sub, Complex.sin_add]
    linear_combination Complex.sin (w'/2)^2 * h1 - Complex.sin (w/2)^2 * h2
  · have h1 := Complex.cosh_sq (w/2)
    have h2 := Complex.cosh_sq (w'/2)
    rw [sub_div, add_div, Complex.sinh_sub, Complex.sinh_add]
    linear_combination -(Complex.sinh (w/2))^2 * h2 + (Complex.sinh (w'/2))^2 * h1

/-- The other lift: w' ↦ -w', and the two ends are exchanged. -/
def negR : ℂ ⊕ Bool → ℂ ⊕ Bool := Sum.map Neg.neg (!·)

theorem open_gen {φ : ℂ → ℂ} {F : ℂ → ℂ ⊕ Bool → ℂ} (h1 : ∀ w w', φ w ^ 2 - φ w' ^ 2 = F w (.inl w') * F w (.inl (-w')))
    (h2 : ∀ w, F w (.inr true) * F w (.inr false) = 1) (h3 : ∀ y, ∃ w', φ w' ^ 2 = y)
    {M : ℕ} {P : ℂ[X]} (hP : P ≠ 0) (hd : P.natDegree ≤ M) : ∃ (ρ : Fin M → ℂ ⊕ Bool) (c : ℂ), c ≠ 0 ∧
    (∀ w, P.eval (φ w ^ 2) = c * ∏ i, F w (Fin.append ρ (fun i => negR (ρ i)) i)) ∧
    (∀ y : ℂ, {i | ∃ w', ρ i = .inl w' ∧ φ w' ^ 2 = y}.ncard = P.rootMultiplicity y) ∧
    {i | ∃ b, ρ i = .inr b}.ncard = M - P.natDegree := by
  obtain ⟨p, q1, q2, q3⟩ := proj_roots hd
  have h4 : ∀ x : OnePoint ℂ, ∃ q : ℂ ⊕ Bool, (∀ w, (x.elim 1 fun y => φ w ^ 2 - y) = F w q * F w (negR q)) ∧
      (∀ y : ℂ, (∃ w', q = .inl w' ∧ φ w' ^ 2 = y) ↔ x = y) ∧ ((∃ b, q = .inr b) ↔ x = OnePoint.infty) := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact ⟨.inr true, fun w => (h2 w).symm, fun y => by simp, by simp⟩
    | coe y =>
      obtain ⟨w', hw⟩ := h3 y
      refine ⟨.inl w', fun w => ?_, fun y' => ?_, by simp⟩
      · rw [← hw]; exact h1 w w'
      · simp [hw]
  choose q r1 r2 r3 using h4
  refine ⟨fun i => q (p i), P.leadingCoeff, leadingCoeff_ne_zero.2 hP, fun w => ?_, fun y => ?_, ?_⟩
  · rw [q1, Fin.prod_univ_add, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    rw [Fin.append_left, Fin.append_right]; exact r1 _ w
  · simp only [r2]; exact q2 y
  · simp only [r3]; exact q3

/-- 09_segments.tex, 17-19, at Δ = 1: a nonzero polynomial of degree at most M in φ(w)² = (w/2)² is a multiple of the product over
2M points of the sphere: both lifts ±w' of each zero, also at the branch point w' = 0, and ∞ twice for each missing degree. -/
theorem open_line {M : ℕ} {P : ℂ[X]} (hP : P ≠ 0) (hd : P.natDegree ≤ M) : ∃ (ρ : Fin M → OnePoint ℂ) (c : ℂ), c ≠ 0 ∧
    (∀ w, P.eval ((w/2)^2) = c * Qline (Fin.append ρ fun i => OnePoint.map Neg.neg (ρ i)) w) ∧
    (∀ y : ℂ, {i | ∃ w' : ℂ, ρ i = w' ∧ (w'/2)^2 = y}.ncard = P.rootMultiplicity y) ∧
    {i | ρ i = OnePoint.infty}.ncard = M - P.natDegree := by
  obtain ⟨p, q1, q2, q3⟩ := proj_roots hd
  have h4 : ∀ x : OnePoint ℂ, ∃ q : OnePoint ℂ, (∀ w : ℂ, (x.elim 1 fun y => (w/2) ^ 2 - y) =
      (q.elim 1 fun w' => (w - w')/2) * ((OnePoint.map Neg.neg q).elim 1 fun w' => (w - w')/2)) ∧
      (∀ y : ℂ, (∃ w' : ℂ, q = w' ∧ (w'/2) ^ 2 = y) ↔ x = y) ∧ (q = OnePoint.infty ↔ x = OnePoint.infty) := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact ⟨OnePoint.infty, fun w => by simp, fun y => by simp, by simp⟩
    | coe y =>
      obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq y (n := 2) two_pos
      refine ⟨((2*v : ℂ) : OnePoint ℂ), fun w => ?_, fun y' => ?_, by simp⟩
      · simp only [OnePoint.elim_some, OnePoint.map_some]
        rw [← hv]; ring
      · rw [← hv]
        constructor
        · rintro ⟨w', h1, h2⟩
          rw [← OnePoint.coe_injective h1] at h2
          rw [← h2]; congr 1; ring
        · intro h
          exact ⟨2*v, rfl, by rw [← OnePoint.coe_injective h]; ring⟩
  choose q r1 r2 r3 using h4
  refine ⟨fun i => q (p i), P.leadingCoeff, leadingCoeff_ne_zero.2 hP, fun w => ?_, fun y => ?_, ?_⟩
  · unfold Qline
    rw [q1, Fin.prod_univ_add, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    rw [Fin.append_left, Fin.append_right]; exact r1 _ w
  · simp only [r2]; exact q2 y
  · simp only [r3]; exact q3

/-- 09_segments.tex, 17-19, for Δ > 1: a nonzero polynomial of degree at most M in φ(w)² = sin²(w/2) is a multiple of the product
over 2M roots, namely both lifts ±w' of each zero, also at a branch point, and one root at each end for each missing degree. -/
theorem open_circ {M : ℕ} {P : ℂ[X]} (hP : P ≠ 0) (hd : P.natDegree ≤ M) : ∃ (ρ : Fin M → ℂ ⊕ Bool) (c : ℂ), c ≠ 0 ∧
    (∀ w, P.eval (Complex.sin (w/2) ^ 2) = c * Qcirc (Fin.append ρ fun i => negR (ρ i)) w) ∧
    (∀ y : ℂ, {i | ∃ w', ρ i = .inl w' ∧ Complex.sin (w'/2) ^ 2 = y}.ncard = P.rootMultiplicity y) ∧
    {i | ∃ b, ρ i = .inr b}.ncard = M - P.natDegree := by
  refine open_gen (φ := fun w => Complex.sin (w/2)) (F := facC) (fun w w' => ?_) (fun w => ?_) (fun y => ?_) hP hd
  · change _ = Complex.sin ((w - w')/2) * Complex.sin ((w - -w')/2)
    rw [sub_neg_eq_add]; exact (doubling w w').2.1
  · change Complex.exp (1 * _) * Complex.exp (-1 * _) = 1
    rw [← Complex.exp_add, ← add_mul]; simp
  · obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq y (n := 2) two_pos
    obtain ⟨z, hz⟩ := Complex.sin_surjective v
    exact ⟨2*z, by rw [mul_div_cancel_left₀ _ two_ne_zero, hz, hv]⟩

/-- 09_segments.tex, 17-19, for Δ < 1: the same for a nonzero polynomial of degree at most M in φ(w)² = sinh²(w/2). -/
theorem open_plane {M : ℕ} {P : ℂ[X]} (hP : P ≠ 0) (hd : P.natDegree ≤ M) : ∃ (ρ : Fin M → ℂ ⊕ Bool) (c : ℂ), c ≠ 0 ∧
    (∀ w, P.eval (Complex.sinh (w/2) ^ 2) = c * Qplane (Fin.append ρ fun i => negR (ρ i)) w) ∧
    (∀ y : ℂ, {i | ∃ w', ρ i = .inl w' ∧ Complex.sinh (w'/2) ^ 2 = y}.ncard = P.rootMultiplicity y) ∧
    {i | ∃ b, ρ i = .inr b}.ncard = M - P.natDegree := by
  refine open_gen (φ := fun w => Complex.sinh (w/2)) (F := facP) (fun w w' => ?_) (fun w => ?_) (fun y => ?_) hP hd
  · change _ = Complex.sinh ((w - w')/2) * Complex.sinh ((w - -w')/2)
    rw [sub_neg_eq_add]; exact (doubling w w').2.2
  · change Complex.exp (-1 * _) * Complex.exp (1 * _) = 1
    rw [← Complex.exp_add, ← add_mul]; simp
  · obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq y (n := 2) two_pos
    obtain ⟨z, hz⟩ := Complex.sin_surjective (v * Complex.I)
    refine ⟨2*(-(z * Complex.I)), ?_⟩
    rw [mul_div_cancel_left₀ _ two_ne_zero, Complex.sinh_neg, Complex.sinh_mul_I, hz, ← hv]
    linear_combination (v^2 * (Complex.I^2 - 1)) * Complex.I_sq

/-! ### The roots are determined by Q, and the real structure -/

/-- The product of X - x over n points of the sphere; ∞ contributes 1. -/
def polR {n : ℕ} (ρ : Fin n → OnePoint ℂ) : ℂ[X] := ∏ i, (ρ i).elim 1 fun x => X - C x

theorem polR_ne {n : ℕ} (ρ : Fin n → OnePoint ℂ) : polR ρ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
  generalize ρ i = p
  induction p using OnePoint.rec with
  | infty => exact one_ne_zero
  | coe x => exact X_sub_C_ne_zero x

theorem polR_eval {n : ℕ} (ρ : Fin n → OnePoint ℂ) (z : ℂ) : (polR ρ).eval z = ∏ i, (ρ i).elim 1 fun x => z - x := by
  unfold polR
  rw [eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  generalize ρ i = p
  induction p using OnePoint.rec with
  | infty => simp
  | coe x => simp

theorem polR_count {n : ℕ} (ρ : Fin n → OnePoint ℂ) [DecidableEq (OnePoint ℂ)] (x : ℂ) :
    (polR ρ).roots.count x = (Finset.univ.filter fun i => ρ i = x).card := by
  have h0 := polR_ne ρ
  unfold polR at h0 ⊢
  rw [roots_prod _ _ h0, Multiset.count_bind, Finset.card_filter]
  change ∑ i, _ = _
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize ρ i = p
  induction p using OnePoint.rec with
  | infty => simp
  | coe y => simp [roots_X_sub_C, Multiset.count_singleton, eq_comm]

theorem polR_deg {n : ℕ} (ρ : Fin n → OnePoint ℂ) [DecidableEq (OnePoint ℂ)] :
    (polR ρ).natDegree + (Finset.univ.filter fun i => ρ i = OnePoint.infty).card = n := by
  have h0 := polR_ne ρ
  unfold polR at h0 ⊢
  rw [natDegree_prod _ _ (Finset.prod_ne_zero_iff.1 h0), Finset.card_filter, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun i _ => (?_ : _ = 1)).trans (by simp)
  generalize ρ i = p
  induction p using OnePoint.rec with
  | infty => simp
  | coe y => simp

theorem perm_of_card {n : ℕ} {α : Type*} [DecidableEq α] {f g : Fin n → α}
    (h : ∀ a, (Finset.univ.filter fun i => f i = a).card = (Finset.univ.filter fun i => g i = a).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f (σ i) = g i := by
  have e : ∀ a, Nonempty ({i // g i = a} ≃ {i // f i = a}) := fun a => by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype, h]
  exact ⟨Equiv.ofFiberEquiv fun a => (e a).some, fun i => Equiv.ofFiberEquiv_map (fun a => (e a).some) i⟩

/-- Two products over n points of the sphere that are proportional have the same points up to a permutation. -/
theorem proj_unique {n : ℕ} {ρ ρ' : Fin n → OnePoint ℂ} {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h : ∀ z : ℂ, z ≠ 0 → c * ∏ i, ((ρ i).elim 1 fun x => z - x) = c' * ∏ i, (ρ' i).elim 1 fun x => z - x) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, ρ (σ i) = ρ' i := by
  classical
  have h1 : C c * polR ρ = C c' * polR ρ' := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0:ℂ)).infinite_compl.mono fun z hz => ?_)
    change eval z _ = eval z _
    rw [eval_mul, eval_mul, eval_C, eval_C, polR_eval, polR_eval]
    exact h z hz
  refine perm_of_card fun a => ?_
  induction a using OnePoint.rec with
  | infty =>
    have h2 := congrArg natDegree h1
    rw [natDegree_C_mul hc, natDegree_C_mul hc'] at h2
    have h3 := polR_deg ρ
    have h4 := polR_deg ρ'
    omega
  | coe x =>
    have h2 := congrArg (fun p => p.roots.count x) h1
    simp only [roots_C_mul _ hc, roots_C_mul _ hc', polR_count] at h2
    exact h2

section Cylinder
variable {F : ℂ → ℂ ⊕ Bool → ℂ} {E : ℂ ⊕ Bool → OnePoint ℂ} {g m : ℂ → ℂ}

theorem roots_det (hF : ∀ q, ∃ c : ℂ, c ≠ 0 ∧ ∀ w, m w * ((E q).elim 1 fun x => g w - x) = c * F w q) (hm : ∀ w, m w ≠ 0)
    (hg : ∀ z : ℂ, z ≠ 0 → ∃ w, g w = z) {n : ℕ} {r r' : Fin n → ℂ ⊕ Bool} {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h : ∀ w, c * ∏ i, F w (r i) = c' * ∏ i, F w (r' i)) : ∃ σ : Equiv.Perm (Fin n), ∀ i, E (r (σ i)) = E (r' i) := by
  choose k hk h1 using hF
  have h2 : ∀ (r : Fin n → ℂ ⊕ Bool) w, ∏ i, F w (r i) =
      (∏ i, (k (r i))⁻¹) * m w ^ n * ∏ i, (E (r i)).elim 1 fun x => g w - x := fun r w => by
    have e : m w ^ n = ∏ _i : Fin n, m w := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [e, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_assoc, h1, inv_mul_cancel_left₀ (hk _)]
  have h3 : ∀ r : Fin n → ℂ ⊕ Bool, (∏ i, (k (r i))⁻¹) ≠ 0 := fun r => Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hk _)
  refine proj_unique (ρ := fun i => E (r i)) (ρ' := fun i => E (r' i)) (c := c * ∏ i, (k (r i))⁻¹) (c' := c' * ∏ i, (k (r' i))⁻¹)
    (mul_ne_zero hc (h3 r)) (mul_ne_zero hc' (h3 r')) fun z hz => ?_
  obtain ⟨w, rfl⟩ := hg z hz
  have h4 := h w
  rw [h2, h2] at h4
  refine mul_left_cancel₀ (pow_ne_zero n (hm w)) ?_
  linear_combination h4

theorem real_gen (hF : ∀ q, ∃ c : ℂ, c ≠ 0 ∧ ∀ w, m w * ((E q).elim 1 fun x => g w - x) = c * F w q) (hm : ∀ w, m w ≠ 0)
    (hg : ∀ z : ℂ, z ≠ 0 → ∃ w, g w = z) {K : ℂ ⊕ Bool → ℂ ⊕ Bool}
    (hK : ∀ w q, starRingEnd ℂ (F (starRingEnd ℂ w) q) = F w (K q)) {n : ℕ} {r : Fin n → ℂ ⊕ Bool} {c : ℂ} (hc : c ≠ 0)
    {Q : ℂ → ℂ} (h : ∀ w, Q w = c * ∏ i, F w (r i)) (hQ : ∀ w, Q (starRingEnd ℂ w) = starRingEnd ℂ (Q w)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, E (r (σ i)) = E (K (r i)) := by
  refine roots_det hF hm hg (r' := fun i => K (r i)) hc ((map_ne_zero (starRingEnd ℂ)).2 hc) fun w => ?_
  have h1 := congrArg (starRingEnd ℂ) (hQ w)
  rw [Complex.conj_conj, h, h, map_mul, map_prod] at h1
  rw [← h1]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => hK w (r i))
end Cylinder

theorem coe_two_pi {x y : ℝ} {n : ℤ} (h : x = y + n * (2 * π)) : (x : Circ) = (y : Circ) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨n, by rw [h, zsmul_eq_mul]; ring⟩

theorem cylP_of_expP {q q' : ℂ ⊕ Bool} (h : expP q = expP q') : cylP q = cylP q' := by
  rcases q with w | b <;> rcases q' with w' | b'
  · have h1 : Complex.exp w = Complex.exp w' := OnePoint.coe_injective h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine congrArg Sum.inl (Prod.ext (coe_two_pi (n := n) ?_) ?_)
    · rw [hn]; simp
    · change w.re = w'.re
      rw [hn]; simp
  · cases b'
    · exact absurd (OnePoint.coe_injective h : Complex.exp w = 0) (Complex.exp_ne_zero _)
    · exact absurd h (OnePoint.coe_ne_infty _)
  · cases b
    · exact absurd (OnePoint.coe_injective h : 0 = Complex.exp w') (Complex.exp_ne_zero _).symm
    · exact absurd h (OnePoint.infty_ne_coe _)
  · cases b <;> cases b'
    · rfl
    · exact absurd h (OnePoint.coe_ne_infty _)
    · exact absurd h (OnePoint.infty_ne_coe _)
    · rfl

theorem cyl_of_expC {q q' : ℂ ⊕ Bool} (h : expC q = expC q') : cyl q = cyl q' := by
  rcases q with w | b <;> rcases q' with w' | b'
  · have h1 : Complex.exp (-(Complex.I * w)) = Complex.exp (-(Complex.I * w')) := OnePoint.coe_injective h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 : w = w' + ((-n : ℤ) : ℂ) * (2 * π) := by
      push_cast
      linear_combination Complex.I * hn + (w - w' + n * (2 * π)) * Complex.I_mul_I
    refine congrArg Sum.inl (Prod.ext (coe_two_pi (n := -n) ?_) ?_)
    · rw [h2]; simp
    · change w.im = w'.im
      rw [h2]; simp
  · cases b'
    · exact absurd (OnePoint.coe_injective h : Complex.exp _ = 0) (Complex.exp_ne_zero _)
    · exact absurd h (OnePoint.coe_ne_infty _)
  · cases b
    · exact absurd (OnePoint.coe_injective h : 0 = Complex.exp _) (Complex.exp_ne_zero _).symm
    · exact absurd h (OnePoint.infty_ne_coe _)
  · cases b <;> cases b'
    · rfl
    · exact absurd h (OnePoint.coe_ne_infty _)
    · exact absurd h (OnePoint.infty_ne_coe _)
    · rfl

/-- 09_segments.tex, 30, at Δ = 1: if Q(conj w) = conj Q(w), then the roots on the sphere are invariant under conjugation. -/
theorem real_line {n : ℕ} {r : Fin n → OnePoint ℂ} {c : ℂ} (hc : c ≠ 0) {Q : ℂ → ℂ} (h : ∀ w, Q w = c * Qline r w)
    (hQ : ∀ w, Q (starRingEnd ℂ w) = starRingEnd ℂ (Q w)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, r (σ i) = OnePoint.map (starRingEnd ℂ) (r i) := by
  have h1 : ∀ p : OnePoint ℂ, ∃ k : ℂ, k ≠ 0 ∧ ∀ w : ℂ, (p.elim 1 fun x => (w - x) / 2) = k * p.elim 1 fun x => w - x := by
    intro p
    induction p using OnePoint.rec with
    | infty => exact ⟨1, one_ne_zero, fun w => by simp⟩
    | coe x => exact ⟨1/2, by norm_num, fun w => by simp only [OnePoint.elim_some]; ring⟩
  choose k hk h2 using h1
  have h3 : ∀ w, Q w = (c * ∏ i, k (r i)) * ∏ i, (r i).elim 1 fun x => w - x := fun w => by
    rw [h, mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => h2 _ w)
  have h4 : c * ∏ i, k (r i) ≠ 0 := mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun i _ => hk _)
  refine proj_unique (ρ' := fun i => OnePoint.map (starRingEnd ℂ) (r i)) h4 ((map_ne_zero (starRingEnd ℂ)).2 h4) fun w _ => ?_
  have h5 := congrArg (starRingEnd ℂ) (hQ w)
  rw [Complex.conj_conj, h3, h3, map_mul, map_prod] at h5
  rw [← h5]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  generalize r i = p
  induction p using OnePoint.rec with
  | infty => simp
  | coe x => simp

/-- 09_segments.tex, 30, for Δ < 1: if Q(conj w) = conj Q(w), then the roots on the cylinder are invariant under conjugation. -/
theorem real_plane {n : ℕ} {r : Fin n → ℂ ⊕ Bool} {c : ℂ} (hc : c ≠ 0) {Q : ℂ → ℂ} (h : ∀ w, Q w = c * Qplane r w)
    (hQ : ∀ w, Q (starRingEnd ℂ w) = starRingEnd ℂ (Q w)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, cylP (r (σ i)) = Ang.reflCyl (cylP (r i)) := by
  have hK : ∀ w q, starRingEnd ℂ (facP (starRingEnd ℂ w) q) = facP w (Sum.map (starRingEnd ℂ) id q) := by
    rintro w (w' | b)
    · change starRingEnd ℂ (Complex.sinh _) = Complex.sinh _
      rw [← Complex.sinh_conj]; simp [Complex.conj_ofNat]
    · change starRingEnd ℂ (Complex.exp _) = Complex.exp _
      rw [← Complex.exp_conj]; cases b <;> simp [Complex.conj_ofNat]
  obtain ⟨σ, h1⟩ := real_gen factor_plane (fun w => Complex.exp_ne_zero _) (fun z hz => ⟨Complex.log z, Complex.exp_log hz⟩)
    hK hc h hQ
  refine ⟨σ, fun i => (cylP_of_expP (h1 i)).trans ?_⟩
  generalize r i = q
  rcases q with w' | b
  · change Sum.inl _ = Sum.inl _
    simp
  · rfl

/-- 09_segments.tex, 30, for Δ > 1: if Q(conj w) = conj Q(w), then the roots on the cylinder are invariant under conjugation,
which exchanges the two ends. -/
theorem real_circ {n : ℕ} {r : Fin n → ℂ ⊕ Bool} {c : ℂ} (hc : c ≠ 0) {Q : ℂ → ℂ} (h : ∀ w, Q w = c * Qcirc r w)
    (hQ : ∀ w, Q (starRingEnd ℂ w) = starRingEnd ℂ (Q w)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, cyl (r (σ i)) = conjCyl (cyl (r i)) := by
  have hK : ∀ w q, starRingEnd ℂ (facC (starRingEnd ℂ w) q) = facC w (Sum.map (starRingEnd ℂ) (!·) q) := by
    rintro w (w' | b)
    · change starRingEnd ℂ (Complex.sin _) = Complex.sin _
      rw [← Complex.sin_conj]; simp [Complex.conj_ofNat]
    · change starRingEnd ℂ (Complex.exp _) = Complex.exp _
      rw [← Complex.exp_conj]; cases b <;> simp [Complex.conj_ofNat, neg_div]
  obtain ⟨σ, h1⟩ := real_gen factor_circ (fun w => Complex.exp_ne_zero _)
    (fun z hz => ⟨Complex.I * Complex.log z, by rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg, Complex.exp_log hz]⟩)
    hK hc h hQ
  refine ⟨σ, fun i => (cyl_of_expC (h1 i)).trans ?_⟩
  generalize r i = q
  rcases q with w' | b
  · change Sum.inl _ = Sum.inl _
    simp
  · rfl

/-! ### The potentials -/

/-- 09_segments.tex, 13, at Δ = 1: V_L = (rL)⁻¹ log|Q| up to a constant, almost everywhere, for μ_L = N⁻¹ Σ_i δ_{w_i}, N = rL. -/
theorem log_line (N : ℕ) {n : ℕ} (r : Fin n → OnePoint ℂ) {c : ℂ} (hc : c ≠ 0) {Q : ℂ → ℂ} (h : ∀ w, Q w = c * Qline r w) :
    ∃ κ : ℝ, ∀ᵐ p : ℝ × ℝ, Q (wL p) ≠ 0 ∧ lg N (Q (wL p)) = LogQuad.V (rootM N r) (wL p) + κ := by
  refine ⟨lg N c + κline N r, ?_⟩
  filter_upwards [ae_not_root (mX := (volume : Measure ℝ)) fun i => (r i).elim 0 Complex.im] with p hp
  obtain ⟨h1, h2⟩ := Qline_lg N r (w := wL p) fun i h1 => hp i (by rw [h1]; simp [wL])
  rw [h]
  exact ⟨mul_ne_zero hc h1, by rw [lg_mul hc h1, h2]; ring⟩

/-- 09_segments.tex, 13, for Δ > 1: V_L = (rL)⁻¹ log|Q| up to a constant, almost everywhere. -/
theorem log_circ (N : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {c : ℂ} (hc : c ≠ 0) {Q : ℂ → ℂ} (h : ∀ w, Q w = c * Qcirc r w) :
    ∃ κ : ℝ, ∀ᵐ p : ℝ × ℝ, Q (wL p) ≠ 0 ∧ lg N (Q (wL p)) = VC (rootM N (cyl ∘ r)) (p.1 : Circ) p.2 + κ := by
  refine ⟨lg N c + κcirc N r, ?_⟩
  filter_upwards [ae_not_root (mX := (volume : Measure ℝ)) fun i => Sum.elim Complex.im (fun _ => (0:ℝ)) (r i)] with p hp
  obtain ⟨h1, h2⟩ := Qcirc_lg N r (p := p) (meas_kerCyl _ _) fun i => by
    have h3 := hp i
    generalize r i = q at h3 ⊢
    rcases q with w' | b
    · exact h3
    · exact (lt_add_one p.2).ne
  rw [h]
  exact ⟨mul_ne_zero hc h1, by rw [lg_mul hc h1, h2]; ring⟩

/-- 09_segments.tex, 13, for Δ < 1: V_L = (rL)⁻¹ log|Q| up to a constant, almost everywhere. -/
theorem log_plane (N : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {c : ℂ} (hc : c ≠ 0) {Q : ℂ → ℂ} (h : ∀ w, Q w = c * Qplane r w) :
    ∃ κ : ℝ, ∀ᵐ p : ℝ × ℝ, Q (wL p) ≠ 0 ∧ lg N (Q (wL p)) = VC (rootM N (cylP ∘ r)) (p.2 : Circ) p.1 + κ := by
  refine ⟨lg N c + κplane N r, ?_⟩
  filter_upwards [ae_not_rootP r] with p hp
  obtain ⟨h1, h2⟩ := Qplane_lg_wL N r (x := p.1) (u := p.2) hp
  rw [h]
  exact ⟨mul_ne_zero hc h1, by rw [lg_mul hc h1]; linarith⟩

/-! ### The edge factors and the relation (eq:TQ) -/

namespace Ends
section Coeff
variable (s c : ℂ → ℂ) (η : ℂ) (L : ℕ)

/-- The coefficient a of (eq:TQ) at zero site shifts: 𝗌(u+η)^L for periodic chains and 𝗌(2u+2η)B(u)𝗌(u+η)^{2L}/𝗌(2u+η) for open
chains. -/
def a : Ends → ℂ → ℂ
  | per _ _ => fun u => s (u + η) ^ L
  | op gm gp => fun u => s (2*u + 2*η) * BEnd s c η gm gp u * s (u + η) ^ (2*L) / s (2*u + η)

/-- The coefficient d of (eq:TQ) at zero site shifts: 𝔱𝗌(u)^L for periodic chains and 𝗌(2u)B(-u-η)𝗌(u)^{2L}/𝗌(2u+η) for open
chains. -/
def d : Ends → ℂ → ℂ
  | per tw _ => fun u => tw * s u ^ L
  | op gm gp => fun u => s (2*u) * BEnd s c η gm gp (-u - η) * s u ^ (2*L) / s (2*u + η)

/-- 02_spectrum.tex, 287: the edge factors satisfy h_{j+1} d(u_j) = h_j a(u_j) at u_j = w/2 + jη. -/
theorem h_succ (e : Ends) {j : ℕ} {w : ℂ} (hd : e.d s c η L (w/2 + j*η) ≠ 0) :
    e.h s c η L (j+1) w * e.d s c η L (w/2 + j*η) = e.h s c η L j w * e.a s c η L (w/2 + j*η) := by
  cases e with
  | per tw ht =>
    change hPer s η tw L (j+1) w * (tw * s (w/2 + j*η) ^ L) = hPer s η tw L j w * s (w/2 + j*η + η) ^ L
    unfold hPer
    rw [show w/2 + ((j+1 : ℕ) : ℂ)*η = w/2 + j*η + η by push_cast; ring, pow_succ]
    field_simp
  | op gm gp =>
    change hOpen s c η gm gp L (j+1) w * (s (2*(w/2 + j*η)) * BEnd s c η gm gp (-(w/2 + j*η) - η) * s (w/2 + j*η) ^ (2*L) /
      s (2*(w/2 + j*η) + η)) = hOpen s c η gm gp L j w * (s (2*(w/2 + j*η) + 2*η) * BEnd s c η gm gp (w/2 + j*η) *
      s (w/2 + j*η + η) ^ (2*L) / s (2*(w/2 + j*η) + η))
    have h1 : BEnd s c η gm gp (-(w/2 + j*η) - η) ≠ 0 := fun h => hd (by
      change s (2*(w/2 + j*η)) * BEnd s c η gm gp (-(w/2 + j*η) - η) * s (w/2 + j*η) ^ (2*L) / s (2*(w/2 + j*η) + η) = 0
      rw [h]; simp)
    unfold hOpen
    rw [rEnd_succ, show w/2 + ((j+1 : ℕ) : ℂ)*η = w/2 + j*η + η by push_cast; ring,
      show -(w/2 + j*η + η) = -(w/2 + j*η) - η by ring, show 2*(w/2 + j*η + η) = 2*(w/2 + j*η) + 2*η by ring]
    generalize w/2 + (j:ℂ)*η = u at h1 ⊢
    generalize BEnd s c η gm gp (-u - η) = b1 at h1 ⊢
    generalize rEnd s c η gm gp j w = r
    simp only [div_eq_mul_inv]
    linear_combination (r * (BEnd s c η gm gp u * (BEnd s c η gm gp (-u))⁻¹) * (s (2*u + 2*η) * s (u + η) ^ (2*L)) *
      (s (2*u) * s u ^ (2*L) * (s (2*u + η))⁻¹)) * mul_inv_cancel₀ h1

variable {s c}

/-- 02_spectrum.tex, 287: h_{j+1}/h_j = a(u_j)/d(u_j) for all j at almost every w, and none of the four numbers vanishes. -/
theorem h_ratio_ae (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hs0 : s 0 = 0) (hc0 : c 0 ≠ 0)
    (hs1 : ∃ v, s v ≠ 0) : ∀ᵐ p : ℝ × ℝ, ∀ j : ℕ, e.h s c η L j (wL p) ≠ 0 ∧ e.a s c η L (wL p/2 + j*η) ≠ 0 ∧
      e.d s c η L (wL p/2 + j*η) ≠ 0 ∧
      e.h s c η L (j+1) (wL p) / e.h s c η L j (wL p) = e.a s c η L (wL p/2 + j*η) / e.d s c η L (wL p/2 + j*η) := by
  have h1 : ∀ (k b : ℂ), k ≠ 0 → ∀ᵐ p : ℝ × ℝ, s (k * wL p + b) ≠ 0 := fun k b hk => by
    obtain ⟨v, hv⟩ := hs1
    refine entire_ae (F := fun w => s (k * w + b)) (hs.comp (by fun_prop)) ⟨(v - b)/k, ?_⟩
    rwa [mul_div_cancel₀ _ hk, sub_add_cancel]
  refine ae_all_iff.2 fun j => ?_
  have h2 : (∀ᵐ p : ℝ × ℝ, e.a s c η L (wL p/2 + j*η) ≠ 0) ∧ ∀ᵐ p : ℝ × ℝ, e.d s c η L (wL p/2 + j*η) ≠ 0 := by
    cases e with
    | per tw ht =>
      constructor
      · filter_upwards [h1 (1/2) (j*η + η) (by norm_num)] with p hp
        refine pow_ne_zero _ ?_
        rwa [show wL p/2 + j*η + η = 1/2 * wL p + (j*η + η) by ring]
      · filter_upwards [h1 (1/2) (j*η) (by norm_num)] with p hp
        refine mul_ne_zero ht (pow_ne_zero _ ?_)
        rwa [show wL p/2 + j*η = 1/2 * wL p + j*η by ring]
    | op gm gp =>
      constructor
      · filter_upwards [h1 1 (2*(j*η) + 2*η) one_ne_zero, h1 (1/2) (j*η + η) (by norm_num), h1 1 (2*(j*η) + η) one_ne_zero,
          BEnd_ae η gm gp hs hc hs0 hc0 (a := 1/2) (by norm_num) (j*η)] with p a1 a2 a3 a4
        refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ ?_)) ?_
        · rwa [show 2*(wL p/2 + j*η) + 2*η = 1 * wL p + (2*(j*η) + 2*η) by ring]
        · rwa [show wL p/2 + j*η = 1/2 * wL p + j*η by ring]
        · rwa [show wL p/2 + j*η + η = 1/2 * wL p + (j*η + η) by ring]
        · rwa [show 2*(wL p/2 + j*η) + η = 1 * wL p + (2*(j*η) + η) by ring]
      · filter_upwards [h1 1 (2*(j*η)) one_ne_zero, h1 (1/2) (j*η) (by norm_num), h1 1 (2*(j*η) + η) one_ne_zero,
          BEnd_ae η gm gp hs hc hs0 hc0 (a := -(1/2)) (by norm_num) (-(j*η) - η)] with p a1 a2 a3 a4
        refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ ?_)) ?_
        · rwa [show 2*(wL p/2 + j*η) = 1 * wL p + 2*(j*η) by ring]
        · rwa [show -(wL p/2 + j*η) - η = -(1/2) * wL p + (-(j*η) - η) by ring]
        · rwa [show wL p/2 + j*η = 1/2 * wL p + j*η by ring]
        · rwa [show 2*(wL p/2 + j*η) + η = 1 * wL p + (2*(j*η) + η) by ring]
  filter_upwards [e.c₀_ae (η := η) hs hc hs0 hc0 hs1 j, h1 (1/2) (j*η) (by norm_num), h2.1, h2.2] with p a1 a2 a3 a4
  have a5 : e.h s c η L j (wL p) ≠ 0 := by
    rw [e.h_eq]
    refine mul_ne_zero a1 (pow_ne_zero _ ?_)
    rwa [show wL p/2 + j*η = 1/2 * wL p + j*η by ring]
  refine ⟨a5, a3, a4, ?_⟩
  rw [div_eq_div_iff a5 a4, e.h_succ s c η L a4, mul_comm]
end Coeff

/-- 02_spectrum.tex, 305-306: h_{l+i}(w) = k_i(w) h_l(w+2iη) with k_i = 𝔱^{-i} for periodic and k_i = r_i for open chains. -/
theorem h_shift (e : Ends) (s c : ℂ → ℂ) (η : ℂ) (L i l : ℕ) (w : ℂ) :
    e.h s c η L (l+i) w = Ang.Edge.fac s c η e i w * e.h s c η L l (w + 2*i*η) := by
  have h : w/2 + ((l + i : ℕ) : ℂ) * η = (w + 2*i*η)/2 + l*η := by push_cast; ring
  cases e with
  | per tw ht =>
    change (tw ^ (l+i))⁻¹ * _ = (tw ^ i)⁻¹ * ((tw ^ l)⁻¹ * _)
    rw [h, pow_add, mul_inv]; ring
  | op gm gp =>
    change hOpen s c η gm gp L (l+i) w = rEnd s c η gm gp i w * hOpen s c η gm gp L l (w + 2*i*η)
    unfold hOpen
    rw [Ang.Edge.rEnd_add, h]; ring
end Ends

/-! ### The recursion of the fused eigenvalues -/

section Rec
variable {h Q a d τ : ℕ → ℂ}

/-- 02_spectrum.tex, 301, with j = m+1: d_m F_{i,m+2} = τ_m F_{i,m+1} - a_m F_{i,m} for i ≤ m. -/
theorem Fu_rec (hQ : ∀ l, Q l ≠ 0) (hh : ∀ l, h (l+1) * d l = h l * a l) (TQ : ∀ l, τ l * Q (l+1) = a l * Q l + d l * Q (l+2))
    {i m : ℕ} (him : i ≤ m) : d m * Fu h Q i (m+2) = τ m * Fu h Q i (m+1) - a m * Fu h Q i m := by
  unfold Fu
  rw [sum_last _ (show i ≤ m+1 by omega), sum_last _ him]
  have e : a m * Q m * Yr h Q m = d m * Q (m+2) * Yr h Q (m+1) := by
    unfold Yr
    have h1 := hQ m; have h2 := hQ (m+1); have h3 := hQ (m+2)
    have h4 := hh m
    rw [show m + 1 + 1 = m + 2 from rfl]
    field_simp
    linear_combination -h4
  generalize (∑ l ∈ Finset.Ico i m, Yr h Q l) = S
  linear_combination (-(Q i * (S + Yr h Q m))) * TQ m - Q i * e

/-- The matrices of 02_spectrum.tex, 300-302: 𝐅_ii = 0, 𝐅_{i,i+1} = h_i and d_{j-1} 𝐅_{i,j+1} = 𝐓_{j-1} 𝐅_ij - a_{j-1} 𝐅_{i,j-1}
for j > i, where 𝐓_l is the transfer matrix at u_l; `fusedOp h a d T i n` is 𝐅_{i,i+n}. -/
def fusedOp {A : Type*} [Ring A] [Algebra ℂ A] (h a d : ℕ → ℂ) (T : ℕ → A) (i : ℕ) : ℕ → A
  | 0 => 0
  | 1 => algebraMap ℂ A (h i)
  | n+2 => (d (i+n))⁻¹ • (T (i+n) * fusedOp h a d T i (n+1) - a (i+n) • fusedOp h a d T i n)

theorem fusedOp_comm_left {A : Type*} [Ring A] [Algebra ℂ A] {h a d : ℕ → ℂ} {T : ℕ → A} {B : A} (hB : ∀ l, Commute (T l) B)
    (i : ℕ) :
    ∀ n, Commute (fusedOp h a d T i n) B ∧ Commute (fusedOp h a d T i (n+1)) B
  | 0 => ⟨Commute.zero_left B, Algebra.commutes (h i) B⟩
  | n+1 => by
    obtain ⟨h1, h2⟩ := fusedOp_comm_left hB i n
    exact ⟨h2, (((hB _).mul_left h2).sub_left (h1.smul_left _)).smul_left _⟩

/-- 02_spectrum.tex, 302: if the transfer matrices commute, then so do the fused matrices, also at two different values of w. -/
theorem fusedOp_commute {A : Type*} [Ring A] [Algebra ℂ A] {h a d h' a' d' : ℕ → ℂ} {T T' : ℕ → A}
    (hT : ∀ l m, Commute (T l) (T' m)) (i n i' n' : ℕ) : Commute (fusedOp h a d T i n) (fusedOp h' a' d' T' i' n') :=
  (fusedOp_comm_left (fun l => ((fusedOp_comm_left (fun m => (hT l m).symm) i' n').1).symm) i n).1

/-- 02_spectrum.tex, 302: on a joint eigenvector v with 𝐓_l v = τ_l v the fused matrix 𝐅_{i,i+n} has the eigenvalue F_{i,i+n}, for
every nonvanishing solution Q of (eq:TQ). -/
theorem fusedOp_apply {V : Type*} [AddCommGroup V] [Module ℂ V] {T : ℕ → Module.End ℂ V} {v : V} (hv : ∀ l, T l v = τ l • v)
    (hQ : ∀ l, Q l ≠ 0) (hd : ∀ l, d l ≠ 0) (hh : ∀ l, h (l+1) * d l = h l * a l)
    (TQ : ∀ l, τ l * Q (l+1) = a l * Q l + d l * Q (l+2)) (i : ℕ) :
    ∀ n, fusedOp h a d T i n v = Fu h Q i (i+n) • v ∧ fusedOp h a d T i (n+1) v = Fu h Q i (i+n+1) • v
  | 0 => by
    rw [Nat.add_zero, Fu_self, Fu_succ hQ, zero_smul]
    exact ⟨rfl, Module.algebraMap_end_apply ℂ ℂ V (h i) v⟩
  | n+1 => by
    obtain ⟨h1, h2⟩ := fusedOp_apply hv hQ hd hh TQ i n
    refine ⟨h2, ?_⟩
    change (d (i+n))⁻¹ • (T (i+n) (fusedOp h a d T i (n+1) v) - a (i+n) • fusedOp h a d T i n v) = _
    rw [h1, h2, map_smul, hv, smul_smul, smul_smul, ← sub_smul, smul_smul]
    congr 1
    rw [show i + (n+1) + 1 = i + n + 2 by ring, inv_mul_eq_iff_eq_mul₀ (hd _), Fu_rec hQ hh TQ (Nat.le_add_right i n)]
    ring

/-- 02_spectrum.tex, 302-303: the fused eigenvalues do not depend on the choice of the solution Q of (eq:TQ). -/
theorem Fu_choice {Q' : ℕ → ℂ} (hQ : ∀ l, Q l ≠ 0) (hQ' : ∀ l, Q' l ≠ 0) (hd : ∀ l, d l ≠ 0) (hh : ∀ l, h (l+1) * d l = h l * a l)
    (TQ : ∀ l, τ l * Q (l+1) = a l * Q l + d l * Q (l+2)) (TQ' : ∀ l, τ l * Q' (l+1) = a l * Q' l + d l * Q' (l+2)) (i n : ℕ) :
    Fu h Q i (i+n) = Fu h Q' i (i+n) := by
  have hv : ∀ l, (algebraMap ℂ (Module.End ℂ ℂ) (τ l)) (1:ℂ) = τ l • (1:ℂ) := fun l => Module.algebraMap_end_apply ℂ ℂ ℂ (τ l) 1
  have h1 := (fusedOp_apply (T := fun l => algebraMap ℂ (Module.End ℂ ℂ) (τ l)) hv hQ hd hh TQ i n).1
  have h2 := (fusedOp_apply (T := fun l => algebraMap ℂ (Module.End ℂ ℂ) (τ l)) hv hQ' hd hh TQ' i n).1
  rw [h1] at h2
  simpa using h2
end Rec

section Fused
variable (e : Ends) {s c : ℂ → ℂ} {t : ℝ} {L : ℕ} {Q τ : ℂ → ℂ} {w : ℂ}

theorem TQ_seq (hd : ∀ l : ℕ, e.d s c (t * Complex.I) L (w/2 + l*(t * Complex.I)) ≠ 0)
    (TQ : ∀ u, e.d s c (t * Complex.I) L u ≠ 0 → τ u * Q (2*u + t * Complex.I) =
      e.a s c (t * Complex.I) L u * Q (2*u - t * Complex.I) + e.d s c (t * Complex.I) L u * Q (2*u + 3*(t * Complex.I))) (l : ℕ) :
    τ (w/2 + l*(t * Complex.I)) * Q (w + ((2*((l+1 : ℕ):ℝ) - 1) * t : ℝ) * Complex.I) =
      e.a s c (t * Complex.I) L (w/2 + l*(t * Complex.I)) * Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) +
      e.d s c (t * Complex.I) L (w/2 + l*(t * Complex.I)) * Q (w + ((2*((l+2 : ℕ):ℝ) - 1) * t : ℝ) * Complex.I) := by
  have h1 := TQ _ (hd l)
  rw [show 2*(w/2 + l*(t * Complex.I)) + t * Complex.I = w + ((2*((l+1 : ℕ):ℝ) - 1) * t : ℝ) * Complex.I by push_cast; ring,
    show 2*(w/2 + l*(t * Complex.I)) - t * Complex.I = w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I by push_cast; ring,
    show 2*(w/2 + l*(t * Complex.I)) + 3*(t * Complex.I) = w + ((2*((l+2 : ℕ):ℝ) - 1) * t : ℝ) * Complex.I by
      push_cast; ring] at h1
  exact h1

/-- 02_spectrum.tex, 300-301: let τ and Q satisfy (eq:TQ) and let u_l = w/2 + lη, η = it.  Then F_{i,i+1} = h_i,
F_{i,i+2} = h_i τ(u_i)/d(u_i), and d(u_{j-1}) F_{i,j+1} = τ(u_{j-1}) F_ij - a(u_{j-1}) F_{i,j-1} for j = m+1 > i. -/
theorem fused_TQ (hQ : ∀ l : ℕ, Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0)
    (hd : ∀ l : ℕ, e.d s c (t * Complex.I) L (w/2 + l*(t * Complex.I)) ≠ 0)
    (TQ : ∀ u, e.d s c (t * Complex.I) L u ≠ 0 → τ u * Q (2*u + t * Complex.I) =
      e.a s c (t * Complex.I) L u * Q (2*u - t * Complex.I) + e.d s c (t * Complex.I) L u * Q (2*u + 3*(t * Complex.I))) (i : ℕ) :
    fused (e.h s c (t * Complex.I) L) Q t i (i+1) w = e.h s c (t * Complex.I) L i w ∧
    fused (e.h s c (t * Complex.I) L) Q t i (i+2) w =
      e.h s c (t * Complex.I) L i w * τ (w/2 + i*(t * Complex.I)) / e.d s c (t * Complex.I) L (w/2 + i*(t * Complex.I)) ∧
    ∀ m, i ≤ m → e.d s c (t * Complex.I) L (w/2 + m*(t * Complex.I)) * fused (e.h s c (t * Complex.I) L) Q t i (m+2) w =
      τ (w/2 + m*(t * Complex.I)) * fused (e.h s c (t * Complex.I) L) Q t i (m+1) w -
      e.a s c (t * Complex.I) L (w/2 + m*(t * Complex.I)) * fused (e.h s c (t * Complex.I) L) Q t i m w := by
  have h1 : fused (e.h s c (t * Complex.I) L) Q t i (i+1) w = e.h s c (t * Complex.I) L i w := Fu_succ hQ i
  have h2 : ∀ m, i ≤ m → e.d s c (t * Complex.I) L (w/2 + m*(t * Complex.I)) * fused (e.h s c (t * Complex.I) L) Q t i (m+2) w =
      τ (w/2 + m*(t * Complex.I)) * fused (e.h s c (t * Complex.I) L) Q t i (m+1) w -
      e.a s c (t * Complex.I) L (w/2 + m*(t * Complex.I)) * fused (e.h s c (t * Complex.I) L) Q t i m w := fun m hm =>
    Fu_rec (h := fun l => e.h s c (t * Complex.I) L l w) (a := fun l => e.a s c (t * Complex.I) L (w/2 + l*(t * Complex.I)))
      (d := fun l => e.d s c (t * Complex.I) L (w/2 + l*(t * Complex.I))) (τ := fun l => τ (w/2 + l*(t * Complex.I))) hQ
      (fun l => e.h_succ s c _ L (hd l)) (TQ_seq e hd TQ) hm
  refine ⟨h1, ?_, h2⟩
  have h3 := h2 i le_rfl
  have h4 : fused (e.h s c (t * Complex.I) L) Q t i i w = 0 := Fu_self i
  rw [h1, h4, mul_zero, sub_zero] at h3
  rw [eq_div_iff (hd i), mul_comm, h3, mul_comm]

/-- 02_spectrum.tex, 300-301, at almost every w: the conditions of `fused_TQ` hold if Q vanishes only on a null set. -/
theorem fused_TQ_ae (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hs0 : s 0 = 0) (hc0 : c 0 ≠ 0) (hs1 : ∃ v, s v ≠ 0)
    (hQ : ∀ᵐ p : ℝ × ℝ, Q (wL p) ≠ 0) (TQ : ∀ u, e.d s c (t * Complex.I) L u ≠ 0 → τ u * Q (2*u + t * Complex.I) =
      e.a s c (t * Complex.I) L u * Q (2*u - t * Complex.I) + e.d s c (t * Complex.I) L u * Q (2*u + 3*(t * Complex.I))) :
    ∀ᵐ p : ℝ × ℝ, ∀ i : ℕ,
      fused (e.h s c (t * Complex.I) L) Q t i (i+1) (wL p) = e.h s c (t * Complex.I) L i (wL p) ∧
      fused (e.h s c (t * Complex.I) L) Q t i (i+2) (wL p) = e.h s c (t * Complex.I) L i (wL p) *
        τ (wL p/2 + i*(t * Complex.I)) / e.d s c (t * Complex.I) L (wL p/2 + i*(t * Complex.I)) ∧
      ∀ m, i ≤ m → e.d s c (t * Complex.I) L (wL p/2 + m*(t * Complex.I)) * fused (e.h s c (t * Complex.I) L) Q t i (m+2) (wL p) =
        τ (wL p/2 + m*(t * Complex.I)) * fused (e.h s c (t * Complex.I) L) Q t i (m+1) (wL p) -
        e.a s c (t * Complex.I) L (wL p/2 + m*(t * Complex.I)) * fused (e.h s c (t * Complex.I) L) Q t i m (wL p) := by
  filter_upwards [ae_all_iff.2 fun l : ℕ => ae_shift (mX := (volume : Measure ℝ)) hQ ((2*(l:ℝ) - 1) * t),
    e.h_ratio_ae (t * Complex.I) L hs hc hs0 hc0 hs1] with p h1 h2 i
  exact fused_TQ e (fun l => by rw [wL_add]; exact h1 l) (fun l => (h2 l).2.2.1) TQ i

/-- 02_spectrum.tex, 302: let 𝐓(u) be linear maps with 𝐓(u)v = τ(u)v and let τ and Q satisfy (eq:TQ).  Then the matrix defined by
the recursion with 𝐓 in place of τ has the eigenvalue F_{i,i+n}(w) on v. -/
theorem fused_eigen {V : Type*} [AddCommGroup V] [Module ℂ V] {T : ℂ → Module.End ℂ V} {v : V} (hv : ∀ u, T u v = τ u • v)
    (hQ : ∀ l : ℕ, Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0)
    (hd : ∀ l : ℕ, e.d s c (t * Complex.I) L (w/2 + l*(t * Complex.I)) ≠ 0)
    (TQ : ∀ u, e.d s c (t * Complex.I) L u ≠ 0 → τ u * Q (2*u + t * Complex.I) =
      e.a s c (t * Complex.I) L u * Q (2*u - t * Complex.I) + e.d s c (t * Complex.I) L u * Q (2*u + 3*(t * Complex.I)))
    (i n : ℕ) :
    fusedOp (fun l => e.h s c (t * Complex.I) L l w) (fun l => e.a s c (t * Complex.I) L (w/2 + l*(t * Complex.I)))
      (fun l => e.d s c (t * Complex.I) L (w/2 + l*(t * Complex.I))) (fun l => T (w/2 + l*(t * Complex.I))) i n v =
      fused (e.h s c (t * Complex.I) L) Q t i (i+n) w • v :=
  (fusedOp_apply (τ := fun l => τ (w/2 + l*(t * Complex.I))) (fun _ => hv _) hQ hd (fun l => e.h_succ s c _ L (hd l))
    (TQ_seq e hd TQ) i n).1

/-- 02_spectrum.tex, 305-306: F_{a+i,b+i}(w) = k_i(w) F_ab(w+2iη) with k_i = 𝔱^{-i} for periodic and k_i = r_i for open chains. -/
theorem fused_shift (s c : ℂ → ℂ) (t : ℝ) (L : ℕ) (Q : ℂ → ℂ) (i a b : ℕ) (w : ℂ) :
    fused (e.h s c (t * Complex.I) L) Q t (a+i) (b+i) w =
      Ang.Edge.fac s c (t * Complex.I) e i w * fused (e.h s c (t * Complex.I) L) Q t a b (w + 2*i*(t * Complex.I)) := by
  unfold fused
  rw [Ang.Fu_shift, ← Ang.Fu_mul]
  simp only [e.h_shift]
  congr 1
  funext l
  congr 1
  push_cast; ring

/-- The fused eigenvalues do not change if Q is multiplied by a nonzero constant. -/
theorem fused_smul (h : ℕ → ℂ → ℂ) (t : ℝ) {c : ℂ} (hc : c ≠ 0) (Q : ℂ → ℂ) (i j : ℕ) (w : ℂ) :
    fused h (fun w => c * Q w) t i j w = fused h Q t i j w := by
  unfold fused Fu
  rw [show ∀ x y S : ℂ, c * x * (c * y) * S = x * y * (c * c * S) from fun x y S => by ring, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  unfold Yr
  rw [show ∀ x y : ℂ, c * x * (c * y) = c * c * (x * y) from fun x y => by ring, ← mul_div_assoc,
    mul_div_mul_left _ _ (mul_ne_zero hc hc)]
end Fused

#print axioms baxter_line
#print axioms baxter_plane
#print axioms baxter_circ
#print axioms doubling
#print axioms open_line
#print axioms open_plane
#print axioms open_circ
#print axioms real_line
#print axioms real_plane
#print axioms real_circ
#print axioms log_line
#print axioms log_plane
#print axioms log_circ
#print axioms Ends.h_ratio_ae
#print axioms fusedOp_commute
#print axioms Fu_choice
#print axioms fused_TQ_ae
#print axioms fused_eigen
#print axioms fused_shift
#print axioms fused_smul

end XXZ.AnnalsGibbs.TBA.Lim
end
