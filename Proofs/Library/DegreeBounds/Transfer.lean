import Mathlib
import XXZ.Step37Defs

/-! Step 37. Basic properties of the gate form of the double-row transfer matrix
(definitions `Conf`, `bondFlip`, `gate`, `row`, `doubleRow`, `lift`, `transfer` of
`Step37Defs`), over any commutative ring, for a chain of `L` sites and a sector with `M`
occupied sites.

* `bondFlip` is an involution; membership; its fixed points.
* The gates, the double row and the transfer matrix are symmetric.
* Gates, rows, double rows and the transfer matrix commute with ring homomorphisms.
* The transfer matrix is even in the weight `c`: `transfer a b (-c) = transfer a b c`.
  The proof conjugates the gates with the diagonal sign matrices `tr_Z`. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {R : Type*} [CommRing R] {L M : ℕ}

/-! ### The exchange of two neighbouring sites -/

theorem mem_bondFlip (j : Fin L) (S : Conf L) (r : Fin (L+1)) :
    r ∈ bondFlip j S ↔ Equiv.swap j.castSucc j.succ r ∈ S := by
  unfold bondFlip
  rw [Finset.mem_map_equiv, Equiv.symm_swap]

theorem bondFlip_bondFlip (j : Fin L) (S : Conf L) : bondFlip j (bondFlip j S) = S := by
  ext r
  rw [mem_bondFlip, mem_bondFlip, Equiv.swap_apply_self]

theorem bondFlip_eq_self (j : Fin L) (S : Conf L) :
    bondFlip j S = S ↔ (j.castSucc ∈ S ↔ j.succ ∈ S) := by
  constructor
  · intro h
    have h1 := mem_bondFlip j S j.castSucc
    rw [h, Equiv.swap_apply_left] at h1
    exact h1
  · intro h
    ext r
    rw [mem_bondFlip]
    by_cases h1 : r = j.castSucc
    · rw [h1, Equiv.swap_apply_left]
      exact h.symm
    · by_cases h2 : r = j.succ
      · rw [h2, Equiv.swap_apply_right]
        exact h
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- `S' = bondFlip j S` is a symmetric relation. -/
theorem tr_eq_bondFlip_comm (j : Fin L) (S' S : Conf L) :
    S' = bondFlip j S ↔ S = bondFlip j S' := by
  constructor
  · intro e
    rw [e, bondFlip_bondFlip]
  · intro e
    rw [e, bondFlip_bondFlip]

/-! ### Entries -/

theorem tr_gate_apply (a b c : R) (j : Fin L) (S' S : Conf L) :
    gate a b c j S' S =
      if S' = S then (if (j.castSucc ∈ S ↔ j.succ ∈ S) then a else c)
      else if S' = bondFlip j S then b else 0 := rfl

theorem tr_transfer_apply (a b c : R) (s' s : Sector L M) :
    transfer a b c s' s = doubleRow a b c (lift s') (lift s)
      + doubleRow a b c (insert 0 (lift s')) (insert 0 (lift s)) := rfl

/-- The auxiliary site is empty in a lifted chain configuration. -/
theorem tr_zero_notMem_lift (s : Sector L M) : (0 : Fin (L+1)) ∉ lift s := by
  unfold lift
  rw [Finset.mem_map]
  rintro ⟨x, _, hx⟩
  exact Fin.succ_ne_zero x hx

theorem tr_succ_mem_lift (s : Sector L M) (x : Fin L) : x.succ ∈ lift s ↔ x ∈ s.val := by
  unfold lift
  exact Finset.mem_map' (Fin.succEmb L)

theorem tr_card_lift (s : Sector L M) : (lift s).card = M := by
  unfold lift
  rw [Finset.card_map]
  exact s.property

theorem tr_lift_injective : Function.Injective (lift : Sector L M → Conf L) := by
  intro s t h
  exact Subtype.ext (Finset.map_injective (Fin.succEmb L) h)

theorem tr_card_bondFlip (j : Fin L) (S : Conf L) : (bondFlip j S).card = S.card := by
  unfold bondFlip
  exact Finset.card_map _

theorem tr_bondFlip_injective (j : Fin L) : Function.Injective (bondFlip j) :=
  Function.LeftInverse.injective (bondFlip_bondFlip j)

/-! ### Symmetry -/

theorem gate_transpose (a b c : R) (j : Fin L) : (gate a b c j).transpose = gate a b c j := by
  ext S' S
  rw [Matrix.transpose_apply, tr_gate_apply, tr_gate_apply]
  by_cases h : S' = S
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]
    by_cases h2 : S' = bondFlip j S
    · rw [ite_eq_left h2, ite_eq_left ((tr_eq_bondFlip_comm j S' S).mp h2)]
    · rw [ite_eq_right h2, ite_eq_right (fun e => h2 ((tr_eq_bondFlip_comm j S' S).mpr e))]

theorem doubleRow_transpose (a b c : R) :
    (doubleRow (L := L) a b c).transpose = doubleRow a b c := by
  unfold doubleRow
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

theorem transfer_transpose (a b c : R) :
    (transfer a b c : Matrix (Sector L M) (Sector L M) R).transpose = transfer a b c := by
  ext s' s
  rw [Matrix.transpose_apply, tr_transfer_apply, tr_transfer_apply]
  have h := doubleRow_transpose (L := L) a b c
  have h1 := congrFun (congrFun h (lift s')) (lift s)
  have h2 := congrFun (congrFun h (insert 0 (lift s'))) (insert 0 (lift s))
  rw [Matrix.transpose_apply] at h1 h2
  rw [h1, h2]

/-! ### Ring homomorphisms -/

theorem gate_map {S : Type*} [CommRing S] (f : R →+* S) (a b c : R) (j : Fin L) :
    (gate a b c j).map f = gate (f a) (f b) (f c) j := by
  ext T' T
  rw [Matrix.map_apply, tr_gate_apply, tr_gate_apply]
  by_cases h : T' = T
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases h1 : (j.castSucc ∈ T ↔ j.succ ∈ T)
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases h2 : T' = bondFlip j T
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2, map_zero]

theorem row_map {S : Type*} [CommRing S] (f : R →+* S) (a b c : R) :
    (row (L := L) a b c).map f = row (f a) (f b) (f c) := by
  unfold row
  have h := map_list_prod f.mapMatrix (List.ofFn fun j : Fin L => gate a b c j)
  rw [RingHom.mapMatrix_apply] at h
  rw [h, List.map_ofFn]
  congr 1
  congr 1
  funext j
  exact gate_map f a b c j

theorem tr_doubleRow_map {S : Type*} [CommRing S] (f : R →+* S) (a b c : R) :
    (doubleRow (L := L) a b c).map f = doubleRow (f a) (f b) (f c) := by
  unfold doubleRow
  rw [Matrix.map_mul, Matrix.transpose_map, row_map]

theorem transfer_map {S : Type*} [CommRing S] (f : R →+* S) (a b c : R) :
    (transfer a b c : Matrix (Sector L M) (Sector L M) R).map f = transfer (f a) (f b) (f c) := by
  ext s' s
  rw [Matrix.map_apply, tr_transfer_apply, tr_transfer_apply, map_add,
    ← tr_doubleRow_map f a b c, Matrix.map_apply, Matrix.map_apply]

/-! ### The sign of `c` -/

/-- The diagonal sign matrix of the site `r`: `-1` on the configurations containing `r`,
`1` on the others. -/
def tr_Z (R : Type*) [CommRing R] {L : ℕ} (r : Fin (L+1)) : Matrix (Conf L) (Conf L) R :=
  Matrix.diagonal fun S => if r ∈ S then -1 else 1

theorem tr_Z_mul_self (r : Fin (L+1)) : tr_Z R r * tr_Z R r = 1 := by
  unfold tr_Z
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext S
  by_cases h : r ∈ S
  · rw [ite_eq_left h, neg_one_mul, neg_neg]
  · rw [ite_eq_right h, one_mul]

theorem tr_Z_transpose (r : Fin (L+1)) : (tr_Z R r).transpose = tr_Z R r :=
  Matrix.diagonal_transpose _

theorem tr_Z_mul_mul_apply (r r' : Fin (L+1)) (A : Matrix (Conf L) (Conf L) R) (S' S : Conf L) :
    (tr_Z R r * A * tr_Z R r') S' S =
      (if r ∈ S' then -1 else 1) * A S' S * (if r' ∈ S then -1 else 1) := by
  unfold tr_Z
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Changing the sign of `c` in a gate conjugates it with the sign matrices of its two
sites. -/
theorem tr_gate_neg (a b c : R) (j : Fin L) :
    gate a b (-c) j = tr_Z R j.castSucc * gate a b c j * tr_Z R j.succ := by
  ext S' S
  rw [tr_Z_mul_mul_apply, tr_gate_apply, tr_gate_apply]
  by_cases h : S' = S
  · rw [ite_eq_left h, ite_eq_left h, h]
    by_cases h1 : j.castSucc ∈ S <;> by_cases h2 : j.succ ∈ S <;> simp [h1, h2]
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases h2 : S' = bondFlip j S
    · rw [ite_eq_left h2]
      have h3 : j.castSucc ∈ S' ↔ j.succ ∈ S := by
        rw [h2, mem_bondFlip, Equiv.swap_apply_left]
      by_cases h4 : j.succ ∈ S
      · rw [ite_eq_left (h3.mpr h4), ite_eq_left h4]
        ring
      · rw [ite_eq_right (fun e => h4 (h3.mp e)), ite_eq_right h4]
        ring
    · rw [ite_eq_right h2, mul_zero, zero_mul]

/-- Telescoping of a product of conjugated factors in a monoid. -/
theorem tr_telescope {N : Type*} [Monoid N] :
    ∀ (n : ℕ) (G G' : Fin n → N) (Z : Fin (n+1) → N),
      (∀ i, Z i * Z i = 1) → (∀ i, G' i = Z i.castSucc * G i * Z i.succ) →
      (List.ofFn G').prod = Z 0 * (List.ofFn G).prod * Z (Fin.last n)
  | 0, G, G', Z, hZ, _ => by
    rw [List.ofFn_zero, List.ofFn_zero, List.prod_nil, mul_one]
    exact (hZ 0).symm
  | n+1, G, G', Z, hZ, hG => by
    have ih := tr_telescope n (fun i => G i.succ) (fun i => G' i.succ) (fun i => Z i.succ)
      (fun i => hZ i.succ) (fun i => hG i.succ)
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih, hG 0]
    have key : ∀ (x g z p y : N), z * z = 1 → x * g * z * (z * p * y) = x * (g * p) * y := by
      intro x g z p y hz
      calc x * g * z * (z * p * y) = x * g * (z * z) * p * y := by simp only [mul_assoc]
        _ = x * (g * p) * y := by rw [hz, mul_one]; simp only [mul_assoc]
    exact key _ _ _ _ _ (hZ _)

/-- Changing the sign of `c` in the row conjugates it with the sign matrices of the two end
sites. -/
theorem tr_row_neg (a b c : R) :
    row (L := L) a b (-c) = tr_Z R 0 * row a b c * tr_Z R (Fin.last L) := by
  unfold row
  exact tr_telescope L (fun j => gate a b c j) (fun j => gate a b (-c) j) (fun r => tr_Z R r)
    (fun r => tr_Z_mul_self r) (fun j => tr_gate_neg a b c j)

/-- Changing the sign of `c` in the double row conjugates it with the sign matrix of the
auxiliary site. -/
theorem tr_doubleRow_neg (a b c : R) :
    doubleRow (L := L) a b (-c) = tr_Z R 0 * doubleRow a b c * tr_Z R 0 := by
  unfold doubleRow
  rw [tr_row_neg, Matrix.transpose_mul, Matrix.transpose_mul, tr_Z_transpose, tr_Z_transpose]
  calc tr_Z R 0 * row a b c * tr_Z R (Fin.last L)
        * (tr_Z R (Fin.last L) * ((row a b c).transpose * tr_Z R 0))
      = tr_Z R 0 * row a b c * (tr_Z R (Fin.last L) * tr_Z R (Fin.last L))
        * (row a b c).transpose * tr_Z R 0 := by simp only [mul_assoc]
    _ = tr_Z R 0 * (row a b c * (row a b c).transpose) * tr_Z R 0 := by
      rw [tr_Z_mul_self, mul_one]
      simp only [mul_assoc]

theorem transfer_neg (a b c : R) :
    (transfer a b (-c) : Matrix (Sector L M) (Sector L M) R) = transfer a b c := by
  ext s' s
  rw [tr_transfer_apply, tr_transfer_apply, tr_doubleRow_neg, tr_Z_mul_mul_apply,
    tr_Z_mul_mul_apply, ite_eq_right (tr_zero_notMem_lift s'), ite_eq_right (tr_zero_notMem_lift s),
    ite_eq_left (Finset.mem_insert_self 0 _), ite_eq_left (Finset.mem_insert_self 0 _)]
  ring

/-! ### Consequences for the transfer matrix of the paper

`transferUniv n = transfer 1 t c` over `ℚ[x][t][c]`; `transferPoly n` is obtained from it by
`c² = κ`; `transferCoeff n j` is its coefficient of `t ^ j`. -/

theorem tr_transferUniv_transpose (n : ℕ) : (transferUniv n).transpose = transferUniv n :=
  transfer_transpose _ _ _

theorem tr_transferPoly_transpose (n : ℕ) : (transferPoly n).transpose = transferPoly n := by
  unfold transferPoly
  rw [← Matrix.transpose_map, tr_transferUniv_transpose]

theorem tr_transferCoeff_transpose (n j : ℕ) :
    (transferCoeff n j).transpose = transferCoeff n j := by
  unfold transferCoeff
  rw [← Matrix.transpose_map, tr_transferPoly_transpose]

/-- A polynomial over a domain of characteristic zero that is invariant under `X ↦ -X` has
no odd coefficients. -/
theorem tr_coeff_odd_of_comp_neg {A : Type*} [CommRing A] [NoZeroDivisors A] [CharZero A]
    {q : A[X]} (h : q.comp (-X) = q) {k : ℕ} (hk : Odd k) : q.coeff k = 0 := by
  have h1 : (q.comp (-X)).coeff k = q.coeff k := by rw [h]
  have hX : (-X : A[X]) = C (-1) * X := by rw [C_neg, C_1, neg_one_mul]
  rw [hX, comp_C_mul_X_coeff, hk.neg_one_pow, mul_neg_one] at h1
  exact CharZero.neg_eq_self_iff.mp h1

/-- `contract 2` loses nothing on a polynomial that is invariant under `X ↦ -X`. -/
theorem tr_expand_contract_of_comp_neg {A : Type*} [CommRing A] [NoZeroDivisors A] [CharZero A]
    {q : A[X]} (h : q.comp (-X) = q) : expand A 2 (contract 2 q) = q := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  rw [coeff_expand (by norm_num : 0 < 2), coeff_contract (by norm_num : 2 ≠ 0)]
  by_cases hk : 2 ∣ k
  · rw [ite_eq_left hk, Nat.div_mul_cancel hk]
  · rw [ite_eq_right hk]
    exact (tr_coeff_odd_of_comp_neg h
      (Nat.not_even_iff_odd.mp (fun e => hk (even_iff_two_dvd.mp e)))).symm

/-- The value at `c` of a polynomial that is invariant under `X ↦ -X` is the value at `c ^ 2`
of its contraction. -/
theorem tr_eval₂_contract_of_comp_neg {A B : Type*} [CommRing A] [NoZeroDivisors A]
    [CharZero A] [CommRing B] (φ : A →+* B) (c : B) {q : A[X]} (h : q.comp (-X) = q) :
    eval₂ φ (c ^ 2) (contract 2 q) = eval₂ φ c q := by
  conv_rhs => rw [← tr_expand_contract_of_comp_neg h]
  rw [expand_eq_comp_X_pow, eval₂_comp, eval₂_X_pow]

/-- The entries of `transferUniv` are even polynomials in `c`. -/
theorem tr_transferUniv_comp_neg (n : ℕ) (s' s : Word n) :
    (transferUniv n s' s).comp (-X) = transferUniv n s' s := by
  have h := transfer_map (R := ℚ[X][X][X]) (S := ℚ[X][X][X]) (L := 2*n) (M := n)
    (Polynomial.compRingHom (-X : ℚ[X][X][X])) 1 (C X) X
  have e1 : (Polynomial.compRingHom (-X : ℚ[X][X][X])) 1 = 1 := map_one _
  have e2 : (Polynomial.compRingHom (-X : ℚ[X][X][X])) (C X) = C X := C_comp
  have e3 : (Polynomial.compRingHom (-X : ℚ[X][X][X])) X = -X := X_comp
  rw [e1, e2, e3, transfer_neg] at h
  have h1 := congrFun (congrFun h s') s
  rw [Matrix.map_apply] at h1
  exact h1

/-- The coefficients of the odd powers of `c` in `transferUniv` vanish. -/
theorem tr_coeff_transferUniv_odd (n : ℕ) (s' s : Word n) {k : ℕ} (hk : Odd k) :
    (transferUniv n s' s).coeff k = 0 :=
  tr_coeff_odd_of_comp_neg (A := ℚ[X][X]) (tr_transferUniv_comp_neg n s' s) hk

/-- `contract 2` loses nothing on the entries of `transferUniv`. -/
theorem tr_expand_contract_transferUniv (n : ℕ) (s' s : Word n) :
    expand ℚ[X][X] 2 (contract 2 (transferUniv n s' s)) = transferUniv n s' s :=
  tr_expand_contract_of_comp_neg (A := ℚ[X][X]) (tr_transferUniv_comp_neg n s' s)

/-- Specialization of `transferUniv`. -/
theorem tr_transferUniv_map {B : Type*} [CommRing B] (φ : ℚ[X][X] →+* B) (c : B) (n : ℕ) :
    (transferUniv n).map (eval₂ φ c) = transfer (L := 2*n) (M := n) 1 (φ X) c := by
  have h := transfer_map (R := ℚ[X][X][X]) (S := B) (L := 2*n) (M := n)
    (eval₂RingHom φ c) 1 (C X) X
  have e1 : (eval₂RingHom φ c) 1 = 1 := map_one _
  have e2 : (eval₂RingHom φ c) (C X) = φ X := eval₂_C φ c
  have e3 : (eval₂RingHom φ c) X = c := eval₂_X φ c
  rw [e1, e2, e3] at h
  exact h

/-- Specialization of an entry of `transferPoly`: if `c ^ 2 = φ κ`, the image under `φ` is the
value of the entry of `transferUniv` at `c`. -/
theorem tr_transferPoly_apply_map {B : Type*} [CommRing B] (φ : ℚ[X][X] →+* B) (c : B)
    (hc : c ^ 2 = φ kappa) (n : ℕ) (s' s : Word n) :
    φ (transferPoly n s' s) = eval₂ φ c (transferUniv n s' s) := by
  have h1 : transferPoly n s' s = (contract 2 (transferUniv n s' s)).eval kappa := rfl
  rw [h1, ← eval₂_hom, ← hc]
  exact tr_eval₂_contract_of_comp_neg (A := ℚ[X][X]) φ c (tr_transferUniv_comp_neg n s' s)

/-- Specialization of the transfer matrix of the paper: for a ring homomorphism `φ` on
`ℚ[x][t]` and `c` with `c ^ 2 = φ κ`, the image of `transferPoly` is the transfer matrix in
gate form with the weights `1`, `φ t`, `c`. -/
theorem tr_transferPoly_map {B : Type*} [CommRing B] (φ : ℚ[X][X] →+* B) (c : B)
    (hc : c ^ 2 = φ kappa) (n : ℕ) :
    (transferPoly n).map φ = transfer (L := 2*n) (M := n) 1 (φ X) c := by
  rw [← tr_transferUniv_map φ c n]
  ext s' s
  rw [Matrix.map_apply, Matrix.map_apply]
  exact tr_transferPoly_apply_map φ c hc n s' s

/-- The image of `κ = 1 - x t + t²` under a ring homomorphism, with `x = φ (C X)` and
`t = φ X`. -/
theorem tr_map_kappa {B : Type*} [CommRing B] (φ : ℚ[X][X] →+* B) :
    φ kappa = 1 - φ (C X) * φ X + φ X ^ 2 := by
  unfold kappa
  rw [map_add, map_sub, map_one, map_mul, map_pow]

/-- `tr_transferPoly_map` with the condition on `c` written out: `c² = 1 - x t + t²` for
`x = φ (C X)` and `t = φ X`. -/
theorem tr_transferPoly_map' {B : Type*} [CommRing B] (φ : ℚ[X][X] →+* B) (c : B)
    (hc : c ^ 2 = 1 - φ (C X) * φ X + φ X ^ 2) (n : ℕ) :
    (transferPoly n).map φ = transfer (L := 2*n) (M := n) 1 (φ X) c :=
  tr_transferPoly_map φ c (hc.trans (tr_map_kappa φ).symm) n

/-- Evaluation of `ℚ[x][t]` at a point `(x, t)` of a commutative `ℚ`-algebra. -/
def tr_ev {B : Type*} [CommRing B] [Algebra ℚ B] (x t : B) : ℚ[X][X] →+* B :=
  eval₂RingHom (eval₂RingHom (algebraMap ℚ B) x) t

theorem tr_ev_apply {B : Type*} [CommRing B] [Algebra ℚ B] (x t : B) (q : ℚ[X][X]) :
    tr_ev x t q = eval₂ (eval₂RingHom (algebraMap ℚ B) x) t q := rfl

theorem tr_ev_X {B : Type*} [CommRing B] [Algebra ℚ B] (x t : B) : tr_ev x t X = t := by
  rw [tr_ev_apply, eval₂_X]

theorem tr_ev_C_X {B : Type*} [CommRing B] [Algebra ℚ B] (x t : B) : tr_ev x t (C X) = x := by
  rw [tr_ev_apply, eval₂_C, coe_eval₂RingHom, eval₂_X]

theorem tr_ev_kappa {B : Type*} [CommRing B] [Algebra ℚ B] (x t : B) :
    tr_ev x t kappa = 1 - x * t + t ^ 2 := by
  rw [tr_map_kappa, tr_ev_C_X, tr_ev_X]

/-- The transfer matrix of the paper at a point: the value of `transferPoly` at `(x, t)` is the
transfer matrix in gate form with the weights `1`, `t` and `c`, for any `c` with
`c² = 1 - x t + t²`. -/
theorem tr_transferPoly_ev {B : Type*} [CommRing B] [Algebra ℚ B] (x t c : B)
    (hc : c ^ 2 = 1 - x * t + t ^ 2) (n : ℕ) :
    (transferPoly n).map (tr_ev x t) = transfer (L := 2*n) (M := n) 1 t c := by
  have h := tr_transferPoly_map (tr_ev x t) c (hc.trans (tr_ev_kappa x t).symm) n
  rw [tr_ev_X] at h
  exact h

end XXZ.Step37
