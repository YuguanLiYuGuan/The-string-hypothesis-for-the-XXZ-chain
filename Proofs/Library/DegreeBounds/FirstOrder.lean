import Mathlib
import XXZ.Step37Defs

/-! Step 37. First-order expansion of the transfer matrix in the exchange weight.

With weights `a = 1`, `b = ε`, `c = 1 + ε g` and `ε² = 0`, every gate is `1 + ε • N_j`
(`fo_gate_eq`), where `N_j` (`fo_N`) has the diagonal entry `g` on an antiparallel pair and the
entry `1` between a configuration and its exchange. Since `ε² = 0` the row is
`1 + ε • ∑ N_j` (`fo_row_eq`, from `fo_list_prod_one_add_smul`), each `N_j` is symmetric
(`fo_N_symm`), and the double row is `1 + ε • (∑ N_j + ∑ N_j)` (`fo_doubleRow_eq`).

The entries between lifted words are computed bond by bond: a chain bond does not see the
auxiliary site (`fo_N_chain_lift`, `fo_N_chain_insert`), and the bond of the auxiliary site
contributes `g` for exactly one of the two auxiliary states (`fo_N_zero_lift`,
`fo_N_zero_insert`). The result is `fo_transfer_first_order` for any chain length `L ≥ 1` and
any sector, and `transfer_first_order` at half filling. -/
noncomputable section
open Finset
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

/-! ### Products of elements `1 + ε • a` with `ε² = 0` -/

/-- In an algebra over a commutative semiring, if `ε * ε = 0` then the product of a list of
elements `1 + ε • a` is `1 + ε • (the sum of the a)`. -/
theorem fo_list_prod_one_add_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (ε : R) (hε : ε * ε = 0) (l : List A) :
    (l.map fun a => 1 + ε • a).prod = 1 + ε • l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.sum_cons, mul_add, mul_one, add_mul, one_mul,
      smul_mul_smul_comm, hε, zero_smul, add_zero, smul_add, add_assoc]

section gates
variable {R : Type*} [CommRing R] {L M : ℕ}

/-! ### The first-order part of a gate -/

/-- The first-order part of the gate on the bond `(j, j+1)`: `g` on the diagonal at an
antiparallel pair, `1` between a configuration and its exchange. -/
def fo_N (g : R) (j : Fin L) : Matrix (Conf L) (Conf L) R :=
  Matrix.of fun S' S =>
    if S' = S then (if (j.castSucc ∈ S ↔ j.succ ∈ S) then 0 else g)
    else if S' = bondFlip j S then 1 else 0

lemma fo_N_apply (g : R) (j : Fin L) (S' S : Conf L) :
    fo_N g j S' S = if S' = S then (if (j.castSucc ∈ S ↔ j.succ ∈ S) then 0 else g)
      else if S' = bondFlip j S then 1 else 0 := rfl

/-- A gate with weights `1, ε, 1 + ε g` is `1 + ε • N`. -/
lemma fo_gate_eq (ε g : R) (j : Fin L) : gate 1 ε (1 + ε * g) j = 1 + ε • fo_N g j := by
  ext S' S
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, fo_N_apply, smul_eq_mul]
  unfold gate
  rw [Matrix.of_apply]
  split_ifs <;> simp

/-- The row to first order. -/
lemma fo_row_eq (ε g : R) (hε : ε * ε = 0) :
    row (L := L) 1 ε (1 + ε * g) = 1 + ε • ∑ j : Fin L, fo_N g j := by
  unfold row
  have h : (fun j : Fin L => gate 1 ε (1 + ε * g) j) =
      (fun a : Matrix (Conf L) (Conf L) R => 1 + ε • a) ∘ fun j => fo_N g j := by
    funext j
    exact fo_gate_eq ε g j
  rw [h, ← List.map_ofFn, fo_list_prod_one_add_smul ε hε, List.sum_ofFn]

/-! ### The exchange of two neighbouring sites -/

lemma fo_mem_bondFlip (j : Fin L) (S : Conf L) (x : Fin (L+1)) :
    x ∈ bondFlip j S ↔ Equiv.swap j.castSucc j.succ x ∈ S := by
  unfold bondFlip
  rw [Finset.mem_map_equiv, Equiv.symm_swap]

lemma fo_bondFlip_bondFlip (j : Fin L) (S : Conf L) : bondFlip j (bondFlip j S) = S := by
  ext x
  rw [fo_mem_bondFlip, fo_mem_bondFlip, Equiv.swap_apply_self]

/-- A parallel pair is not changed by the exchange. -/
lemma fo_bondFlip_eq_self {j : Fin L} {S : Conf L} (h : j.castSucc ∈ S ↔ j.succ ∈ S) :
    bondFlip j S = S := by
  ext x
  rw [fo_mem_bondFlip]
  by_cases ha : x = j.castSucc
  · rw [ha, Equiv.swap_apply_left]
    exact h.symm
  by_cases hb : x = j.succ
  · rw [hb, Equiv.swap_apply_right]
    exact h
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- The first-order part of a gate is a symmetric matrix. -/
lemma fo_N_symm (g : R) (j : Fin L) (S' S : Conf L) : fo_N g j S' S = fo_N g j S S' := by
  by_cases h : S' = S
  · rw [h]
  · have h' : ¬ S = S' := fun e => h e.symm
    have hiff : S' = bondFlip j S ↔ S = bondFlip j S' :=
      ⟨fun e => by rw [e, fo_bondFlip_bondFlip], fun e => by rw [e, fo_bondFlip_bondFlip]⟩
    rw [fo_N_apply, fo_N_apply, ite_eq_right h, ite_eq_right h']
    by_cases hf : S' = bondFlip j S
    · rw [ite_eq_left hf, ite_eq_left (hiff.mp hf)]
    · rw [ite_eq_right hf, ite_eq_right (fun e => hf (hiff.mpr e))]

lemma fo_sum_N_transpose (g : R) :
    (∑ j : Fin L, fo_N g j).transpose = ∑ j : Fin L, fo_N g j := by
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext S' S
  exact fo_N_symm g j S S'

/-- The double row to first order. -/
lemma fo_doubleRow_eq (ε g : R) (hε : ε * ε = 0) :
    doubleRow (L := L) 1 ε (1 + ε * g) =
      1 + ε • (∑ j : Fin L, fo_N g j + ∑ j : Fin L, fo_N g j) := by
  unfold doubleRow
  rw [fo_row_eq ε g hε, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    fo_sum_N_transpose, mul_add, mul_one, add_mul, one_mul, smul_mul_smul_comm, hε, zero_smul,
    add_zero, smul_add, add_assoc]

lemma fo_doubleRow_apply (ε g : R) (hε : ε * ε = 0) (S' S : Conf L) :
    doubleRow (L := L) 1 ε (1 + ε * g) S' S =
      (if S' = S then 1 else 0) +
        ε * (∑ j : Fin L, fo_N g j S' S + ∑ j : Fin L, fo_N g j S' S) := by
  rw [fo_doubleRow_eq ε g hε, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]

/-! ### Chain configurations -/

lemma fo_succ_mem_lift (s : Sector L M) (x : Fin L) : x.succ ∈ lift s ↔ x ∈ s.val := by
  show (Fin.succEmb L) x ∈ s.val.map (Fin.succEmb L) ↔ x ∈ s.val
  exact Finset.mem_map' _

lemma fo_zero_notMem_lift (s : Sector L M) : (0 : Fin (L+1)) ∉ lift s := by
  intro h
  obtain ⟨x, _, hx⟩ := Finset.mem_map.mp h
  exact Fin.succ_ne_zero x hx

lemma fo_succ_mem_insert_lift (s : Sector L M) (x : Fin L) :
    x.succ ∈ insert (0 : Fin (L+1)) (lift s) ↔ x ∈ s.val := by
  rw [Finset.mem_insert, fo_succ_mem_lift]
  exact or_iff_right (Fin.succ_ne_zero x)

lemma fo_lift_inj {s' s : Sector L M} : lift s' = lift s ↔ s' = s :=
  ⟨fun h => Subtype.ext (Finset.map_injective _ h), fun h => by rw [h]⟩

lemma fo_lift_injective : Function.Injective (lift : Sector L M → Conf L) :=
  fun _ _ h => fo_lift_inj.mp h

lemma fo_insert_lift_inj {s' s : Sector L M} :
    insert (0 : Fin (L+1)) (lift s') = insert 0 (lift s) ↔ s' = s := by
  constructor
  · intro h
    have h' : (insert (0 : Fin (L+1)) (lift s')).erase 0 = (insert 0 (lift s)).erase 0 := by
      rw [h]
    rw [Finset.erase_insert (fo_zero_notMem_lift s'),
      Finset.erase_insert (fo_zero_notMem_lift s)] at h'
    exact fo_lift_inj.mp h'
  · intro h
    rw [h]

/-! ### Chain bonds -/

/-- The left site of the chain bond `j`. For `L = 2n` it is `left j`. -/
def fo_l (j : Fin (L-1)) : Fin L := ⟨j.val, by have := j.isLt; omega⟩

/-- The right site of the chain bond `j`; also the index of its gate. For `L = 2n` it is
`right j`. -/
def fo_r (j : Fin (L-1)) : Fin L := ⟨j.val + 1, by have := j.isLt; omega⟩

lemma fo_castSucc_r (j : Fin (L-1)) : (fo_r j).castSucc = (fo_l j).succ := Fin.ext rfl

lemma fo_l_eq_left (j : Fin (2*n-1)) : fo_l j = left j := rfl

lemma fo_r_eq_right (j : Fin (2*n-1)) : fo_r j = right j := rfl

/-- The word with the contents of the two sites of the bond `j` exchanged. -/
def fo_flip (s : Sector L M) (j : Fin (L-1)) : Sector L M :=
  ⟨s.val.map (Equiv.swap (fo_l j) (fo_r j)).toEmbedding, by simp [s.property]⟩

lemma fo_hop_eq (s : Sector L M) (j : Fin (L-1)) :
    hop s j = if fo_flip s j = s then none else some (fo_flip s j) := rfl

lemma fo_hop_eq_some_iff (s s' : Sector L M) (j : Fin (L-1)) :
    hop s j = some s' ↔ s' ≠ s ∧ s' = fo_flip s j := by
  rw [fo_hop_eq]
  by_cases h : fo_flip s j = s
  · rw [ite_eq_left h]
    constructor
    · intro e
      cases e
    · rintro ⟨h1, h2⟩
      exact absurd (h2.trans h) h1
  · rw [ite_eq_right h]
    constructor
    · intro e
      have e' : fo_flip s j = s' := Option.some.inj e
      exact ⟨fun e2 => h (e'.trans e2), e'.symm⟩
    · rintro ⟨_, h2⟩
      rw [h2]

/-- The gate of a chain bond acts on a chain configuration as the exchange acts on the word. -/
lemma fo_bondFlip_lift (s : Sector L M) (j : Fin (L-1)) :
    bondFlip (fo_r j) (lift s) = lift (fo_flip s j) := by
  ext x
  rw [fo_mem_bondFlip, fo_castSucc_r]
  refine Fin.cases ?_ (fun y => ?_) x
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
    exact iff_of_false (fo_zero_notMem_lift s) (fo_zero_notMem_lift _)
  · rw [(Fin.succ_injective L).swap_apply, fo_succ_mem_lift, fo_succ_mem_lift]
    show _ ↔ y ∈ s.val.map (Equiv.swap (fo_l j) (fo_r j)).toEmbedding
    rw [Finset.mem_map_equiv, Equiv.symm_swap]

/-- The same with the auxiliary site occupied. -/
lemma fo_bondFlip_insert_lift (s : Sector L M) (j : Fin (L-1)) :
    bondFlip (fo_r j) (insert 0 (lift s)) = insert 0 (lift (fo_flip s j)) := by
  have h0 : Equiv.swap (fo_r j).castSucc (fo_r j).succ (0 : Fin (L+1)) = 0 := by
    rw [fo_castSucc_r]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
  ext x
  rw [fo_mem_bondFlip, Finset.mem_insert, Finset.mem_insert, ← fo_bondFlip_lift, fo_mem_bondFlip,
    Equiv.swap_apply_eq_iff, h0]

/-- The entry of the first-order part of a chain gate between the images of two words, for any
embedding of the words into the configurations that is compatible with the chain sites. -/
private lemma fo_N_chain_aux (g : R) (e : Sector L M → Conf L)
    (he : ∀ s' s, e s' = e s ↔ s' = s) (hmem : ∀ s (x : Fin L), x.succ ∈ e s ↔ x ∈ s.val)
    (hflip : ∀ s (j : Fin (L-1)), bondFlip (fo_r j) (e s) = e (fo_flip s j))
    (s' s : Sector L M) (j : Fin (L-1)) :
    fo_N g (fo_r j) (e s') (e s) =
      (if s' = s then (if (fo_l j ∈ s.val ↔ fo_r j ∈ s.val) then 0 else g) else 0) +
        (if hop s j = some s' then 1 else 0) := by
  rw [fo_N_apply, hflip, fo_castSucc_r]
  simp only [hmem]
  by_cases h : s' = s
  · have hh : ¬ hop s j = some s' := by
      rw [fo_hop_eq_some_iff]
      exact fun h' => h'.1 h
    rw [ite_eq_left ((he s' s).mpr h), ite_eq_left h, ite_eq_right hh, add_zero]
  · rw [ite_eq_right (fun e' => h ((he s' s).mp e')), ite_eq_right h, zero_add]
    by_cases hh : hop s j = some s'
    · rw [ite_eq_left hh, ite_eq_left]
      rw [he]
      exact ((fo_hop_eq_some_iff s s' j).mp hh).2
    · rw [ite_eq_right hh, ite_eq_right]
      intro e'
      exact hh ((fo_hop_eq_some_iff s s' j).mpr ⟨h, (he _ _).mp e'⟩)

/-- A chain bond between two configurations with the auxiliary site empty. -/
lemma fo_N_chain_lift (g : R) (s' s : Sector L M) (j : Fin (L-1)) :
    fo_N g (fo_r j) (lift s') (lift s) =
      (if s' = s then (if (fo_l j ∈ s.val ↔ fo_r j ∈ s.val) then 0 else g) else 0) +
        (if hop s j = some s' then 1 else 0) :=
  fo_N_chain_aux g lift (fun _ _ => fo_lift_inj) fo_succ_mem_lift fo_bondFlip_lift s' s j

/-- A chain bond between two configurations with the auxiliary site occupied. -/
lemma fo_N_chain_insert (g : R) (s' s : Sector L M) (j : Fin (L-1)) :
    fo_N g (fo_r j) (insert 0 (lift s')) (insert 0 (lift s)) =
      (if s' = s then (if (fo_l j ∈ s.val ↔ fo_r j ∈ s.val) then 0 else g) else 0) +
        (if hop s j = some s' then 1 else 0) :=
  fo_N_chain_aux g (fun s => insert 0 (lift s)) (fun _ _ => fo_insert_lift_inj)
    fo_succ_mem_insert_lift fo_bondFlip_insert_lift s' s j

/-! ### The bond of the auxiliary site -/

/-- The first chain site; also the index of the gate joining it to the auxiliary site. -/
def fo_z (hL : 1 ≤ L) : Fin L := ⟨0, hL⟩

lemma fo_castSucc_z (hL : 1 ≤ L) : (fo_z hL).castSucc = 0 := Fin.ext rfl

/-- The gate of the auxiliary site, with the auxiliary site empty: no exchange, and `g` on the
diagonal when the first chain site is occupied. -/
lemma fo_N_zero_lift (g : R) (hL : 1 ≤ L) (s' s : Sector L M) :
    fo_N g (fo_z hL) (lift s') (lift s) =
      if s' = s then (if fo_z hL ∈ s.val then g else 0) else 0 := by
  rw [fo_N_apply, fo_castSucc_z]
  simp only [fo_succ_mem_lift]
  by_cases h : s' = s
  · rw [ite_eq_left (fo_lift_inj.mpr h), ite_eq_left h]
    by_cases hz : fo_z hL ∈ s.val
    · rw [ite_eq_right, ite_eq_left hz]
      exact fun e => fo_zero_notMem_lift s (e.mpr hz)
    · rw [ite_eq_left (iff_of_false (fo_zero_notMem_lift s) hz), ite_eq_right hz]
  · rw [ite_eq_right (fun e => h (fo_lift_inj.mp e)), ite_eq_right h, ite_eq_right]
    intro e
    have h0 : (0 : Fin (L+1)) ∉ bondFlip (fo_z hL) (lift s) := e ▸ fo_zero_notMem_lift s'
    rw [fo_mem_bondFlip, fo_castSucc_z, Equiv.swap_apply_left, fo_succ_mem_lift] at h0
    have hfix : bondFlip (fo_z hL) (lift s) = lift s :=
      fo_bondFlip_eq_self (by
        rw [fo_castSucc_z, fo_succ_mem_lift]
        exact iff_of_false (fo_zero_notMem_lift s) h0)
    exact h (fo_lift_inj.mp (e.trans hfix))

/-- The gate of the auxiliary site, with the auxiliary site occupied: no exchange, and `g` on
the diagonal when the first chain site is empty. -/
lemma fo_N_zero_insert (g : R) (hL : 1 ≤ L) (s' s : Sector L M) :
    fo_N g (fo_z hL) (insert 0 (lift s')) (insert 0 (lift s)) =
      if s' = s then (if fo_z hL ∈ s.val then 0 else g) else 0 := by
  have h0mem : ∀ t : Sector L M, (0 : Fin (L+1)) ∈ insert (0 : Fin (L+1)) (lift t) :=
    fun t => Finset.mem_insert_self _ _
  rw [fo_N_apply, fo_castSucc_z]
  simp only [fo_succ_mem_insert_lift]
  by_cases h : s' = s
  · rw [ite_eq_left (fo_insert_lift_inj.mpr h), ite_eq_left h]
    by_cases hz : fo_z hL ∈ s.val
    · rw [ite_eq_left (iff_of_true (h0mem s) hz), ite_eq_left hz]
    · rw [ite_eq_right, ite_eq_right hz]
      exact fun e => hz (e.mp (h0mem s))
  · rw [ite_eq_right (fun e => h (fo_insert_lift_inj.mp e)), ite_eq_right h, ite_eq_right]
    intro e
    have h0 : (0 : Fin (L+1)) ∈ bondFlip (fo_z hL) (insert 0 (lift s)) := e ▸ h0mem s'
    rw [fo_mem_bondFlip, fo_castSucc_z, Equiv.swap_apply_left, fo_succ_mem_insert_lift] at h0
    have hfix : bondFlip (fo_z hL) (insert 0 (lift s)) = insert 0 (lift s) :=
      fo_bondFlip_eq_self (by
        rw [fo_castSucc_z, fo_succ_mem_insert_lift]
        exact iff_of_true (h0mem s) h0)
    exact h (fo_insert_lift_inj.mp (e.trans hfix))

/-! ### The sum over the gates -/

/-- The gates are the gate of the auxiliary site and the gates of the chain bonds. -/
lemma fo_sum_split {A : Type*} [AddCommMonoid A] (hL : 1 ≤ L) (f : Fin L → A) :
    ∑ j : Fin L, f j = f (fo_z hL) + ∑ j : Fin (L-1), f (fo_r j) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have h0 : (0 : Fin (m+1)) = fo_z hL := Fin.ext rfl
  rw [Fin.sum_univ_succ, h0]
  refine congrArg (fun a => f (fo_z hL) + a) ?_
  exact Fintype.sum_equiv (finCongr (by omega : m = m + 1 - 1)) _ _
    (fun i => congrArg f (Fin.ext rfl))

/-- The sum over the chain bonds of the entries of the chain gates. -/
private lemma fo_sum_chain (g : R) (s' s : Sector L M) :
    ∑ j : Fin (L-1),
      ((if s' = s then (if (fo_l j ∈ s.val ↔ fo_r j ∈ s.val) then 0 else g) else 0) +
        (if hop s j = some s' then (1 : R) else 0)) =
      (if s' = s then g * (domainWallCount s : R) else 0) +
        ((univ.filter fun j : Fin (L-1) => hop s j = some s').card : R) := by
  have hdw : (domainWallCount s : R) =
      ∑ j : Fin (L-1), (if (fo_l j ∈ s.val ↔ fo_r j ∈ s.val) then (0 : R) else 1) := by
    have h : domainWallCount s =
        ∑ j : Fin (L-1), if (fo_l j ∈ s.val ↔ fo_r j ∈ s.val) then 0 else 1 := rfl
    rw [h, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_add_distrib, Finset.natCast_card_filter, hdw]
  congr 1
  by_cases h : s' = s
  · simp only [ite_eq_left h]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · simp only [ite_eq_right h]
    exact Finset.sum_const_zero

/-! ### The transfer matrix to first order -/

/-- The transfer matrix to first order in the exchange weight, for any chain length `L ≥ 1`
and any sector. -/
theorem fo_transfer_first_order (ε g : R) (hε : ε * ε = 0) (hL : 1 ≤ L) (s' s : Sector L M) :
    (transfer (L := L) (M := M) 1 ε (1 + ε * g) : Matrix (Sector L M) (Sector L M) R) s' s
      = (if s' = s then 2 + ε * (2 * g + 4 * g * (domainWallCount s : R)) else 0)
        + ε * (4 * ((univ.filter fun j : Fin (L-1) => hop s j = some s').card : R)) := by
  show doubleRow 1 ε (1 + ε * g) (lift s') (lift s) +
    doubleRow 1 ε (1 + ε * g) (insert 0 (lift s')) (insert 0 (lift s)) = _
  rw [fo_doubleRow_apply ε g hε, fo_doubleRow_apply ε g hε, fo_sum_split hL, fo_sum_split hL]
  simp only [fo_N_zero_lift, fo_N_zero_insert, fo_N_chain_lift, fo_N_chain_insert, fo_sum_chain]
  by_cases h : s' = s
  · rw [ite_eq_left (fo_lift_inj.mpr h), ite_eq_left (fo_insert_lift_inj.mpr h)]
    simp only [ite_eq_left h]
    split_ifs <;> ring
  · rw [ite_eq_right (fun e => h (fo_lift_inj.mp e)),
      ite_eq_right (fun e => h (fo_insert_lift_inj.mp e))]
    simp only [ite_eq_right h]
    ring

end gates

/-! ### Half filling -/

/-- **The transfer matrix to first order in the exchange weight.** With weights `1`, `ε`,
`1 + ε g` and `ε² = 0`: the constant term is `2`, and the coefficient of `ε` is
`2 g + 4 g (number of domain walls)` on the diagonal plus four times the number of bonds whose
exchange maps `s` to `s'`. -/
theorem transfer_first_order {R : Type*} [CommRing R] (ε g : R) (hε : ε * ε = 0) (hn : 1 ≤ n)
    (s' s : Word n) :
    (transfer (L := 2*n) (M := n) 1 ε (1 + ε * g) : Matrix (Word n) (Word n) R) s' s
      = (if s' = s then 2 + ε * (2 * g + 4 * g * (domainWallCount s : R)) else 0)
        + ε * (4 * ((univ.filter fun j : Fin (2*n-1) => hop s j = some s').card : R)) :=
  fo_transfer_first_order ε g hε (by omega) s' s

end XXZ.Step37
