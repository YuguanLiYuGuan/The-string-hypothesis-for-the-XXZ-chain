import Mathlib
import XXZ.Step37Defs
import XXZ.Step37Wedge
import XXZ.Step37OneParticle
import XXZ.Step37Separation
import XXZ.Step37Pairs
import XXZ.Step37FirstOrder
import XXZ.Step37Transfer

/-! Step 37. The free point: the double-row transfer matrix is diagonal in the Slater frame.

At the free point (weights `1, t, c` with `c * c = 1 + t * t`) the transfer matrix
`transfer 1 t c` maps the Slater determinant of the mode word `w` to
`(1 + V1 t c 0 0) * ∏ a ∈ w.val, mu t (node p a)` times itself (`transfer_slater`), and one
rational `t` separates the groups of words with the same singles (`exists_free_point`).

Method. The Slater determinant of `w` on the chain sites of `s` is the minor `wedge Ξ (lift s)`
of the matrix `Ξ = fp_Xi p w` of the sine modes; it is also the minor on `insert 0 (lift s)` of
the matrix `fp_cons e₀ Ξ` with the indicator `e₀` of the auxiliary site as an additional first
column. The double row acts on minors through the one-particle matrix `V1`
(`doubleRow_mulVec_wedge`), so that for every matrix `Ξ` whose row `0` vanishes
(`fp_transfer_wedge`)

  `∑ s, transfer 1 b c s' s * wedge Ξ (lift s) = wedge (fp_cons (V1 e₀ + e₀) (V1 * Ξ)) (insert 0 (lift s'))`.

At the free point `V1 * Ξ` has the columns `mu_l • φ_l + γ_l • (V1 e₀ + e₀)` (`V1_wave`), the
matrix on the right is `fp_cons (V1 e₀ + e₀) Ξ` times a triangular matrix `fp_U` of determinant
`∏ mu_l`, and the expansion along the row `0` gives the factor `1 + V1 0 0`.

Auxiliary declarations carry the prefix `fp_`. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

/-! ### Determinants with a corner -/

section general
variable {R : Type*} [CommRing R] {L M m : ℕ}

/-- If the row `0` or the column `0` of a matrix vanishes outside the corner, the determinant is
the corner entry times the complementary minor. -/
lemma fp_det_corner (A : Matrix (Fin (m+1)) (Fin (m+1)) R)
    (h : (∀ l : Fin m, A 0 l.succ = 0) ∨ (∀ k : Fin m, A k.succ 0 = 0)) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rcases h with h | h
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
    · rw [add_zero, Fin.succAbove_zero, Fin.val_zero, pow_zero, one_mul]
    · intro l _
      rw [h l, mul_zero, zero_mul]
  · rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
    · rw [add_zero, Fin.succAbove_zero, Fin.val_zero, pow_zero, one_mul]
    · intro k _
      rw [h k, mul_zero, zero_mul]

/-! ### Matrices with an additional first column -/

/-- The matrix with first column `g`, followed by the columns of `Ψ`. -/
def fp_cons (g : Fin (L+1) → R) (Ψ : Matrix (Fin (L+1)) (Fin m) R) :
    Matrix (Fin (L+1)) (Fin (m+1)) R :=
  Matrix.of fun r => (Fin.cons (g r) (Ψ r) : Fin (m+1) → R)

omit [CommRing R] in
lemma fp_cons_zero (g : Fin (L+1) → R) (Ψ : Matrix (Fin (L+1)) (Fin m) R) (r : Fin (L+1)) :
    fp_cons g Ψ r 0 = g r := rfl

omit [CommRing R] in
lemma fp_cons_succ (g : Fin (L+1) → R) (Ψ : Matrix (Fin (L+1)) (Fin m) R) (r : Fin (L+1))
    (l : Fin m) : fp_cons g Ψ r l.succ = Ψ r l := by
  show (Fin.cons (g r) (Ψ r) : Fin (m+1) → R) l.succ = Ψ r l
  exact Fin.cons_succ _ _ _

/-- Multiplication on the left acts column by column. -/
lemma fp_mul_cons (V : Matrix (Fin (L+1)) (Fin (L+1)) R) (g : Fin (L+1) → R)
    (Ψ : Matrix (Fin (L+1)) (Fin m) R) :
    V * fp_cons g Ψ = fp_cons (V.mulVec g) (V * Ψ) := by
  ext r k
  refine Fin.cases ?_ (fun l => ?_) k
  · rfl
  · rw [fp_cons_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [fp_cons_succ]

/-- The indicator of the auxiliary site `0`. -/
def fp_e0 (R : Type*) [CommRing R] (L : ℕ) : Fin (L+1) → R := fun r => if r = 0 then 1 else 0

lemma fp_e0_zero : fp_e0 R L 0 = 1 := ite_eq_left rfl

lemma fp_e0_of_ne {r : Fin (L+1)} (h : r ≠ 0) : fp_e0 R L r = 0 := ite_eq_right h

lemma fp_mulVec_e0 (V : Matrix (Fin (L+1)) (Fin (L+1)) R) :
    V.mulVec (fp_e0 R L) = fun r => V r 0 := by
  funext r
  have hsum : V.mulVec (fp_e0 R L) r = ∑ x : Fin (L+1), V r x * fp_e0 R L x := rfl
  rw [hsum, Finset.sum_eq_single 0]
  · rw [fp_e0_zero, mul_one]
  · intro x _ hx
    rw [fp_e0_of_ne hx, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Increasing enumerations -/

/-- The enumeration of a configuration without the site `0`, preceded by the site `0`. -/
def fp_emb (T : Conf L) (hT : T.card = m) : Fin (m+1) → Fin (L+1) :=
  Fin.cons 0 (fun i => T.orderEmbOfFin hT i)

lemma fp_emb_zero (T : Conf L) (hT : T.card = m) : fp_emb T hT 0 = 0 := rfl

lemma fp_emb_succ (T : Conf L) (hT : T.card = m) (i : Fin m) :
    fp_emb T hT i.succ = T.orderEmbOfFin hT i :=
  Fin.cons_succ _ _ _

/-- The increasing enumeration of a configuration with the site `0` added. -/
lemma fp_orderEmb_insert_zero (T : Conf L) (h0 : (0 : Fin (L+1)) ∉ T) (hT : T.card = m)
    (hT' : (insert (0 : Fin (L+1)) T).card = m + 1) :
    (⇑((insert (0 : Fin (L+1)) T).orderEmbOfFin hT') : Fin (m+1) → Fin (L+1)) = fp_emb T hT := by
  symm
  apply Finset.orderEmbOfFin_unique hT'
  · intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [fp_emb_zero]
      exact Finset.mem_insert_self _ _
    · rw [fp_emb_succ]
      exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem T hT i)
  · intro x y
    refine Fin.cases ?_ (fun i => ?_) x
    · refine Fin.cases ?_ (fun j => ?_) y
      · intro hxy
        exact absurd hxy (lt_irrefl _)
      · intro _
        rw [fp_emb_zero, fp_emb_succ]
        exact Fin.pos_iff_ne_zero.mpr fun e => h0 (e ▸ Finset.orderEmbOfFin_mem T hT j)
    · refine Fin.cases ?_ (fun j => ?_) y
      · intro hxy
        exact absurd hxy (Fin.not_lt_zero _)
      · intro hxy
        rw [fp_emb_succ, fp_emb_succ]
        exact (T.orderEmbOfFin hT).strictMono (Fin.succ_lt_succ_iff.mp hxy)

/-- The increasing enumeration of the chain sites of a word. -/
lemma fp_orderEmb_lift (s : Sector L M) (h : (lift s).card = M) :
    (⇑((lift s).orderEmbOfFin h) : Fin M → Fin (L+1)) =
      fun i => (s.val.orderEmbOfFin s.property i).succ := by
  symm
  apply Finset.orderEmbOfFin_unique h
  · intro i
    exact (tr_succ_mem_lift s _).mpr (Finset.orderEmbOfFin_mem _ _ _)
  · intro i j hij
    exact Fin.succ_lt_succ_iff.mpr ((s.val.orderEmbOfFin s.property).strictMono hij)

/-! ### Minors with and without the auxiliary site -/

/-- A minor containing the row `0`, for a matrix with an additional first column: if the row `0`
of the other columns vanishes, or if the first column is supported at the site `0`, it is the
corner entry times the minor without the row `0` and the first column. -/
lemma fp_wedge_cons_insert (g : Fin (L+1) → R) (Ψ : Matrix (Fin (L+1)) (Fin m) R)
    (h : (∀ l, Ψ 0 l = 0) ∨ (∀ r, r ≠ 0 → g r = 0)) (T : Conf L)
    (h0 : (0 : Fin (L+1)) ∉ T) :
    wedge (fp_cons g Ψ) (insert 0 T) = g 0 * wedge Ψ T := by
  have hcard : (insert (0 : Fin (L+1)) T).card = T.card + 1 := Finset.card_insert_of_notMem h0
  by_cases hT : T.card = m
  · have hT' : (insert (0 : Fin (L+1)) T).card = m + 1 := by rw [hcard, hT]
    have hA : (∀ l : Fin m, ((fp_cons g Ψ).submatrix (fp_emb T hT) id) 0 l.succ = 0) ∨
        (∀ k : Fin m, ((fp_cons g Ψ).submatrix (fp_emb T hT) id) k.succ 0 = 0) := by
      rcases h with h | h
      · left
        intro l
        show fp_cons g Ψ (fp_emb T hT 0) l.succ = 0
        rw [fp_emb_zero, fp_cons_succ]
        exact h l
      · right
        intro k
        show g (fp_emb T hT k.succ) = 0
        rw [fp_emb_succ]
        exact h _ fun e => h0 (e ▸ Finset.orderEmbOfFin_mem T hT k)
    have hminor : ((fp_cons g Ψ).submatrix (fp_emb T hT) id).submatrix Fin.succ Fin.succ =
        Ψ.submatrix (T.orderEmbOfFin hT) id := by
      ext i l
      show fp_cons g Ψ (fp_emb T hT i.succ) l.succ = Ψ (T.orderEmbOfFin hT i) l
      rw [fp_emb_succ, fp_cons_succ]
    rw [wdg_wedge_of_card _ _ hT', wdg_wedge_of_card _ _ hT, fp_orderEmb_insert_zero T h0 hT hT',
      fp_det_corner _ hA, hminor]
    rfl
  · have hT' : (insert (0 : Fin (L+1)) T).card ≠ m + 1 := by
      rw [hcard]
      omega
    rw [wdg_wedge_of_card_ne _ _ hT', wdg_wedge_of_card_ne _ _ hT, mul_zero]

/-- A minor containing the row `0` vanishes when this row vanishes. -/
lemma fp_wedge_eq_zero_of_mem (Ξ : Matrix (Fin (L+1)) (Fin m) R) (hΞ : ∀ l, Ξ 0 l = 0)
    (S : Conf L) (h0 : (0 : Fin (L+1)) ∈ S) : wedge Ξ S = 0 := by
  by_cases hS : S.card = m
  · rw [wdg_wedge_of_card _ _ hS]
    obtain ⟨i, hi⟩ := wdg_exists_index S hS h0
    refine Matrix.det_eq_zero_of_row_eq_zero i fun l => ?_
    show Ξ (S.orderEmbOfFin hS i) l = 0
    rw [hi]
    exact hΞ l
  · exact wdg_wedge_of_card_ne _ _ hS

/-- A minor without the row `0` vanishes when the first column is supported at the site `0`. -/
lemma fp_wedge_cons_eq_zero (g : Fin (L+1) → R) (hg : ∀ r, r ≠ 0 → g r = 0)
    (Ψ : Matrix (Fin (L+1)) (Fin m) R) (S : Conf L) (h0 : (0 : Fin (L+1)) ∉ S) :
    wedge (fp_cons g Ψ) S = 0 := by
  by_cases hS : S.card = m + 1
  · rw [wdg_wedge_of_card _ _ hS]
    refine Matrix.det_eq_zero_of_column_eq_zero 0 fun i => ?_
    show g (S.orderEmbOfFin hS i) = 0
    exact hg _ fun e => h0 (e ▸ Finset.orderEmbOfFin_mem S hS i)
  · exact wdg_wedge_of_card_ne _ _ hS

/-- A minor is additive in the first column. -/
lemma fp_wedge_cons_add (g g' : Fin (L+1) → R) (Ψ : Matrix (Fin (L+1)) (Fin m) R) (S : Conf L) :
    wedge (fp_cons (fun r => g r + g' r) Ψ) S =
      wedge (fp_cons g Ψ) S + wedge (fp_cons g' Ψ) S := by
  by_cases hS : S.card = m + 1
  · have key : ∀ h : Fin (L+1) → R, (fp_cons h Ψ).submatrix (S.orderEmbOfFin hS) id =
        ((fp_cons (0 : Fin (L+1) → R) Ψ).submatrix (S.orderEmbOfFin hS) id).updateCol 0
          (fun i => h (S.orderEmbOfFin hS i)) := by
      intro h
      ext i k
      refine Fin.cases ?_ (fun l => ?_) k
      · rw [Matrix.updateCol_self]
        rfl
      · rw [Matrix.updateCol_ne (Fin.succ_ne_zero l)]
        show fp_cons h Ψ (S.orderEmbOfFin hS i) l.succ =
          fp_cons (0 : Fin (L+1) → R) Ψ (S.orderEmbOfFin hS i) l.succ
        rw [fp_cons_succ, fp_cons_succ]
    rw [wdg_wedge_of_card _ _ hS, wdg_wedge_of_card _ _ hS, wdg_wedge_of_card _ _ hS,
      key (fun r => g r + g' r), key g, key g']
    exact Matrix.det_updateCol_add _ 0 (fun i => g (S.orderEmbOfFin hS i))
      (fun i => g' (S.orderEmbOfFin hS i))
  · rw [wdg_wedge_of_card_ne _ _ hS, wdg_wedge_of_card_ne _ _ hS, wdg_wedge_of_card_ne _ _ hS,
      add_zero]

/-! ### Configurations and words -/

/-- A configuration without the auxiliary site is the lift of a word. -/
lemma fp_exists_lift (S : Conf L) (h0 : (0 : Fin (L+1)) ∉ S) (hS : S.card = M) :
    ∃ s : Sector L M, lift s = S := by
  have hmap : (univ.filter fun x : Fin L => x.succ ∈ S).map (Fin.succEmb L) = S := by
    ext r
    refine Fin.cases ?_ (fun y => ?_) r
    · constructor
      · intro h
        obtain ⟨x, _, hx⟩ := Finset.mem_map.mp h
        exact absurd hx (Fin.succ_ne_zero x)
      · intro h
        exact absurd h h0
    · exact (Finset.mem_map' (Fin.succEmb L)).trans
        (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y)))
  refine ⟨⟨univ.filter fun x : Fin L => x.succ ∈ S, ?_⟩, hmap⟩
  rw [← Finset.card_map (Fin.succEmb L), hmap, hS]

/-- A configuration with the auxiliary site is the lift of a word with this site added. -/
lemma fp_exists_insert_lift (S : Conf L) (h0 : (0 : Fin (L+1)) ∈ S) (hS : S.card = M + 1) :
    ∃ s : Sector L M, insert 0 (lift s) = S := by
  obtain ⟨s, hs⟩ := fp_exists_lift (M := M) (S.erase 0) (Finset.notMem_erase 0 S)
    (by rw [Finset.card_erase_of_mem h0, hS, Nat.add_sub_cancel])
  exact ⟨s, by rw [hs, Finset.insert_erase h0]⟩

/-- A sum over words as a sum over configurations, auxiliary site empty. -/
lemma fp_sum_lift (D : Matrix (Conf L) (Conf L) R) (F : Conf L → R)
    (hF : ∀ S : Conf L, (0 : Fin (L+1)) ∈ S ∨ S.card ≠ M → F S = 0) (S' : Conf L) :
    ∑ s : Sector L M, D S' (lift s) * F (lift s) = D.mulVec F S' := by
  have hsum : D.mulVec F S' = ∑ S : Conf L, D S' S * F S := rfl
  rw [hsum]
  refine Fintype.sum_of_injective (lift : Sector L M → Conf L) tr_lift_injective _ _
    (fun S hS => ?_) (fun s => rfl)
  have hz : F S = 0 := by
    apply hF
    by_contra hcon
    obtain ⟨s, hs⟩ := fp_exists_lift (M := M) S (fun h0 => hcon (Or.inl h0))
      (not_not.mp fun hne => hcon (Or.inr hne))
    exact hS ⟨s, hs⟩
  rw [hz, mul_zero]

/-- A sum over words as a sum over configurations, auxiliary site occupied. -/
lemma fp_sum_insert_lift (D : Matrix (Conf L) (Conf L) R) (F : Conf L → R)
    (hF : ∀ S : Conf L, (0 : Fin (L+1)) ∉ S ∨ S.card ≠ M + 1 → F S = 0) (S' : Conf L) :
    ∑ s : Sector L M, D S' (insert 0 (lift s)) * F (insert 0 (lift s)) = D.mulVec F S' := by
  have hsum : D.mulVec F S' = ∑ S : Conf L, D S' S * F S := rfl
  have hinj : Function.Injective fun s : Sector L M => (insert 0 (lift s) : Conf L) :=
    fun s s' h => fo_insert_lift_inj.mp h
  rw [hsum]
  refine Fintype.sum_of_injective (fun s : Sector L M => (insert 0 (lift s) : Conf L)) hinj _ _
    (fun S hS => ?_) (fun s => rfl)
  have hz : F S = 0 := by
    apply hF
    by_contra hcon
    obtain ⟨s, hs⟩ := fp_exists_insert_lift (M := M) S
      (not_not.mp fun h0 => hcon (Or.inl h0)) (not_not.mp fun hne => hcon (Or.inr hne))
    exact hS ⟨s, hs⟩
  rw [hz, mul_zero]

/-! ### The transfer matrix on an exterior product -/

/-- The transfer matrix with weights `1, b, c`, `c² - b² = 1`, applied to the minors of a matrix
`Ξ` whose row `0` vanishes: the result is the minor, on the rows of the word and the auxiliary
site, of the matrix `V1 * Ξ` preceded by the column `V1 e₀ + e₀`. -/
theorem fp_transfer_wedge (b c : R) (h : c * c - b * b = 1) (Ξ : Matrix (Fin (L+1)) (Fin M) R)
    (hΞ : ∀ l, Ξ 0 l = 0) (s' : Sector L M) :
    ∑ s : Sector L M,
        (transfer 1 b c : Matrix (Sector L M) (Sector L M) R) s' s * wedge Ξ (lift s)
      = wedge (fp_cons (fun r => V1 (L := L) b c r 0 + fp_e0 R L r) (V1 (L := L) b c * Ξ))
          (insert 0 (lift s')) := by
  have he0 : ∀ r : Fin (L+1), r ≠ 0 → fp_e0 R L r = 0 := fun r hr => fp_e0_of_ne hr
  have hF1 : ∀ S : Conf L, (0 : Fin (L+1)) ∈ S ∨ S.card ≠ M → wedge Ξ S = 0 := by
    rintro S (h0 | hS)
    · exact fp_wedge_eq_zero_of_mem Ξ hΞ S h0
    · exact wdg_wedge_of_card_ne Ξ S hS
  have hF2 : ∀ S : Conf L, (0 : Fin (L+1)) ∉ S ∨ S.card ≠ M + 1 →
      wedge (fp_cons (fp_e0 R L) Ξ) S = 0 := by
    rintro S (h0 | hS)
    · exact fp_wedge_cons_eq_zero (fp_e0 R L) he0 Ξ S h0
    · exact wdg_wedge_of_card_ne _ S hS
  have h1 : ∀ s : Sector L M,
      wedge (fp_cons (fp_e0 R L) Ξ) (insert 0 (lift s)) = wedge Ξ (lift s) := by
    intro s
    rw [fp_wedge_cons_insert (fp_e0 R L) Ξ (Or.inl hΞ) _ (tr_zero_notMem_lift s), fp_e0_zero,
      one_mul]
  have e1 : ∑ s : Sector L M, doubleRow 1 b c (lift s') (lift s) * wedge Ξ (lift s) =
      wedge (V1 (L := L) b c * Ξ) (lift s') :=
    (fp_sum_lift (doubleRow 1 b c) (wedge Ξ) hF1 (lift s')).trans
      (congrFun (doubleRow_mulVec_wedge b c h Ξ) (lift s'))
  have e2 : ∑ s : Sector L M, doubleRow 1 b c (insert 0 (lift s')) (insert 0 (lift s)) *
        wedge (fp_cons (fp_e0 R L) Ξ) (insert 0 (lift s)) =
      wedge (V1 (L := L) b c * fp_cons (fp_e0 R L) Ξ) (insert 0 (lift s')) :=
    (fp_sum_insert_lift (doubleRow 1 b c) (wedge (fp_cons (fp_e0 R L) Ξ)) hF2
        (insert 0 (lift s'))).trans
      (congrFun (doubleRow_mulVec_wedge b c h (fp_cons (fp_e0 R L) Ξ)) (insert 0 (lift s')))
  have e3 : ∑ s : Sector L M,
        (transfer 1 b c : Matrix (Sector L M) (Sector L M) R) s' s * wedge Ξ (lift s) =
      wedge (V1 (L := L) b c * fp_cons (fp_e0 R L) Ξ) (insert 0 (lift s'))
        + wedge (V1 (L := L) b c * Ξ) (lift s') := by
    rw [← e1, ← e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [tr_transfer_apply, add_mul, h1, add_comm]
  have e4 : wedge (V1 (L := L) b c * Ξ) (lift s') =
      wedge (fp_cons (fp_e0 R L) (V1 (L := L) b c * Ξ)) (insert 0 (lift s')) := by
    rw [fp_wedge_cons_insert (fp_e0 R L) (V1 (L := L) b c * Ξ) (Or.inr he0) _
      (tr_zero_notMem_lift s'), fp_e0_zero, one_mul]
  rw [e3, e4, fp_mul_cons, fp_mulVec_e0]
  exact (fp_wedge_cons_add (fun r => V1 (L := L) b c r 0) (fp_e0 R L) (V1 (L := L) b c * Ξ)
    (insert 0 (lift s'))).symm

/-! ### A triangular change of columns -/

/-- The triangular matrix with first row `(1, γ)` and diagonal `(1, μ)`. -/
def fp_U (γ μ : Fin m → R) : Matrix (Fin (m+1)) (Fin (m+1)) R :=
  Matrix.of (Fin.cons (Fin.cons 1 γ : Fin (m+1) → R)
    (fun k => (Fin.cons 0 (Matrix.diagonal μ k) : Fin (m+1) → R)) : Fin (m+1) → Fin (m+1) → R)

lemma fp_U_zero_zero (γ μ : Fin m → R) : fp_U γ μ 0 0 = 1 := rfl

lemma fp_U_zero_succ (γ μ : Fin m → R) (l : Fin m) : fp_U γ μ 0 l.succ = γ l := by
  simp [fp_U]

lemma fp_U_succ_zero (γ μ : Fin m → R) (k : Fin m) : fp_U γ μ k.succ 0 = 0 := by
  simp [fp_U]

lemma fp_U_succ_succ (γ μ : Fin m → R) (k l : Fin m) :
    fp_U γ μ k.succ l.succ = Matrix.diagonal μ k l := by
  simp [fp_U]

lemma fp_det_U (γ μ : Fin m → R) : (fp_U γ μ).det = ∏ l, μ l := by
  have hsub : (fp_U γ μ).submatrix Fin.succ Fin.succ = Matrix.diagonal μ := by
    ext k l
    exact fp_U_succ_succ γ μ k l
  rw [fp_det_corner _ (Or.inr fun k => fp_U_succ_zero γ μ k), hsub, Matrix.det_diagonal,
    fp_U_zero_zero, one_mul]

/-- Columns `μ_l Ψ_l + γ_l f` after a first column `f`: a triangular change of the columns
`f, Ψ_l`. -/
lemma fp_cons_mul_U (f : Fin (L+1) → R) (Ψ : Matrix (Fin (L+1)) (Fin m) R) (γ μ : Fin m → R) :
    fp_cons f Ψ * fp_U γ μ = fp_cons f (Matrix.of fun r l => μ l * Ψ r l + γ l * f r) := by
  ext r k
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun l => ?_) k
  · rw [fp_cons_zero, fp_U_zero_zero, mul_one, fp_cons_zero, Finset.sum_eq_zero, add_zero]
    intro x _
    rw [fp_U_succ_zero, mul_zero]
  · rw [fp_cons_zero, fp_U_zero_succ, fp_cons_succ, Matrix.of_apply]
    have hs : ∑ x : Fin m, fp_cons f Ψ r x.succ * fp_U γ μ x.succ l.succ = Ψ r l * μ l := by
      rw [← Matrix.mul_diagonal μ Ψ r l, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [fp_cons_succ, fp_U_succ_succ]
    rw [hs]
    ring

end general

/-! ### The Slater determinants as exterior products -/

variable {n : ℕ}

/-- The sine modes of the mode word `w` on the sites `0, …, 2n`, as columns. -/
def fp_Xi (p : Pairing n) (w : Word n) : Matrix (Fin (2*n+1)) (Fin n) ℝ :=
  Matrix.of fun r l => wave (2*n+1) (number p (ord w l)) r.val

lemma fp_Xi_zero (p : Pairing n) (w : Word n) (l : Fin n) : fp_Xi p w 0 l = 0 := by
  simp [fp_Xi, wave]

/-- The Slater determinant is the exterior product of the sine modes on the chain sites. -/
lemma fp_wedge_Xi (p : Pairing n) (s w : Word n) :
    wedge (fp_Xi p w) (lift s) = slaterMatrix p s w := by
  rw [wdg_wedge_of_card _ _ (tr_card_lift s), fp_orderEmb_lift s (tr_card_lift s),
    slaterMatrix_eq, ← Matrix.det_transpose]
  rfl

/-- The entries of `transfer_slater`. -/
lemma fp_entry (p : Pairing n) (t c : ℝ) (hc : c * c = 1 + t * t) (s' w : Word n) :
    ∑ s : Word n, (transfer (L := 2*n) (M := n) 1 t c : Matrix (Word n) (Word n) ℝ) s' s
        * slaterMatrix p s w
      = slaterMatrix p s' w
        * ((1 + V1 (L := 2*n) t c 0 0) * ∏ a ∈ w.val, mu t (node p a)) := by
  have hcb : c * c - t * t = 1 := by
    rw [hc]
    ring
  have hV : ∀ l : Fin n, ∃ γ : ℝ,
      (V1 (L := 2*n) t c).mulVec (fun r : Fin (2*n+1) => wave (2*n+1) (number p (ord w l)) r.val)
        = fun r => mu t (node p (ord w l)) * wave (2*n+1) (number p (ord w l)) r.val
          + γ * (V1 (L := 2*n) t c r 0 + if r = 0 then 1 else 0) := fun l =>
    V1_wave n t c hc (number p (ord w l))
      (one_sub_sOf_mul_pos t (node p (ord w l)) (node_abs_lt p (ord w l))).ne'
  choose γ hγ using hV
  have hA : V1 (L := 2*n) t c * fp_Xi p w =
      Matrix.of fun r l => mu t (node p (ord w l)) * fp_Xi p w r l
        + γ l * (V1 (L := 2*n) t c r 0 + fp_e0 ℝ (2*n) r) := by
    ext r l
    exact congrFun (hγ l) r
  have hU : fp_cons (fun r => V1 (L := 2*n) t c r 0 + fp_e0 ℝ (2*n) r) (fp_Xi p w)
        * fp_U γ (fun l => mu t (node p (ord w l)))
      = fp_cons (fun r => V1 (L := 2*n) t c r 0 + fp_e0 ℝ (2*n) r)
          (Matrix.of fun r l => mu t (node p (ord w l)) * fp_Xi p w r l
            + γ l * (V1 (L := 2*n) t c r 0 + fp_e0 ℝ (2*n) r)) :=
    fp_cons_mul_U _ _ _ _
  have h1 := fp_transfer_wedge (M := n) t c hcb (fp_Xi p w) (fp_Xi_zero p w) s'
  simp_rw [fp_wedge_Xi] at h1
  rw [h1, hA, ← hU, wedge_mul,
    fp_wedge_cons_insert _ _ (Or.inl (fp_Xi_zero p w)) _ (tr_zero_notMem_lift s'), fp_wedge_Xi,
    fp_det_U, prod_ord w (fun a => mu t (node p a)), fp_e0_zero]
  ring

/-! ### The theorems -/

/-- At the free point the transfer matrix is diagonal in the Slater frame. -/
theorem transfer_slater (p : Pairing n) (t c : ℝ) (hc : c * c = 1 + t * t) :
    (transfer (L := 2*n) (M := n) 1 t c : Matrix (Word n) (Word n) ℝ) * slaterMatrix p
      = slaterMatrix p * Matrix.diagonal fun w : Word n =>
          (1 + V1 (L := 2*n) t c 0 0) * ∏ a ∈ w.val, mu t (node p a) := by
  ext s' w
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  exact fp_entry p t c hc s' w

/-- A rational free point whose eigenvalues separate the groups of words. -/
theorem exists_free_point (p : Pairing n) : ∃ (t : ℚ) (c : ℝ) (lam : Word n → ℝ),
    c * c = 1 + (t : ℝ) * (t : ℝ) ∧
    (transfer (L := 2*n) (M := n) 1 (t : ℝ) c : Matrix (Word n) (Word n) ℝ) * slaterMatrix p
      = slaterMatrix p * Matrix.diagonal lam ∧
    ∀ w w' : Word n, lam w = lam w' → singles p w = singles p w' := by
  obtain ⟨t, ht⟩ := exists_separating p
  have hpos : (0:ℝ) ≤ 1 + (t:ℝ) * (t:ℝ) := add_nonneg zero_le_one (mul_self_nonneg _)
  have hcc : √(1 + (t:ℝ) * (t:ℝ)) * √(1 + (t:ℝ) * (t:ℝ)) = 1 + (t:ℝ) * (t:ℝ) :=
    Real.mul_self_sqrt hpos
  refine ⟨t, √(1 + (t:ℝ) * (t:ℝ)), fun w =>
    (1 + V1 (L := 2*n) (t:ℝ) (√(1 + (t:ℝ) * (t:ℝ))) 0 0) * ∏ a ∈ w.val, mu (t:ℝ) (node p a),
    hcc, transfer_slater p _ _ hcc, ?_⟩
  intro w w' h
  have h1 : (0:ℝ) < 1 + V1 (L := 2*n) (t:ℝ) (√(1 + (t:ℝ) * (t:ℝ))) 0 0 := by
    have h2 := V1_zero_zero_nonneg (L := 2*n) (t:ℝ) (√(1 + (t:ℝ) * (t:ℝ)))
    linarith
  exact ht w w' (mul_left_cancel₀ h1.ne' h)

end XXZ.Step37
