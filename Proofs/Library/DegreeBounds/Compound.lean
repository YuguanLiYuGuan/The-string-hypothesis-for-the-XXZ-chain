import Mathlib
import XXZ.Step37Defs

/-! Step 37. The compound of a Vandermonde matrix is invertible.

The `b`-th compound (exterior power) of a square matrix `A` over `Fin m` is the matrix of its
`b × b` minors, indexed by the `b`-element subsets of `Fin m` (`Sector m b`), each listed in
increasing order (`cmp_ord`).

* `cmp_cauchyBinet`, `cmp_det_mul`, `cmp_det_submatrix_mul`: the Cauchy–Binet formula of TauCeti
  (`TauCeti.det_mul_transpose_eq_sum_plucker_mul`) with `Sector m b` as index set; the last form
  says that the compound of a product is the product of the compounds.
* `cmp_det_one_submatrix`: the compound of the identity matrix is the identity matrix.
* `cmp_compound_inv`: if `W * V = 1` then the compounds of `W` and `V` are inverse to each other.
* `cmp_push`: the `b`-subsets of a finite set `F` of a linear order, parametrised by the
  `b`-subsets of `Fin F.card` through the increasing enumeration of `F`;
  `cmp_sum_push`, `cmp_gvDet_push`: sums over `F.powersetCard b`, and the generalized Vandermonde
  minors `gvDet` with the ranks in `F` as exponents, in this parametrisation.
* `gvDet_unique`: the generalized Vandermonde minors separate functions on `b`-subsets
  (sums over the sets of exponents); `cmp_gvDet_unique_nodes`: the same for sums over the sets
  of nodes.

No case distinction on `b` is needed: for `b = 0` the only subset is empty and all minors are
`1`; for `b > F.card` there are no subsets. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

/-! ### Subsets of `Fin m` in increasing order and the Cauchy–Binet formula -/

/-- The increasing enumeration of a `b`-element subset of `Fin m`. -/
def cmp_ord {m b : ℕ} (s : Sector m b) : Fin b ↪o Fin m := s.val.orderEmbOfFin s.property

/-- On words `cmp_ord` is the enumeration `ord` of step 36. -/
theorem cmp_ord_eq_ord {n : ℕ} (s : Word n) : cmp_ord s = ord s := rfl

theorem cmp_ord_mem {m b : ℕ} (s : Sector m b) (l : Fin b) : cmp_ord s l ∈ s.val :=
  Finset.orderEmbOfFin_mem _ _ _

theorem cmp_exists_ord {m b : ℕ} {s : Sector m b} {a : Fin m} (ha : a ∈ s.val) :
    ∃ l, cmp_ord s l = a := by
  have h : a ∈ Set.range (s.val.orderEmbOfFin s.property) := by
    rw [Finset.range_orderEmbOfFin]
    exact ha
  exact h

/-- The `b`-element subsets of `Fin m` as elements of Mathlib's `Set.powersetCard`. -/
def cmp_sectorEquiv (m b : ℕ) : Sector m b ≃ Set.powersetCard (Fin m) b where
  toFun s := ⟨s.val, Set.powersetCard.mem_iff.mpr s.property⟩
  invFun s := ⟨s.val, Set.powersetCard.mem_iff.mp s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The Cauchy–Binet formula**, with the `b`-element subsets of `Fin m` as index set. -/
theorem cmp_cauchyBinet {R : Type*} [CommRing R] {m b : ℕ} (X Y : Matrix (Fin b) (Fin m) R) :
    (X * Y.transpose).det =
      ∑ s : Sector m b, (X.submatrix id (cmp_ord s)).det * (Y.submatrix id (cmp_ord s)).det := by
  have hX : Matrix.of X.row = X := by ext; simp only [Matrix.of_apply, Matrix.row_apply]
  have hY : Matrix.of Y.row = Y := by ext; simp only [Matrix.of_apply, Matrix.row_apply]
  have h := TauCeti.det_mul_transpose_eq_sum_plucker_mul X.row Y.row
  rw [hX, hY] at h
  rw [h]
  symm
  refine Fintype.sum_equiv (cmp_sectorEquiv m b) _ _ fun s => ?_
  rw [TauCeti.plucker_apply, TauCeti.plucker_apply]
  rfl

/-- The Cauchy–Binet formula for the determinant of a product of two rectangular matrices. -/
theorem cmp_det_mul {R : Type*} [CommRing R] {m b : ℕ} (A : Matrix (Fin b) (Fin m) R)
    (B : Matrix (Fin m) (Fin b) R) :
    (A * B).det =
      ∑ s : Sector m b, (A.submatrix id (cmp_ord s)).det * (B.submatrix (cmp_ord s) id).det := by
  have h := cmp_cauchyBinet A B.transpose
  rw [Matrix.transpose_transpose] at h
  rw [h]
  refine sum_congr rfl fun s _ => ?_
  rw [← Matrix.det_transpose (B.submatrix (cmp_ord s) id)]
  rfl

/-- The compound of a product is the product of the compounds: a minor of a product is the sum
of the products of the minors. -/
theorem cmp_det_submatrix_mul {R : Type*} [CommRing R] {m b : ℕ} {p q : Type*}
    (A : Matrix p (Fin m) R) (B : Matrix (Fin m) q R) (f : Fin b → p) (g : Fin b → q) :
    ((A * B).submatrix f g).det =
      ∑ s : Sector m b, (A.submatrix f (cmp_ord s)).det * (B.submatrix (cmp_ord s) g).det := by
  have h1 : (A * B).submatrix f g = A.submatrix f id * B.submatrix id g := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
  rw [h1, cmp_det_mul]
  rfl

/-- The compound of the identity matrix is the identity matrix. -/
theorem cmp_det_one_submatrix {R : Type*} [CommRing R] {m b : ℕ} (S T : Sector m b) :
    ((1 : Matrix (Fin m) (Fin m) R).submatrix (cmp_ord S) (cmp_ord T)).det =
      if S = T then 1 else 0 := by
  split_ifs with hST
  · subst hST
    rw [Matrix.submatrix_one _ (cmp_ord S).injective, Matrix.det_one]
  · have hsub : ¬ S.val ⊆ T.val := fun hsub =>
      hST (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.property, T.property])))
    obtain ⟨a, haS, haT⟩ := Finset.not_subset.mp hsub
    obtain ⟨k, rfl⟩ := cmp_exists_ord haS
    apply Matrix.det_eq_zero_of_row_eq_zero k
    intro l
    rw [Matrix.submatrix_apply, Matrix.one_apply, ite_eq_right]
    intro h
    exact haT (h ▸ cmp_ord_mem T l)

/-- **The compounds of inverse matrices are inverse to each other.** -/
theorem cmp_compound_inv {R : Type*} [CommRing R] {m b : ℕ} {W V : Matrix (Fin m) (Fin m) R}
    (h : W * V = 1) (S T : Sector m b) :
    ∑ J : Sector m b, (W.submatrix (cmp_ord S) (cmp_ord J)).det *
        (V.submatrix (cmp_ord J) (cmp_ord T)).det = if S = T then 1 else 0 := by
  rw [← cmp_det_submatrix_mul, h, cmp_det_one_submatrix]

/-- A function killed by a matrix `G` that has a left inverse `H` is zero. -/
theorem cmp_eq_zero_of_left_inverse {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (G H : ι → ι → R) (hHG : ∀ S' S, ∑ T, H S' T * G T S = if S' = S then 1 else 0)
    (c : ι → R) (hc : ∀ T, ∑ S, c S * G T S = 0) (S' : ι) : c S' = 0 := by
  have h1 : c S' = ∑ S, c S * (if S' = S then 1 else 0) := by
    rw [Finset.sum_eq_single S']
    · rw [ite_eq_left rfl, mul_one]
    · intro S _ hS
      rw [ite_eq_right (Ne.symm hS), mul_zero]
    · intro hS'
      exact absurd (mem_univ S') hS'
  have h2 : ∑ S, c S * (if S' = S then 1 else 0) = ∑ T, H S' T * ∑ S, c S * G T S := by
    simp_rw [← hHG S', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => sum_congr rfl fun S _ => ?_
    ring
  rw [h1, h2]
  refine sum_eq_zero fun T _ => ?_
  rw [hc T, mul_zero]

/-! ### Subsets of a finite set of a linear order -/

section push
variable {κ : Type*} [LinearOrder κ]

/-- `gvDet` for two sets of the same given size. -/
theorem cmp_gvDet_eq (x : κ → ℝ) (e : κ → ℕ) {I J : Finset κ} {b : ℕ}
    (hI : I.card = b) (hJ : J.card = b) :
    gvDet x e I J =
      (Matrix.of fun r l : Fin b => x (J.orderEmbOfFin hJ l) ^ e (I.orderEmbOfFin hI r)).det := by
  subst hI
  unfold gvDet
  rw [dite_eq_left hJ]

/-- `gvDet x e I J` depends only on the nodes on `J` and on the exponents on `I`. -/
theorem cmp_gvDet_congr {x x' : κ → ℝ} {e e' : κ → ℕ} {I J : Finset κ}
    (hx : ∀ j ∈ J, x j = x' j) (he : ∀ i ∈ I, e i = e' i) : gvDet x e I J = gvDet x' e' I J := by
  unfold gvDet
  split_ifs with h
  · refine congrArg Matrix.det ?_
    ext r l
    rw [Matrix.of_apply, Matrix.of_apply, hx _ (J.orderEmbOfFin_mem h l),
      he _ (I.orderEmbOfFin_mem rfl r)]
  · rfl

/-- The rank in `F` of the `a`-th element of `F` is `a`. -/
theorem cmp_rank_orderEmbOfFin (F : Finset κ) {m : ℕ} (hm : F.card = m) (a : Fin m) :
    (F.filter (· < F.orderEmbOfFin hm a)).card = a.val := by
  have hF : F.filter (· < F.orderEmbOfFin hm a) =
      (univ.filter (· < a)).map (F.orderEmbOfFin hm).toEmbedding := by
    ext j
    simp only [mem_filter, mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hj, hlt⟩
      obtain ⟨c, rfl⟩ : ∃ c, F.orderEmbOfFin hm c = j := by
        have hr : j ∈ Set.range (F.orderEmbOfFin hm) := by
          rw [Finset.range_orderEmbOfFin]
          exact hj
        exact hr
      exact ⟨c, (F.orderEmbOfFin hm).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem F hm c, (F.orderEmbOfFin hm).lt_iff_lt.mpr hc⟩
  rw [hF, card_map, Finset.filter_gt_eq_Iio, Fin.card_Iio]

/-- The `b`-element subset of `F` whose elements have the ranks in `S`. -/
def cmp_push (F : Finset κ) {b : ℕ} (S : Sector F.card b) : Finset κ :=
  S.val.map (F.orderEmbOfFin rfl).toEmbedding

theorem cmp_push_card (F : Finset κ) {b : ℕ} (S : Sector F.card b) : (cmp_push F S).card = b := by
  unfold cmp_push
  rw [card_map, S.property]

theorem cmp_push_subset (F : Finset κ) {b : ℕ} (S : Sector F.card b) : cmp_push F S ⊆ F := by
  intro j hj
  obtain ⟨a, -, rfl⟩ := mem_map.mp hj
  exact F.orderEmbOfFin_mem rfl a

theorem cmp_push_mem (F : Finset κ) {b : ℕ} (S : Sector F.card b) :
    cmp_push F S ∈ F.powersetCard b :=
  mem_powersetCard.mpr ⟨cmp_push_subset F S, cmp_push_card F S⟩

theorem cmp_push_injective (F : Finset κ) (b : ℕ) :
    Function.Injective (cmp_push F : Sector F.card b → Finset κ) := by
  intro S T hST
  exact Subtype.ext (Finset.map_injective _ hST)

/-- Every `b`-element subset of `F` is a `cmp_push`. -/
theorem cmp_push_surj (F : Finset κ) {b : ℕ} {I : Finset κ} (hI : I ∈ F.powersetCard b) :
    ∃ S : Sector F.card b, cmp_push F S = I := by
  obtain ⟨hIF, hIb⟩ := mem_powersetCard.mp hI
  have hmap : (univ.filter fun a : Fin F.card => F.orderEmbOfFin rfl a ∈ I).map
      (F.orderEmbOfFin rfl).toEmbedding = I := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hj
      obtain ⟨a, rfl⟩ : ∃ a, F.orderEmbOfFin rfl a = j := by
        have hr : j ∈ Set.range (F.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hIF hj
        exact hr
      exact ⟨a, hj, rfl⟩
  refine ⟨⟨univ.filter fun a : Fin F.card => F.orderEmbOfFin rfl a ∈ I, ?_⟩, hmap⟩
  rw [← card_map (F.orderEmbOfFin rfl).toEmbedding, hmap, hIb]

/-- A sum over the `b`-element subsets of `F` as a sum over the `b`-element subsets of
`Fin F.card`. -/
theorem cmp_sum_push (F : Finset κ) (b : ℕ) {M : Type*} [AddCommMonoid M] (f : Finset κ → M) :
    ∑ I ∈ F.powersetCard b, f I = ∑ S : Sector F.card b, f (cmp_push F S) := by
  symm
  refine Finset.sum_bij (fun S _ => cmp_push F S) (fun S _ => cmp_push_mem F S)
    (fun S _ T _ hST => cmp_push_injective F b hST) (fun I hI => ?_) (fun _ _ => rfl)
  obtain ⟨S, hS⟩ := cmp_push_surj F hI
  exact ⟨S, mem_univ S, hS⟩

/-- The increasing enumeration of `cmp_push F S`. -/
theorem cmp_push_orderEmbOfFin (F : Finset κ) {b : ℕ} (S : Sector F.card b)
    (h : (cmp_push F S).card = b) (r : Fin b) :
    (cmp_push F S).orderEmbOfFin h r = F.orderEmbOfFin rfl (cmp_ord S r) := by
  have hu := Finset.orderEmbOfFin_unique (s := cmp_push F S) h
    (f := fun r => F.orderEmbOfFin rfl (cmp_ord S r))
    (fun r => Finset.mem_map_of_mem _ (cmp_ord_mem S r))
    (fun r r' hrr' => (F.orderEmbOfFin rfl).strictMono ((cmp_ord S).strictMono hrr'))
  exact (congrFun hu r).symm

/-- The generalized Vandermonde minor with the ranks in `F` as exponents is a minor of the
Vandermonde matrix of the nodes of `F`: rows `T` (the nodes), columns `S` (the exponents). -/
theorem cmp_gvDet_push (F : Finset κ) (x : κ → ℝ) {b : ℕ} (S T : Sector F.card b) :
    gvDet x (fun j => (F.filter (· < j)).card) (cmp_push F S) (cmp_push F T) =
      ((Matrix.vandermonde fun a => x (F.orderEmbOfFin rfl a)).submatrix
        (cmp_ord T) (cmp_ord S)).det := by
  rw [cmp_gvDet_eq x _ (cmp_push_card F S) (cmp_push_card F T),
    ← Matrix.det_transpose ((Matrix.vandermonde fun a => x (F.orderEmbOfFin rfl a)).submatrix
      (cmp_ord T) (cmp_ord S))]
  refine congrArg Matrix.det ?_
  ext r l
  rw [Matrix.of_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.vandermonde_apply,
    cmp_push_orderEmbOfFin, cmp_push_orderEmbOfFin]
  exact congrArg (fun k : ℕ => x (F.orderEmbOfFin rfl (cmp_ord T l)) ^ k)
    (cmp_rank_orderEmbOfFin F rfl (cmp_ord S r))

/-- The Vandermonde matrix of nodes that are distinct on `F` is invertible. -/
theorem cmp_vandermonde_det_ne_zero (F : Finset κ) (x : κ → ℝ) (hx : Set.InjOn x F) :
    (Matrix.vandermonde fun a => x (F.orderEmbOfFin rfl a)).det ≠ 0 := by
  refine Matrix.det_vandermonde_ne_zero_iff.mpr fun a a' haa => ?_
  exact (F.orderEmbOfFin rfl).injective
    (hx (F.orderEmbOfFin_mem rfl a) (F.orderEmbOfFin_mem rfl a') haa)

end push

/-! ### The generalized Vandermonde minors separate functions on subsets -/

/-- **The compound of a Vandermonde matrix is invertible.** If the nodes `x` are distinct on `F`,
a function `c` on the `b`-element subsets of `F` whose sums against all the generalized
Vandermonde minors (exponents: the ranks in `F`) vanish is zero. -/
theorem gvDet_unique {κ : Type*} [LinearOrder κ] (F : Finset κ) (x : κ → ℝ) (hx : Set.InjOn x F)
    (b : ℕ) (c : Finset κ → ℝ)
    (h : ∀ J ∈ F.powersetCard b,
      ∑ I ∈ F.powersetCard b, c I * gvDet x (fun j => (F.filter (· < j)).card) I J = 0) :
    ∀ I ∈ F.powersetCard b, c I = 0 := by
  set V : Matrix (Fin F.card) (Fin F.card) ℝ :=
    Matrix.vandermonde fun a => x (F.orderEmbOfFin rfl a) with hV
  have hdet : V.det ≠ 0 := cmp_vandermonde_det_ne_zero F x hx
  have hWV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hdet)
  have hyp : ∀ T : Sector F.card b,
      ∑ S : Sector F.card b, c (cmp_push F S) * (V.submatrix (cmp_ord T) (cmp_ord S)).det = 0 := by
    intro T
    have hT := h (cmp_push F T) (cmp_push_mem F T)
    rw [cmp_sum_push] at hT
    rw [← hT]
    refine sum_congr rfl fun S _ => ?_
    rw [cmp_gvDet_push]
  intro I hI
  obtain ⟨S, rfl⟩ := cmp_push_surj F hI
  exact cmp_eq_zero_of_left_inverse (fun T S => (V.submatrix (cmp_ord T) (cmp_ord S)).det)
    (fun S' T => (V⁻¹.submatrix (cmp_ord S') (cmp_ord T)).det) (cmp_compound_inv hWV)
    (fun S => c (cmp_push F S)) hyp S

/-- The transposed form of `gvDet_unique`: the sums run over the sets of nodes, for each set of
exponents. -/
theorem cmp_gvDet_unique_nodes {κ : Type*} [LinearOrder κ] (F : Finset κ) (x : κ → ℝ)
    (hx : Set.InjOn x F) (b : ℕ) (c : Finset κ → ℝ)
    (h : ∀ I ∈ F.powersetCard b,
      ∑ J ∈ F.powersetCard b, c J * gvDet x (fun j => (F.filter (· < j)).card) I J = 0) :
    ∀ J ∈ F.powersetCard b, c J = 0 := by
  set V : Matrix (Fin F.card) (Fin F.card) ℝ :=
    Matrix.vandermonde fun a => x (F.orderEmbOfFin rfl a) with hV
  have hdet : V.det ≠ 0 := cmp_vandermonde_det_ne_zero F x hx
  have hVW : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hdet)
  have hyp : ∀ S : Sector F.card b,
      ∑ T : Sector F.card b, c (cmp_push F T) * (V.submatrix (cmp_ord T) (cmp_ord S)).det = 0 := by
    intro S
    have hS := h (cmp_push F S) (cmp_push_mem F S)
    rw [cmp_sum_push] at hS
    rw [← hS]
    refine sum_congr rfl fun T _ => ?_
    rw [cmp_gvDet_push]
  intro J hJ
  obtain ⟨T, rfl⟩ := cmp_push_surj F hJ
  refine cmp_eq_zero_of_left_inverse (fun S T => (V.submatrix (cmp_ord T) (cmp_ord S)).det)
    (fun T' S => (V⁻¹.submatrix (cmp_ord S) (cmp_ord T')).det) (fun T' T => ?_)
    (fun T => c (cmp_push F T)) hyp T
  have hc := cmp_compound_inv hVW T T'
  have hif : (if T' = T then (1 : ℝ) else 0) = if T = T' then 1 else 0 := by
    by_cases hTT : T = T'
    · rw [ite_eq_left hTT, ite_eq_left hTT.symm]
    · rw [ite_eq_right hTT, ite_eq_right (Ne.symm hTT)]
  rw [hif, ← hc]
  exact sum_congr rfl fun S _ => mul_comm _ _

end XXZ.Step37
