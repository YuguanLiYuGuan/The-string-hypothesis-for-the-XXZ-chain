import Mathlib

/-! Step 36, item 4c. Determinant lemmas behind the Slater–Condon rules.

All statements are about real square matrices and do not mention the chain.

* `det_eq_zero_of_zero_rows`: a matrix with more than `q` zero rows, minus a product
  `U * Bᵀ` with `q` columns, is singular.
* `det_one_sub_rank_one`, `det_one_sub_rank_two`: the identity minus a matrix of rank one
  or two.
* `det_two_zero`: a diagonal matrix of ones with exactly two zeros, minus a matrix of
  rank two, has determinant the product of two minors of size two.
* `sign_eq_one_of_vandermonde_pos`, `vandermonde_pos_of_pair`: a tuple which is increasing
  except that two neighbouring places carry two consecutive integers is an even
  rearrangement of its increasing enumeration.

The three determinant evaluations use Sylvester's identity `det (1 - A B) = det (1 - B A)`
from Mathlib. -/
noncomputable section
open Finset
namespace XXZ.Step36

variable {m : ℕ}

/-- More zero rows than the rank of the perturbation. -/
theorem det_eq_zero_of_zero_rows {q : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (U B : Matrix (Fin m) (Fin q) ℝ) (Z : Finset (Fin m)) (hZ : q < Z.card)
    (hM : ∀ k ∈ Z, ∀ l, M k l = 0) : (M - U * B.transpose).det = 0 := by
  classical
  -- a nonzero vector supported on `Z` and annihilating the columns of `U`
  let L : (Z → ℝ) →ₗ[ℝ] (Fin q → ℝ) :=
    { toFun := fun c i => ∑ z : Z, c z * U z i
      map_add' := by
        intro c d
        ext i
        simp [add_mul, sum_add_distrib]
      map_smul' := by
        intro r c
        ext i
        simp [mul_sum, mul_assoc] }
  have hker : ∃ c : Z → ℝ, c ≠ 0 ∧ L c = 0 := by
    by_contra hcon
    push_neg at hcon
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      by_contra hne
      exact hcon c hne hc
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at hle
    omega
  obtain ⟨c, hc, hLc⟩ := hker
  let c' : Fin m → ℝ := fun k => if h : k ∈ Z then c ⟨k, h⟩ else 0
  have hc'Z (z : Z) : c' z.val = c z := by simp [c', z.property]
  have hc'0 (k : Fin m) (hk : k ∉ Z) : c' k = 0 := by simp [c', hk]
  have hU (i : Fin q) : ∑ k, c' k * U k i = 0 := by
    have h : ∑ z : Z, c z * U z i = 0 := congrFun hLc i
    rw [← h, ← Finset.sum_subset (Finset.subset_univ Z)
      (fun k _ hk => by rw [hc'0 k hk, zero_mul]), ← Finset.sum_coe_sort Z]
    exact sum_congr rfl fun z _ => by rw [hc'Z]
  have hMz (k l : Fin m) : c' k * M k l = 0 := by
    by_cases hk : k ∈ Z
    · rw [hM k hk l, mul_zero]
    · rw [hc'0 k hk, zero_mul]
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨c', ?_, ?_⟩
  · intro h0
    apply hc
    ext z
    rw [← hc'Z, h0]
    rfl
  · ext l
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    calc ∑ k, c' k * (M k l - ∑ i, U k i * B l i)
        = ∑ k, (c' k * M k l - ∑ i, c' k * U k i * B l i) := by
          refine sum_congr rfl fun k _ => ?_
          rw [mul_sub, mul_sum]
          simp only [mul_assoc]
      _ = 0 := by
          rw [sum_sub_distrib, sum_comm, sum_eq_zero (fun k _ => hMz k l), zero_sub,
            neg_eq_zero]
          refine sum_eq_zero fun i _ => ?_
          rw [← sum_mul, hU, zero_mul]

lemma sum_ind_mul (a : Fin m) (F : Fin m → ℝ) :
    ∑ k, (if k = a then (1:ℝ) else 0) * F k = F a := by
  rw [sum_eq_single a]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (mem_univ _) h

lemma sum_mul_ind (a : Fin m) (F : Fin m → ℝ) :
    ∑ k, F k * (if k = a then (1:ℝ) else 0) = F a := by
  rw [sum_eq_single a]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (mem_univ _) h

/-- The identity minus a matrix of rank one. -/
theorem det_one_sub_rank_one (u b : Fin m → ℝ) :
    (Matrix.of fun k l => (if k = l then (1:ℝ) else 0) - u k * b l).det =
      1 - ∑ k, b k * u k := by
  let A : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun k _ => u k
  let B : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ l => b l
  have h : (Matrix.of fun k l => (if k = l then (1:ℝ) else 0) - u k * b l) = 1 - A * B := by
    ext k l
    simp [A, B, Matrix.mul_apply, Matrix.one_apply]
  rw [h, Matrix.det_one_sub_mul_comm, Matrix.det_fin_one]
  simp [A, B, Matrix.mul_apply]

/-- The identity minus a matrix of rank two. -/
theorem det_one_sub_rank_two (u b u' b' : Fin m → ℝ) :
    (Matrix.of fun k l => (if k = l then (1:ℝ) else 0) - u k * b l - u' k * b' l).det =
      (1 - ∑ k, b k * u k) * (1 - ∑ k, b' k * u' k) -
        (∑ k, b k * u' k) * (∑ k, b' k * u k) := by
  let A : Matrix (Fin m) (Fin 2) ℝ := Matrix.of fun k i => ![u k, u' k] i
  let B : Matrix (Fin 2) (Fin m) ℝ := Matrix.of fun i l => ![b l, b' l] i
  have h : (Matrix.of fun k l => (if k = l then (1:ℝ) else 0) - u k * b l - u' k * b' l) =
      1 - A * B := by
    ext k l
    simp only [A, B, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [h, Matrix.det_one_sub_mul_comm, Matrix.det_fin_two]
  simp only [A, B, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp

private lemma det_fromBlocks_zero₁₁ (X Y W : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.fromBlocks 0 X Y W).det = X.det * Y.det := by
  have h : Matrix.fromBlocks 0 X Y W =
      (Matrix.fromBlocks X 0 W Y).submatrix id (Equiv.sumComm (Fin 2) (Fin 2)) := by
    ext (i | i) (j | j) <;> simp
  have hs : Equiv.Perm.sign (Equiv.sumComm (Fin 2) (Fin 2)) = 1 := by decide
  rw [h, Matrix.det_permute', hs, Matrix.det_fromBlocks_zero₁₂]
  simp

/-- A diagonal matrix of ones with exactly two zeros, minus a matrix of rank two. -/
theorem det_two_zero {k₁ k₂ : Fin m} (hk : k₁ ≠ k₂) (u b u' b' : Fin m → ℝ) :
    (Matrix.of fun k l => (if k = l ∧ k ≠ k₁ ∧ k ≠ k₂ then (1:ℝ) else 0)
        - u k * b l - u' k * b' l).det =
      (u k₁ * u' k₂ - u' k₁ * u k₂) * (b k₁ * b' k₂ - b' k₁ * b k₂) := by
  have ind (k l : Fin m) : (if k = l ∧ k ≠ k₁ ∧ k ≠ k₂ then (1:ℝ) else 0) =
      (if k = l then 1 else 0) - (if k = k₁ then 1 else 0) * (if l = k₁ then 1 else 0)
        - (if k = k₂ then 1 else 0) * (if l = k₂ then 1 else 0) := by
    by_cases hkl : k = l
    · subst hkl
      by_cases h1 : k = k₁
      · subst h1
        simp [hk]
      · by_cases h2 : k = k₂
        · subst h2
          simp [h1]
        · simp [h1, h2]
    · by_cases h1 : k = k₁
      · subst h1
        have h3 : ¬ l = k := fun e => hkl e.symm
        simp [hkl, hk, h3]
      · by_cases h2 : k = k₂
        · subst h2
          have h4 : ¬ l = k := fun e => hkl e.symm
          simp [hkl, h1, h4]
        · simp [hkl, h1, h2]
  let A : Matrix (Fin m) (Fin 2 ⊕ Fin 2) ℝ := Matrix.of fun k c =>
    Sum.elim (fun i : Fin 2 => ![if k = k₁ then (1:ℝ) else 0, if k = k₂ then 1 else 0] i)
      (fun i : Fin 2 => ![u k, u' k] i) c
  let C : Matrix (Fin 2 ⊕ Fin 2) (Fin m) ℝ := Matrix.of fun c l =>
    Sum.elim (fun i : Fin 2 => ![if l = k₁ then (1:ℝ) else 0, if l = k₂ then 1 else 0] i)
      (fun i : Fin 2 => ![b l, b' l] i) c
  have h : (Matrix.of fun k l => (if k = l ∧ k ≠ k₁ ∧ k ≠ k₂ then (1:ℝ) else 0)
        - u k * b l - u' k * b' l) = 1 - A * C := by
    ext k l
    rw [Matrix.of_apply, ind]
    simp only [A, C, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-u k₁, -u' k₁], ![-u k₂, -u' k₂]]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-b k₁, -b k₂], ![-b' k₁, -b' k₂]]
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i i' =>
    (if i = i' then (1:ℝ) else 0) - ∑ k, ![b k, b' k] i * ![u k, u' k] i'
  have hblock : 1 - C * A = Matrix.fromBlocks 0 X Y W := by
    ext (i | i) (i' | i')
    · fin_cases i <;> fin_cases i' <;>
        simp [A, C, Matrix.mul_apply, Matrix.one_apply, sum_ind_mul, hk, hk.symm]
    · fin_cases i <;> fin_cases i' <;>
        simp [A, C, X, Matrix.mul_apply, Matrix.one_apply, sum_ind_mul]
    · fin_cases i <;> fin_cases i' <;>
        simp [A, C, Y, Matrix.mul_apply, Matrix.one_apply, sum_mul_ind]
    · simp [A, C, W, Matrix.mul_apply, Matrix.one_apply]
  rw [h, Matrix.det_one_sub_mul_comm, hblock, det_fromBlocks_zero₁₁, Matrix.det_fin_two,
    Matrix.det_fin_two]
  simp only [X, Y, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### Even rearrangements -/

/-- A permutation which rearranges an increasing integer tuple into one with positive
Vandermonde product is even. -/
theorem sign_eq_one_of_vandermonde_pos (σ : Equiv.Perm (Fin m)) (γ : Fin m → ℤ)
    (hγ : StrictMono γ) (hpos : 0 < ∏ i, ∏ j ∈ Ioi i, (γ (σ j) - γ (σ i))) :
    Equiv.Perm.sign σ = 1 := by
  have h1 : Matrix.vandermonde (fun k => γ (σ k)) = (Matrix.vandermonde γ).submatrix σ id := by
    ext i j
    simp [Matrix.vandermonde_apply]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_permute, Matrix.det_vandermonde, Matrix.det_vandermonde] at h2
  have hγpos : 0 < ∏ i, ∏ j ∈ Ioi i, (γ j - γ i) :=
    prod_pos fun i _ => prod_pos fun j hj => sub_pos.mpr (hγ (mem_Ioi.mp hj))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · exact h
  · rw [h] at h2
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h2
    linarith

/-- The Vandermonde product of an integer tuple which is increasing away from two
neighbouring places `k₁`, `k₂`, where it takes two consecutive values that the other places
avoid. -/
theorem vandermonde_pos_of_pair (β : Fin m → ℤ) {k₁ k₂ : Fin m} (hk : k₂.val = k₁.val + 1)
    (hpair : β k₂ = β k₁ + 1)
    (hmono : ∀ i j, i < j → i ≠ k₁ → i ≠ k₂ → j ≠ k₁ → j ≠ k₂ → β i < β j)
    (hfree : ∀ i, i ≠ k₁ → i ≠ k₂ → β i ≠ β k₁ ∧ β i ≠ β k₁ + 1) :
    0 < ∏ i, ∏ j ∈ Ioi i, (β j - β i) := by
  have hne : k₁ ≠ k₂ := by
    intro h
    rw [h] at hk
    omega
  have hk12 : k₁ < k₂ := by
    rw [Fin.lt_def]
    omega
  have hprod (x : ℤ) (h0 : x ≠ 0) (h1 : x ≠ 1) : 0 < x * (x - 1) := by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact mul_pos_of_neg_of_neg h (by omega)
    · exact mul_pos h (by omega)
  have hIoi : Ioi k₁ = insert k₂ (Ioi k₂) := by
    ext j
    simp only [mem_Ioi, mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  have hpairpos : 0 < (∏ j ∈ Ioi k₁, (β j - β k₁)) * ∏ j ∈ Ioi k₂, (β j - β k₂) := by
    rw [hIoi, prod_insert (show k₂ ∉ Ioi k₂ by simp), hpair, add_sub_cancel_left, one_mul,
      ← prod_mul_distrib]
    refine prod_pos fun j hj => ?_
    have hj2 : k₂ < j := mem_Ioi.mp hj
    obtain ⟨f1, f2⟩ := hfree j (hk12.trans hj2).ne' hj2.ne'
    have hx := hprod (β j - β k₁) (sub_ne_zero.mpr f1) (fun h => f2 (by omega))
    rw [show β j - (β k₁ + 1) = β j - β k₁ - 1 by ring]
    exact hx
  have hother (i : Fin m) (h1 : i ≠ k₁) (h2 : i ≠ k₂) : 0 < ∏ j ∈ Ioi i, (β j - β i) := by
    by_cases hlt : i < k₁
    · have hk1mem : k₁ ∈ Ioi i := mem_Ioi.mpr hlt
      have hk2mem : k₂ ∈ (Ioi i).erase k₁ :=
        mem_erase.mpr ⟨hne.symm, mem_Ioi.mpr (hlt.trans hk12)⟩
      rw [← mul_prod_erase _ _ hk1mem, ← mul_prod_erase _ _ hk2mem, ← mul_assoc]
      refine mul_pos ?_ (prod_pos fun j hj => ?_)
      · obtain ⟨f1, f2⟩ := hfree i h1 h2
        have hx := hprod (β k₁ + 1 - β i) (fun h => f2 (by omega)) (fun h => f1 (by omega))
        have e : (β k₁ - β i) * (β k₂ - β i) = (β k₁ + 1 - β i) * (β k₁ + 1 - β i - 1) := by
          rw [hpair]
          ring
        rw [e]
        exact hx
      · have hj' := mem_erase.mp hj
        have hj'' := mem_erase.mp hj'.2
        exact sub_pos.mpr (hmono i j (mem_Ioi.mp hj''.2) h1 h2 hj''.1 hj'.1)
    · refine prod_pos fun j hj => ?_
      have hij : i < j := mem_Ioi.mp hj
      have hi2 : k₂ < i := by
        rw [Fin.lt_def] at hlt ⊢
        have := Fin.val_ne_of_ne h1
        have := Fin.val_ne_of_ne h2
        omega
      exact sub_pos.mpr (hmono i j hij h1 h2 ((hk12.trans (hi2.trans hij)).ne')
        ((hi2.trans hij).ne'))
  rw [← mul_prod_erase univ _ (mem_univ k₁),
    ← mul_prod_erase (univ.erase k₁) _ (mem_erase.mpr ⟨hne.symm, mem_univ k₂⟩), ← mul_assoc]
  refine mul_pos hpairpos (prod_pos fun i hi => ?_)
  have hi' := mem_erase.mp hi
  have hi'' := mem_erase.mp hi'.2
  exact hother i hi''.1 hi'.1

end XXZ.Step36
