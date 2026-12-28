import Mathlib
import XXZ.Step37Defs

/-! Step 37. The one-particle matrix of the double row at the free point.

At the free point `c² = 1 + t²` the matrix `V1 t c = G1 t c * (G1 t c)ᵀ` maps a sine wave
`r ↦ sin (r θ)` with `sin ((L+1) θ) = 0` to `mu t (2 cos θ)` times itself plus a multiple of the
fixed vector `r ↦ V1 t c r 0 + δ_{r,0}` (`V1_sine`, `V1_wave`).

Method. With `ρ = sOf t * 2 cos θ` and `α = (t/c) sin θ` put `ξ₋ = (1-ρ) φ - α e₀` and
`ξ₊ = (1+ρ) φ + α e₀`. Applying the gates one after another to `ξ₋` gives the explicit vectors
`op_psi`; the last one does not change under `t ↦ -t`, which exchanges `ξ₋` and `ξ₊`; and
`G1 t c * (G1 (-t) c)ᵀ = 1`. Hence `V1 t c *ᵥ ξ₋ = ξ₊`. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

/-! ### Gates over a commutative ring -/

section general
variable {R : Type*} [CommRing R] {L : ℕ}

/-- The one-particle gate is symmetric. -/
theorem op_C1_transpose (b c : R) (j : Fin L) : (C1 b c j).transpose = C1 b c j := by
  ext r r'
  simp only [C1, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : r = r'
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    exact if_congr (by tauto) rfl rfl

/-- The gate on the left site of its bond. -/
theorem op_C1_mulVec_castSucc (b c : R) (j : Fin L) (v : Fin (L+1) → R) :
    (C1 b c j).mulVec v j.castSucc = c * v j.castSucc + b * v j.succ := by
  have hne : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ (i := j)).ne
  simp only [Matrix.mulVec, dotProduct, C1, Matrix.of_apply]
  rw [Fintype.sum_eq_add j.castSucc j.succ hne]
  · simp [hne]
  · rintro x ⟨hx1, hx2⟩
    simp [Ne.symm hx1, hx2, hx1, hne]

/-- The gate on the right site of its bond. -/
theorem op_C1_mulVec_succ (b c : R) (j : Fin L) (v : Fin (L+1) → R) :
    (C1 b c j).mulVec v j.succ = b * v j.castSucc + c * v j.succ := by
  have hne : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ (i := j)).ne
  simp only [Matrix.mulVec, dotProduct, C1, Matrix.of_apply]
  rw [Fintype.sum_eq_add j.castSucc j.succ hne]
  · simp [hne, Ne.symm hne]
  · rintro x ⟨hx1, hx2⟩
    simp [Ne.symm hx2, hx1, hx2, Ne.symm hne]

/-- The gate away from its bond. -/
theorem op_C1_mulVec_of_ne (b c : R) (j : Fin L) (v : Fin (L+1) → R) (r : Fin (L+1))
    (h1 : r ≠ j.castSucc) (h2 : r ≠ j.succ) : (C1 b c j).mulVec v r = v r := by
  simp only [Matrix.mulVec, dotProduct, C1, Matrix.of_apply]
  rw [Fintype.sum_eq_single r]
  · simp [h1, h2]
  · intro x hx
    simp [Ne.symm hx, h1, h2]

/-- At the free point the gate with `-t` inverts the gate with `t`. -/
theorem op_C1_mul_neg (t c : R) (hc : c * c = 1 + t * t) (j : Fin L) :
    C1 t c j * C1 (-t) c j = 1 := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  funext r
  by_cases h1 : r = j.castSucc
  · rw [h1, op_C1_mulVec_castSucc, op_C1_mulVec_castSucc, op_C1_mulVec_succ]
    linear_combination (v j.castSucc) * hc
  · by_cases h2 : r = j.succ
    · rw [h2, op_C1_mulVec_succ, op_C1_mulVec_castSucc, op_C1_mulVec_succ]
      linear_combination (v j.succ) * hc
    · rw [op_C1_mulVec_of_ne _ _ _ _ _ h1 h2, op_C1_mulVec_of_ne _ _ _ _ _ h1 h2]

/-- The product of the first `m` gates. -/
def op_part (b c : R) (m : ℕ) (h : m ≤ L) : Matrix (Fin (L+1)) (Fin (L+1)) R :=
  (List.ofFn fun i : Fin m => C1 b c (Fin.castLE h i)).prod

theorem op_part_zero (b c : R) (h : 0 ≤ L) : op_part b c 0 h = 1 := by
  simp [op_part]

theorem op_part_succ (b c : R) (m : ℕ) (h : m + 1 ≤ L) :
    op_part b c (m + 1) h = op_part b c m (Nat.le_of_succ_le h) * C1 b c ⟨m, h⟩ := by
  unfold op_part
  rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
  rfl

theorem op_part_self (b c : R) : op_part (L := L) b c L le_rfl = G1 b c := rfl

theorem op_part_mul_transpose (t c : R) (hc : c * c = 1 + t * t) (m : ℕ) (h : m ≤ L) :
    op_part t c m h * (op_part (-t) c m h).transpose = 1 := by
  induction m with
  | zero => rw [op_part_zero, op_part_zero, Matrix.transpose_one, Matrix.one_mul]
  | succ m ih =>
    rw [op_part_succ, op_part_succ, Matrix.transpose_mul, op_C1_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (C1 t c _), op_C1_mul_neg t c hc, Matrix.one_mul, ih]

/-- At the free point the transposed row with `-t` inverts the row with `t`. -/
theorem op_G1_mul_transpose (t c : R) (hc : c * c = 1 + t * t) :
    G1 (L := L) t c * (G1 (L := L) (-t) c).transpose = 1 :=
  op_part_mul_transpose t c hc L le_rfl

end general

theorem V1_transpose {R : Type*} [CommRing R] {L : ℕ} (b c : R) :
    (V1 (L := L) b c).transpose = V1 b c := by
  unfold V1
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

theorem V1_zero_zero_nonneg {L : ℕ} (t c : ℝ) : 0 ≤ V1 (L := L) t c 0 0 := by
  unfold V1
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Matrix.transpose_apply]
  exact mul_self_nonneg _

/-! ### The vectors after `k` gates -/

section real
variable {L : ℕ}

/-- The vector obtained from `ξ₋` after the first `k` gates. Here `S r` stands for
`sin (r θ)` and `ρ` for `sOf t * 2 cos θ`. -/
def op_psi (t c ρ : ℝ) (S : ℕ → ℝ) (k : ℕ) (r : Fin (L+1)) : ℝ :=
  if r.val < k then S r.val - t * ρ * S (r.val + 1)
  else if r.val = k then c⁻¹ * (S k - t * S (k + 1))
  else (1 - ρ) * S r.val

theorem op_psi_lt (t c ρ : ℝ) (S : ℕ → ℝ) (k : ℕ) (r : Fin (L+1)) (m : ℕ) (hm : r.val = m)
    (h : m < k) : op_psi t c ρ S k r = S m - t * ρ * S (m + 1) := by
  subst hm
  exact ite_eq_left h

theorem op_psi_eq (t c ρ : ℝ) (S : ℕ → ℝ) (k : ℕ) (r : Fin (L+1)) (hm : r.val = k) :
    op_psi t c ρ S k r = c⁻¹ * (S k - t * S (k + 1)) := by
  unfold op_psi
  rw [ite_eq_right (by omega), ite_eq_left hm]

theorem op_psi_gt (t c ρ : ℝ) (S : ℕ → ℝ) (k : ℕ) (r : Fin (L+1)) (m : ℕ) (hm : r.val = m)
    (h : k < m) : op_psi t c ρ S k r = (1 - ρ) * S m := by
  subst hm
  unfold op_psi
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- One gate maps the `k`-th vector to the next one. -/
theorem op_psi_step (t c ρ y : ℝ) (S : ℕ → ℝ) (hc : c * c = 1 + t * t)
    (hρ : c * c * ρ = t * y) (hS : ∀ m, S (m + 2) = y * S (m + 1) - S m) (j : Fin L) :
    (C1 t c j).mulVec (op_psi (L := L) t c ρ S j.val) = op_psi t c ρ S (j.val + 1) := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h] at hc
    nlinarith [mul_self_nonneg t]
  have hci : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
  have h2 : S (j.val + 1 + 1) = y * S (j.val + 1) - S j.val := hS j.val
  funext r
  by_cases h1 : r = j.castSucc
  · rw [h1, op_C1_mulVec_castSucc, op_psi_eq t c ρ S j.val j.castSucc rfl,
      op_psi_gt t c ρ S j.val j.succ (j.val + 1) rfl (Nat.lt_succ_self _),
      op_psi_lt t c ρ S (j.val + 1) j.castSucc j.val rfl (Nat.lt_succ_self _)]
    linear_combination (S j.val - t * S (j.val + 1)) * hci
  · by_cases h3 : r = j.succ
    · rw [h3, op_C1_mulVec_succ, op_psi_eq t c ρ S j.val j.castSucc rfl,
        op_psi_gt t c ρ S j.val j.succ (j.val + 1) rfl (Nat.lt_succ_self _),
        op_psi_eq t c ρ S (j.val + 1) j.succ rfl]
      linear_combination (-(c * (1 - ρ) * S (j.val + 1))) * hci + (S (j.val + 1) * c⁻¹) * hc
        - (S (j.val + 1) * c⁻¹) * hρ + (c⁻¹ * t) * h2
    · have hr1 : r.val ≠ j.val := fun h => h1 (Fin.ext h)
      have hr2 : r.val ≠ j.val + 1 := fun h => h3 (Fin.ext h)
      rw [op_C1_mulVec_of_ne _ _ _ _ _ h1 h3]
      rcases Nat.lt_or_ge r.val j.val with h | h
      · rw [op_psi_lt t c ρ S j.val r r.val rfl h,
          op_psi_lt t c ρ S (j.val + 1) r r.val rfl (by omega)]
      · rw [op_psi_gt t c ρ S j.val r r.val rfl (by omega),
          op_psi_gt t c ρ S (j.val + 1) r r.val rfl (by omega)]

/-- The transposed product of the first `k` gates maps `ξ₋` to the `k`-th vector. -/
theorem op_part_transpose_mulVec (t c ρ y : ℝ) (S : ℕ → ℝ) (hc : c * c = 1 + t * t)
    (hρ : c * c * ρ = t * y) (hS : ∀ m, S (m + 2) = y * S (m + 1) - S m) (k : ℕ) (h : k ≤ L) :
    (op_part t c k h).transpose.mulVec (op_psi (L := L) t c ρ S 0) = op_psi t c ρ S k := by
  induction k with
  | zero => rw [op_part_zero, Matrix.transpose_one, Matrix.one_mulVec]
  | succ k ih =>
    rw [op_part_succ, Matrix.transpose_mul, op_C1_transpose, ← Matrix.mulVec_mulVec, ih]
    exact op_psi_step t c ρ y S hc hρ hS ⟨k, h⟩

/-- The initial vector is `ξ₋ = (1-ρ) φ - α e₀`, `α = (t/c) S 1`. -/
theorem op_psi_zero (t c ρ : ℝ) (S : ℕ → ℝ) (hS0 : S 0 = 0) :
    op_psi (L := L) t c ρ S 0
      = fun r => (1 - ρ) * S r.val - t / c * S 1 * (if r = 0 then 1 else 0) := by
  funext r
  by_cases h : r = 0
  · subst h
    have e : op_psi (L := L) t c ρ S 0 0 = c⁻¹ * (S 0 - t * S (0 + 1)) :=
      op_psi_eq t c ρ S 0 0 rfl
    rw [e, ite_eq_left rfl]
    show c⁻¹ * (S 0 - t * S 1) = (1 - ρ) * S 0 - t / c * S 1 * 1
    rw [hS0]
    ring
  · have hr : 0 < r.val := Nat.pos_of_ne_zero fun h0 => h (Fin.ext h0)
    rw [op_psi_gt t c ρ S 0 r r.val rfl hr, ite_eq_right h]
    ring

/-- The last vector does not see the sign of `t`. -/
theorem op_psi_last_neg (t c ρ : ℝ) (S : ℕ → ℝ) (hSL : S (L + 1) = 0) :
    op_psi (L := L) (-t) c (-ρ) S L = op_psi t c ρ S L := by
  funext r
  rcases Nat.lt_or_ge r.val L with h | h
  · rw [op_psi_lt (-t) c (-ρ) S L r r.val rfl h, op_psi_lt t c ρ S L r r.val rfl h]
    ring
  · have hr : r.val = L := by
      have := r.isLt
      omega
    rw [op_psi_eq (-t) c (-ρ) S L r hr, op_psi_eq t c ρ S L r hr, hSL]
    ring

/-- The double row maps `ξ₋` to `ξ₊`. -/
theorem op_V1_mulVec_psi (t c ρ y : ℝ) (S : ℕ → ℝ) (hc : c * c = 1 + t * t)
    (hρ : c * c * ρ = t * y) (hS : ∀ m, S (m + 2) = y * S (m + 1) - S m)
    (hSL : S (L + 1) = 0) :
    (V1 (L := L) t c).mulVec (op_psi t c ρ S 0) = op_psi (-t) c (-ρ) S 0 := by
  have hc' : c * c = 1 + (-t) * (-t) := by
    rw [hc]
    ring
  have hρ' : c * c * (-ρ) = (-t) * y := by linear_combination -hρ
  have e1 : (G1 (L := L) t c).transpose.mulVec (op_psi t c ρ S 0) = op_psi t c ρ S L :=
    op_part_transpose_mulVec t c ρ y S hc hρ hS L le_rfl
  have e2 : (G1 (L := L) (-t) c).transpose.mulVec (op_psi (-t) c (-ρ) S 0)
      = op_psi (-t) c (-ρ) S L :=
    op_part_transpose_mulVec (-t) c (-ρ) y S hc' hρ' hS L le_rfl
  have e3 : G1 (L := L) t c * (G1 (L := L) (-t) c).transpose = 1 := op_G1_mul_transpose t c hc
  unfold V1
  rw [← Matrix.mulVec_mulVec, e1, ← op_psi_last_neg t c ρ S hSL, ← e2, Matrix.mulVec_mulVec, e3,
    Matrix.one_mulVec]

/-- The action of the double row on the wave `r ↦ S r`, before division by `1 - ρ`. -/
theorem op_V1_mulVec_wave (t c ρ y : ℝ) (S : ℕ → ℝ) (hc : c * c = 1 + t * t)
    (hρ : c * c * ρ = t * y) (hS : ∀ m, S (m + 2) = y * S (m + 1) - S m) (hS0 : S 0 = 0)
    (hSL : S (L + 1) = 0) (r : Fin (L+1)) :
    (1 - ρ) * (V1 (L := L) t c).mulVec (fun r : Fin (L+1) => S r.val) r
        - t / c * S 1 * V1 (L := L) t c r 0
      = (1 + ρ) * S r.val + t / c * S 1 * (if r = 0 then 1 else 0) := by
  have key := op_V1_mulVec_psi (L := L) t c ρ y S hc hρ hS hSL
  rw [op_psi_zero t c ρ S hS0, op_psi_zero (-t) c (-ρ) S hS0] at key
  have e : (fun r : Fin (L+1) => (1 - ρ) * S r.val - t / c * S 1 * (if r = 0 then 1 else 0))
      = (1 - ρ) • (fun r : Fin (L+1) => S r.val)
        - (t / c * S 1) • (Pi.single 0 1 : Fin (L+1) → ℝ) := by
    funext r
    simp [Pi.single_apply]
  rw [e, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_single_one]
    at key
  have key_r := congrFun key r
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at key_r
  linear_combination key_r

/-- `sin ((m+2) θ) = 2 cos θ sin ((m+1) θ) - sin (m θ)`. -/
theorem op_sin_rec (θ : ℝ) (m : ℕ) :
    sin (((m + 2 : ℕ) : ℝ) * θ)
      = 2 * cos θ * sin (((m + 1 : ℕ) : ℝ) * θ) - sin ((m : ℝ) * θ) := by
  have h1 : ((m + 2 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by
    push_cast
    ring
  have h2 : (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by
    push_cast
    ring
  rw [h1, h2, sin_add, sin_sub]
  ring

end real

/-! ### The theorems -/

theorem V1_sine (L : ℕ) (t c θ : ℝ) (hc : c * c = 1 + t * t)
    (hθ : sin (((L + 1 : ℕ) : ℝ) * θ) = 0)
    (hρ : 1 - sOf t * (2 * cos θ) ≠ 0) :
    ∃ γ : ℝ, (V1 (L := L) t c).mulVec (fun r : Fin (L+1) => sin ((r.val : ℝ) * θ)) =
      fun r => mu t (2 * cos θ) * sin ((r.val : ℝ) * θ)
        + γ * (V1 (L := L) t c r 0 + if r = 0 then 1 else 0) := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h] at hc
    nlinarith [mul_self_nonneg t]
  have hρ' : c * c * (sOf t * (2 * cos θ)) = t * (2 * cos θ) := by
    unfold sOf
    rw [show 1 + t ^ 2 = c * c by rw [hc]; ring]
    field_simp
  have hS0 : sin (((0 : ℕ) : ℝ) * θ) = 0 := by simp
  refine ⟨t / c * sin (((1 : ℕ) : ℝ) * θ) / (1 - sOf t * (2 * cos θ)), ?_⟩
  funext r
  have kr := op_V1_mulVec_wave (L := L) t c (sOf t * (2 * cos θ)) (2 * cos θ)
    (fun m : ℕ => sin ((m : ℝ) * θ)) hc hρ' (op_sin_rec θ) hS0 hθ r
  have h3 : (V1 (L := L) t c).mulVec (fun r : Fin (L+1) => sin ((r.val : ℝ) * θ)) r
      = ((1 + sOf t * (2 * cos θ)) * sin ((r.val : ℝ) * θ)
          + t / c * sin (((1 : ℕ) : ℝ) * θ) * (V1 (L := L) t c r 0 + if r = 0 then 1 else 0))
        / (1 - sOf t * (2 * cos θ)) :=
    eq_div_of_mul_eq hρ (by linear_combination kr)
  rw [h3]
  unfold mu
  ring

theorem V1_wave (n : ℕ) (t c : ℝ) (hc : c * c = 1 + t * t) (i : ℕ)
    (hρ : 1 - sOf t * (2 * cos (phase (2*n+1) i)) ≠ 0) :
    ∃ γ : ℝ, (V1 (L := 2*n) t c).mulVec (fun r : Fin (2*n+1) => wave (2*n+1) i r.val) =
      fun r => mu t (2 * cos (phase (2*n+1) i)) * wave (2*n+1) i r.val
        + γ * (V1 (L := 2*n) t c r 0 + if r = 0 then 1 else 0) := by
  obtain ⟨γ, hγ⟩ := V1_sine (2*n) t c (phase (2*n+1) i) hc (phase_sin (2*n+1) i (by omega)) hρ
  refine ⟨√(2 / ((2*n+1 : ℕ) : ℝ)) * γ, ?_⟩
  have e : (fun r : Fin (2*n+1) => wave (2*n+1) i r.val)
      = √(2 / ((2*n+1 : ℕ) : ℝ))
        • (fun r : Fin (2*n+1) => sin ((r.val : ℝ) * phase (2*n+1) i)) := by
    funext r
    simp only [wave, Pi.smul_apply, smul_eq_mul]
  rw [e, Matrix.mulVec_smul, hγ]
  funext r
  simp only [Pi.smul_apply, smul_eq_mul, wave]
  ring

end XXZ.Step37
