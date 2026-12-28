import AnnalsGibbs.ProductRecovery

/-! Section 3, Lemma 3.1. The diagonal pivot is a product, with
no need for distinct factors. At y=0 the normalized L is unitary for
the positive diagonal weights, even if the last sine vanishes. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Recovery
open Matrix Complex Finset
open scoped ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm
open Step61.Site.Fusion.Spin.MetricForm.Line
set_option maxHeartbeats 750000

variable {M k : ℕ} {η ε v : ℂ} {G : EndSpace M} {ρ : ℕ → ℝ}

def down (η v : ℂ) (G : EndSpace M) :=
  localAction η v G true true - scalar M η v • G

theorem down_entry (η v : ℂ) (G : EndSpace M) (i : Fin (M+1)) :
    down η v G i i =
      -gap M η (i.val+1) * (G (higherIndex i) (higherIndex i) - G i i) := by
  have he : gap M η (M-i.val) = gap M η (i.val+1) := by
    rw [gap,gap,show M+1-(M-i.val)=i.val+1 by omega,
      show M+1-(i.val+1)=M-i.val by omega,mul_comm]
  rw [down,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,action_down,he]
  ring

theorem diagonal_pivot (η v : ℂ) (hk : k ≤ M)
    (hz : ∀ i : Fin (M+1), i.val < k → G i i = 0) :
    ((down η v)^[k] G) 0 0 =
      (∏ j ∈ range k, -gap M η (j+1)) * G ⟨k,by omega⟩ ⟨k,by omega⟩ := by
  induction k generalizing G with
  | zero => simp
  | succ k ih =>
    let i : Fin (M+1) := ⟨k,by omega⟩
    have hh : ∀ j : Fin (M+1), j.val < k → down η v G j j = 0 := by
      intro j hj
      rw [down_entry,hz (higherIndex j) (by simp [higherIndex];omega),
        hz j (by omega),sub_zero,mul_zero]
    rw [Function.iterate_succ_apply,ih (by omega) hh,prod_range_succ]
    have he : higherIndex i=⟨k+1,by omega⟩ := Fin.ext (min_eq_left hk)
    rw [down_entry,he,hz i (by simp [i]),sub_zero,mul_assoc]

theorem pivot_ne (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hk : k ≤ M) :
    (∏ j ∈ range k, -gap M η (j+1)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact neg_ne_zero.mpr (gap_ne hp (by omega) (le_trans (mem_range.mp hj) hk))

/-- The y=0 specialization of the scaled adjoint identity. -/
theorem centre_scale (hb : Balance M η ε ρ) (hm : Mirror M η ε v v) :
    adj (weights M ρ) (L M η (v+η)) * L M η (v+η) =
      (conj (sinh v) * sinh v) • (1 : Matrix (Spin.State M) (Spin.State M) ℂ) := by
  have he := hm (M+1) le_rfl
  rw [Nat.sub_self,show S η v 0=sinh v by simp [S]] at he
  rw [adj_L hb hm,smul_mul_assoc,scalar_eq,smul_smul,Spin.scalar,← mul_assoc,← he]

theorem centre_unitary (hb : Balance M η ε ρ) (hm : Mirror M η ε v v)
    (hv : v.re ≠ 0) :
    let U := (sinh v)⁻¹ • L M η (v+η)
    adj (weights M ρ) U * U = 1 := by
  dsimp only
  have hn : sinh v ≠ 0 := sinh_off hv
  rw [adj_smul,smul_mul_assoc,mul_smul_comm,centre_scale hb hm,smul_smul,smul_smul,
    map_inv₀,mul_assoc,show (conj (sinh v))⁻¹ * ((sinh v)⁻¹ * (conj (sinh v) * sinh v)) = 1 by
      have hc : conj (sinh v) ≠ 0 := by simpa using hn
      field_simp,one_smul]

variable {a x : ℝ} {b : Bool}

/-- The recursion for Line.density needs positivity only for interior
indices. Here the same calculation as in Line.balance avoids any
regularity assumption on the final sine. -/
theorem interior_balance
    (hp : ∀ j : ℕ, j < M →
      0 < parity b * Real.sin ((j+1:ℝ)*a) * Real.sin ((M-j:ℕ)*a)) :
    Balance M (anisotropy a) (parity b) (density M b a) := by
  have hn (j : ℕ) (hj : j < M) : Real.sin ((j+1:ℝ)*a) ≠ 0 := by
    intro he
    have hh := hp j hj
    simp [he] at hh
  constructor
  · intro k hk
    induction k with
    | zero => exact one_pos
    | succ j ih =>
      rw [density]
      exact mul_pos (ih (by omega))
        (div_pos (hp j (by omega)) (sq_pos_of_ne_zero (hn j (by omega))))
  · intro k hk
    have he := hn k hk
    have hh : density M b a (k+1) * Real.sin ((k+1:ℝ)*a) =
        parity b * density M b a k * Real.sin ((M-k:ℕ)*a) := by
      rw [density]
      field_simp
    rw [p_value,p_value,←mul_assoc,←mul_assoc,Nat.cast_add,Nat.cast_one]
    exact congrArg (· * I) (by exact_mod_cast hh)
  · cases b <;> simp [parity]
  · simp
  · simp [anisotropy]

theorem actual_centre_unitary
    (hp : ∀ j : ℕ, j < M →
      0 < parity b * Real.sin ((j+1:ℝ)*a) * Real.sin ((M-j:ℕ)*a)) (hx : x ≠ 0) :
    let u := point M b a x 0
    let U := (sinh u)⁻¹ • L M (anisotropy a) (u + anisotropy a)
    adj (weights M (density M b a)) U * U = 1 := by
  have hm := mirror M b a x 0
  rw [neg_zero] at hm
  exact centre_unitary (interior_balance hp) hm (by rw [point_re];exact div_ne_zero hx two_ne_zero)

#print axioms interior_balance
#print axioms actual_centre_unitary
#print axioms down_entry
#print axioms diagonal_pivot
#print axioms pivot_ne
#print axioms centre_scale
#print axioms centre_unitary
end XXZ.AnnalsGibbs.Product.Recovery
end
