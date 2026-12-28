import AnnalsGibbs.ClaudeTBASecB

/-!
The weight Z_m = Tr_{N=m} e^{-bA} of a sector, as a sum over the joint eigenvectors with M_i = m.  If Σ_j S_j^*[A,S_j] and the same sum
for the raising operators are bounded by D, then (n-m) e^{-|b|D/(n-m)} Z_m ≤ (m+1) Z_{m+1} and
(m+1) e^{-|b|D/(m+1)} Z_{m+1} ≤ (n-m) Z_m.  For D = Cn the function log Z_m is Lipschitz in m on ηn ≤ m ≤ (1-η)n, with a constant
that does not depend on n (`sec_lip`).  The limit of the free energy in a sector is in ClaudeTBASecD.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real Matrix

namespace XXZ.AnnalsGibbs.TBA.Chain

/-! ### The weight of a sector -/

section Sector
variable {n : ℕ} {A : Matrix (Conf n) (Conf n) ℂ} (B : EigBasis A)

/-- The states with N = m. -/
def sec (m : ℕ) : Finset (Conf n) := Finset.univ.filter fun i => B.M i = m

theorem mem_sec {m : ℕ} {i : Conf n} : i ∈ sec B m ↔ B.M i = m := by unfold sec; simp

/-- Z_{L,m} = Tr_{N=m} e^{-bA} as a sum over eigenvectors. -/
def secZ (b : ℝ) (m : ℕ) : ℝ := wsum b B.E (sec B m)

/-- Tr_{N=m} e^{-bA}: the trace over the configurations with m down spins. -/
def secTr (A : Matrix (Conf n) (Conf n) ℂ) (b : ℝ) (m : ℕ) : ℝ :=
  (∑ σ ∈ Finset.univ.filter fun σ : Conf n => cnt σ = m, (NormedSpace.exp ((-b : ℂ) • A)) σ σ).re

theorem exp_basis (b : ℝ) : NormedSpace.exp ((-b : ℂ) • A) =
    B.U * Matrix.diagonal (fun i => ((Real.exp (-b * B.E i) : ℝ) : ℂ)) * B.Uᴴ := by
  have u2 := unit' B
  have h4 : B.U⁻¹ = B.Uᴴ := Matrix.inv_eq_left_inv B.unit
  have h5 : IsUnit B.U := (Matrix.isUnit_iff_isUnit_det B.U).2 (Matrix.isUnit_det_of_left_inverse B.unit)
  have h3 : (-b : ℂ) • A = B.U * Matrix.diagonal (fun i => ((-b * B.E i : ℝ) : ℂ)) * B.Uᴴ := by
    have h6 : A = B.U * Matrix.diagonal (fun i => ((B.E i : ℝ) : ℂ)) * B.Uᴴ := by
      rw [← B.hE, Matrix.mul_assoc, u2, Matrix.mul_one]
    have h7 : (Matrix.diagonal fun i => ((-b * B.E i : ℝ) : ℂ)) = (-b : ℂ) • Matrix.diagonal fun i => ((B.E i : ℝ) : ℂ) := by
      rw [← Matrix.diagonal_smul]; congr 1; funext i; simp
    rw [h7, Matrix.mul_smul, Matrix.smul_mul, ← h6]
  rw [h3, ← h4, Matrix.exp_conj B.U _ h5, h4, Matrix.exp_diagonal]
  congr 3
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- The components of an eigenvector with N = M_i vanish outside the configurations with M_i down spins. -/
theorem comp_zero {σ i : Conf n} (h : B.U σ i ≠ 0) : cnt σ = B.M i := by
  have h1 := congrFun (congrFun B.hM σ) i
  rw [num_diag, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at h1
  have h2 := mul_left_cancel₀ h h1
  have h3 : ((cnt σ : ℝ) - (n:ℝ)/2) = ((B.M i : ℝ) - (n:ℝ)/2) := by exact_mod_cast h2
  have h4 : (cnt σ : ℝ) = B.M i := by linarith
  exact_mod_cast h4

theorem col_norm (i : Conf n) : ∑ σ, B.U σ i * star (B.U σ i) = 1 := by
  have e := congrFun (congrFun B.unit i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
  rw [← e]
  exact Finset.sum_congr rfl fun σ _ => by rw [Matrix.conjTranspose_apply, mul_comm]

/-- The trace over a sector is the sum over the eigenvectors of the sector. -/
theorem secTr_eq (b : ℝ) (m : ℕ) : secTr A b m = secZ B b m := by
  have h1 : ∑ σ ∈ Finset.univ.filter (fun σ : Conf n => cnt σ = m), (NormedSpace.exp ((-b : ℂ) • A)) σ σ =
      ((secZ B b m : ℝ) : ℂ) := by
    rw [exp_basis B]
    have h2 : ∀ σ : Conf n, (B.U * Matrix.diagonal (fun i => ((Real.exp (-b * B.E i) : ℝ) : ℂ)) * B.Uᴴ) σ σ =
        ∑ i, ((Real.exp (-b * B.E i) : ℝ) : ℂ) * (B.U σ i * star (B.U σ i)) := fun σ => by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]; ring
    rw [Finset.sum_congr rfl fun σ _ => h2 σ, Finset.sum_comm]
    unfold secZ wsum sec
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    by_cases hi : B.M i = m
    · rw [ite_eq_left hi, Finset.sum_subset (Finset.subset_univ _), col_norm, mul_one]
      intro σ _ hσ
      by_contra h
      refine hσ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      rw [comp_zero B (left_ne_zero_of_mul h), hi]
    · rw [ite_eq_right hi, Finset.sum_eq_zero, mul_zero]
      intro σ hσ
      by_contra h
      exact hi ((comp_zero B (left_ne_zero_of_mul h)).symm.trans (Finset.mem_filter.1 hσ).2)
  unfold secTr
  rw [h1, Complex.ofReal_re]

theorem col_sm (i : Conf n) : ∑ k, trans B sm k i = (n:ℝ) - B.M i := by
  rw [trans_col B sm (s := -1) (sum_half _ _ fun j => by rw [sm_adj, sp_mul_sm]; push_cast; rw [neg_one_smul, sub_neg_eq_add])]
  ring

theorem row_sm (k : Conf n) : ∑ i, trans B sm k i = B.M k := by
  rw [trans_row B sm (s := 1) (sum_half _ _ fun j => by rw [sm_adj, sm_mul_sp]; push_cast; rw [one_smul])]
  ring

theorem col_sp (i : Conf n) : ∑ k, trans B sp k i = B.M i := by
  rw [trans_col B sp (s := 1) (sum_half _ _ fun j => by rw [sp_adj, sm_mul_sp]; push_cast; rw [one_smul])]
  ring

theorem row_sp (k : Conf n) : ∑ i, trans B sp k i = (n:ℝ) - B.M k := by
  rw [trans_row B sp (s := -1) (sum_half _ _ fun j => by rw [sp_adj, sp_mul_sm]; push_cast; rw [neg_one_smul, sub_neg_eq_add])]
  ring

theorem M_le (i : Conf n) : B.M i ≤ n := by
  have h1 := col_sm B i
  have h2 : 0 ≤ ∑ k, trans B sm k i := Finset.sum_nonneg fun k _ => trans_nonneg B sm k i
  have h3 : (B.M i : ℝ) ≤ n := by linarith
  exact_mod_cast h3

/-- **From N = m to N = m+1.** -/
theorem sec_up {D : ℝ} (hD : RC D (com sm A)) (b : ℝ) {m : ℕ} (hm : m < n) :
    ((n:ℝ) - m) * Real.exp (-(|b| * D / ((n:ℝ) - m))) * secZ B b m ≤ ((m:ℝ) + 1) * secZ B b (m+1) := by
  have hP : (0:ℝ) < (n:ℝ) - m := sub_pos.2 (by exact_mod_cast hm)
  refine step_bound (trans_nonneg B sm) b hP (fun i hi => ?_) (fun k hk => ?_) (fun k i h => ?_) fun i _ => trans_energy B sm hD i
  · rw [col_sm, (mem_sec B).1 hi]
  · rw [row_sm, (mem_sec B).1 hk]; push_cast; rfl
  · have h1 := trans_ne B sm num_sm h
    rw [mem_sec, mem_sec]
    have h2 : B.M k = B.M i + 1 := by exact_mod_cast h1
    omega

/-- **From N = m+1 to N = m.** -/
theorem sec_down {D : ℝ} (hD : RC D (com sp A)) (b : ℝ) (m : ℕ) :
    ((m:ℝ) + 1) * Real.exp (-(|b| * D / ((m:ℝ) + 1))) * secZ B b (m+1) ≤ ((n:ℝ) - m) * secZ B b m := by
  have hP : (0:ℝ) < (m:ℝ) + 1 := by positivity
  refine step_bound (trans_nonneg B sp) b hP (fun i hi => ?_) (fun k hk => ?_) (fun k i h => ?_) fun i _ => trans_energy B sp hD i
  · rw [col_sp, (mem_sec B).1 hi]; push_cast; rfl
  · rw [row_sp, (mem_sec B).1 hk]
  · have h1 := trans_ne B sp num_sp h
    rw [mem_sec, mem_sec]
    have h2 : (B.M k : ℝ) + 1 = B.M i := by linarith
    have h3 : B.M k + 1 = B.M i := by exact_mod_cast h2
    omega

/-- Every sector 0 ≤ m ≤ n has a positive weight. -/
theorem sec_pos {D : ℝ} (hD : RC D (com sm A)) (hD' : RC D (com sp A)) (b : ℝ) {m : ℕ} (hm : m ≤ n) : 0 < secZ B b m := by
  obtain ⟨i⟩ : Nonempty (Conf n) := inferInstance
  have h0 : 0 < secZ B b (B.M i) := wsum_pos ⟨i, (mem_sec B).2 rfl⟩
  have hn : ∀ m, 0 ≤ secZ B b m := fun m => wsum_nonneg _ _ _
  have up : ∀ d, B.M i + d ≤ n → 0 < secZ B b (B.M i + d) := fun d => by
    induction d with
    | zero => exact fun _ => h0
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := sec_up B hD b (m := B.M i + d) (by omega)
      refine (hn _).lt_of_ne fun h3 => ?_
      rw [← add_assoc] at h3
      rw [← h3, mul_zero] at h2
      have h4 : (0:ℝ) < (n:ℝ) - ((B.M i + d : ℕ) : ℝ) := sub_pos.2 (by exact_mod_cast (show B.M i + d < n by omega))
      exact absurd h2 (not_le.2 (by positivity))
  have down : ∀ d, d ≤ B.M i → 0 < secZ B b (B.M i - d) := fun d => by
    induction d with
    | zero => exact fun _ => h0
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := sec_down B hD' b (B.M i - (d+1))
      rw [show B.M i - (d+1) + 1 = B.M i - d by omega] at h2
      refine (hn _).lt_of_ne fun h3 => ?_
      rw [← h3, mul_zero] at h2
      exact absurd h2 (not_le.2 (by positivity))
  rcases le_total (B.M i) m with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact up d hm
  · have := down (B.M i - m) (by omega)
    rwa [show B.M i - (B.M i - m) = m by omega] at this

/-- One step inside the window ηn ≤ m, m+1 ≤ (1-η)n: |log Z_{m+1} - log Z_m| ≤ |b|C/η - log η if D = Cn. -/
theorem sec_step {C η : ℝ} (hη : 0 < η) (hC : 0 ≤ C) (hD : RC (C * n) (com sm A)) (hD' : RC (C * n) (com sp A)) (b : ℝ) {m : ℕ}
    (h1 : η * n ≤ m) (h2 : ((m + 1 : ℕ) : ℝ) ≤ (1 - η) * n) :
    |Real.log (secZ B b (m+1)) - Real.log (secZ B b m)| ≤ |b| * C / η - Real.log η := by
  push_cast at h2
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hn : (0:ℝ) < n := by
    rcases (Nat.cast_nonneg n : (0:ℝ) ≤ n).lt_or_eq with h | h
    · exact h
    · rw [← h] at h2; linarith
  have hηn : 0 < η * n := by positivity
  have hmn : m < n := by
    have : (m:ℝ) < n := by linarith
    exact_mod_cast this
  have p0 := sec_pos B hD hD' b hmn.le
  have p1 := sec_pos B hD hD' b (show m + 1 ≤ n by omega)
  have u := sec_up B hD b hmn
  have d := sec_down B hD' b m
  have q1 : η * n ≤ (n:ℝ) - m := by linarith
  have q2 : η * n ≤ (m:ℝ) + 1 := by linarith
  have key : ∀ {x y : ℝ} {P Q : ℝ}, 0 < x → 0 < y → η * n ≤ P → Q ≤ n → 0 < Q → P * Real.exp (-(|b| * (C * n) / P)) * x ≤ Q * y →
      Real.log x - Real.log y ≤ |b| * C / η - Real.log η := fun {x y P Q} hx hy hP hQ hQ0 h => by
    have hP0 : 0 < P := hηn.trans_le hP
    have a1 : |b| * (C * n) / P ≤ |b| * C / η := by
      rw [div_le_div_iff₀ hP0 hη]
      have : 0 ≤ |b| * C := by positivity
      nlinarith
    have a2 : η * Real.exp (-(|b| * C / η)) * x ≤ y := by
      have a3 : η * n * Real.exp (-(|b| * C / η)) * x ≤ n * y :=
        calc η * n * Real.exp (-(|b| * C / η)) * x ≤ P * Real.exp (-(|b| * (C * n) / P)) * x :=
              mul_le_mul_of_nonneg_right (mul_le_mul hP (Real.exp_le_exp.2 (neg_le_neg a1)) (Real.exp_pos _).le hP0.le) hx.le
          _ ≤ Q * y := h
          _ ≤ n * y := mul_le_mul_of_nonneg_right hQ hy.le
      have a4 : n * (η * Real.exp (-(|b| * C / η)) * x) ≤ n * y := by linarith
      exact le_of_mul_le_mul_left a4 hn
    have a5 := Real.log_le_log (by positivity) a2
    rw [Real.log_mul (by positivity) hx.ne', Real.log_mul hη.ne' (Real.exp_pos _).ne', Real.log_exp] at a5
    linarith
  rw [abs_le]
  constructor
  · have := key p0 p1 q1 (by have : ((m+1 : ℕ):ℝ) ≤ n := by exact_mod_cast hmn
                             push_cast at this; exact this) (by positivity) u
    linarith
  · exact key p1 p0 q2 (by linarith) (by linarith) d

/-- **log Z_m is Lipschitz in m** on the window ηn ≤ m ≤ (1-η)n. -/
theorem sec_lip {C η : ℝ} (hη : 0 < η) (hC : 0 ≤ C) (hD : RC (C * n) (com sm A)) (hD' : RC (C * n) (com sp A)) (b : ℝ) {m m' : ℕ}
    (h1 : η * n ≤ m) (h2 : (m : ℝ) ≤ (1 - η) * n) (h1' : η * n ≤ m') (h2' : (m' : ℝ) ≤ (1 - η) * n) :
    |Real.log (secZ B b m) - Real.log (secZ B b m')| ≤ (|b| * C / η - Real.log η) * |(m:ℝ) - m'| := by
  have h : ∀ d m : ℕ, η * n ≤ m → ((m + d : ℕ) : ℝ) ≤ (1 - η) * n →
      |Real.log (secZ B b (m+d)) - Real.log (secZ B b m)| ≤ (|b| * C / η - Real.log η) * d := fun d => by
    induction d with
    | zero => intro m _ _; simp
    | succ d ih =>
      intro m a1 a2
      have a3 : ((m + d : ℕ) : ℝ) ≤ (1 - η) * n := le_trans (by push_cast; linarith) a2
      have a4 : η * n ≤ ((m + d : ℕ) : ℝ) := a1.trans (by push_cast; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
      have a5 := sec_step B hη hC hD hD' b (m := m + d) a4 a2
      have a6 := ih m a1 a3
      have a7 := abs_sub_le (Real.log (secZ B b (m+(d+1)))) (Real.log (secZ B b (m+d))) (Real.log (secZ B b m))
      rw [← add_assoc] at a7 ⊢
      push_cast
      linarith
  rcases le_total m m' with e | e
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le e
    rw [abs_sub_comm]
    refine (h d m h1 h2').trans (le_of_eq ?_)
    push_cast
    rw [show (m:ℝ) - (m + d) = -d by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le e
    refine (h d m' h1' h2).trans (le_of_eq ?_)
    push_cast
    rw [show (m':ℝ) + d - m' = d by ring, abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

end Sector

#print axioms secTr_eq
#print axioms sec_up
#print axioms sec_down
#print axioms sec_lip

end XXZ.AnnalsGibbs.TBA.Chain
