import ReadRLLScale

/-! Reading edition, Appendix A, (A.2). The normalized weights at z = 1, I, 0
are sinh, sin and the identity, respectively. When either spin label is zero
we use the identity intertwiner, as prescribed in the text. -/
noncomputable section
namespace XXZ.Reading.RLL
open Matrix Complex Finset
open scoped Topology Matrix.Norms.Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Exchange Step61.Site.Fusion.Spin.MetricForm
open AnnalsGibbs.Product
open AnnalsGibbs.Q.Generic.ABA.Limit (s s_ne s_analytic s_zero s_I)
set_option maxHeartbeats 1100000
variable {M N : ℕ} {η v w z : ℂ}

variable {φ : ℂ → ℂ}

def R (φ : ℂ → ℂ) (M N : ℕ) (η r : ℂ) : PairMatrix M N :=
  if M = 0 ∨ N = 0 then 1 else entries (fullProduct φ M N η r)

theorem s_one : s 1 = sinh := by
  funext u
  simp [s_ne one_ne_zero]

theorem three_weights (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (M N : ℕ) (η v w : ℂ) :
    Intertwines (fullProduct φ M N η (v-w)) (localL φ M η v) (localL φ N η w) := by
  rcases hφ with rfl|rfl|rfl
  · simpa only [s_one] using all_scales M N η v w 1
  · simpa only [s_I] using all_scales M N η v w I
  · simpa only [s_zero] using all_scales M N η v w 0

theorem restriction (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (hm : M ≠ 0) (hn : N ≠ 0)
    (η r : ℂ) : Restricts (fullProduct φ M N η r) (R φ M N η r) := by
  simpa only [R, ite_eq_right (not_or.mpr ⟨hm,hn⟩), sub_zero] using
    (three_weights hφ M N η r 0).1

theorem localL_spin_zero (h : φ 0 = 0) (η v : ℂ) :
    localL φ 0 η v = φ v • (1 : Local 0) := by
  ext i j
  have hi : depth i = 0 := Nat.eq_zero_of_le_zero (depth_le i)
  simp [localL,hi,h,Matrix.one_apply,mul_ite]

theorem rll (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (M N : ℕ) (η v w : ℂ) :
    liftR (R φ M N η (v-w)) * liftA N (localL φ M η v) * liftB M (localL φ N η w) =
      liftB M (localL φ N η w) * liftA N (localL φ M η v) * liftR (R φ M N η (v-w)) := by
  have h : φ 0 = 0 := by rcases hφ with rfl|rfl|rfl <;> simp
  unfold R
  split
  · rename_i h0
    rw [liftR_one, one_mul, mul_one]
    rcases h0 with rfl|rfl
    · rw [localL_spin_zero h, liftA_scalar, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    · rw [localL_spin_zero h, liftB_scalar, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  · exact (three_weights hφ M N η v w).2

theorem rational (M N : ℕ) (η v w : ℂ) :
    liftR (R id M N η (v-w)) * liftA N (Rational.L M η v) * liftB M (Rational.L N η w) =
      liftB M (Rational.L N η w) * liftA N (Rational.L M η v) * liftR (R id M N η (v-w)) :=
  rll (φ:=id) (Or.inr (Or.inr rfl)) M N η v w

theorem sinh_rll (M N : ℕ) (η v w : ℂ) :
    liftR (R sinh M N η (v-w)) * liftA N (L M η v) * liftB M (L N η w) =
      liftB M (L N η w) * liftA N (L M η v) * liftR (R sinh M N η (v-w)) :=
  rll (φ:=sinh) (Or.inl rfl) M N η v w

theorem sin_rll (M N : ℕ) (η v w : ℂ) :
    liftR (R sin M N η (v-w)) * liftA N (localL sin M η v) * liftB M (localL sin N η w) =
      liftB M (localL sin N η w) * liftA N (localL sin M η v) * liftR (R sin M N η (v-w)) :=
  rll (φ:=sin) (Or.inr (Or.inl rfl)) M N η v w

theorem sinh_matrix (hm : M ≠ 0) (hn : N ≠ 0) (hs : sinh η ≠ 0) (r : ℂ) :
    R sinh M N η r = matrix M N η r := by
  rw [R, ite_eq_right (not_or.mpr ⟨hm,hn⟩)]
  exact entries_eq (restricts M N hs r)

theorem sin_matrix (hm : M ≠ 0) (hn : N ≠ 0) (hs : sin η ≠ 0) (r : ℂ) :
    R sin M N η r = I⁻¹ ^ N • matrix M N (I*η) (I*r) := by
  rw [R, ite_eq_right (not_or.mpr ⟨hm,hn⟩), ← s_I]
  have h : sinh (I*η) ≠ 0 := by
    rw [mul_comm I, sinh_mul_I]
    exact mul_ne_zero hs I_ne_zero
  exact entries_eq (scale_restricts M N I_ne_zero h r)

theorem rational_matrix (M : ℕ) (r : ℂ) :
    R id M M I r = Rational.restricted M 0 r := by
  have h := Rational.restricted_zero M r
  simp only [Rational.large, Rational.scaledL_zero] at h
  have he : entries (fullProduct id M M I r) = Rational.restricted M 0 r := entries_eq h
  rw [← he, R]
  split
  · rename_i h0
    have e : M = 0 := h0.elim id id
    subst M
    symm
    apply entries_eq
    intro F
    change (1 : Whole 0 0) *ᵥ embed F = embed ((1 : PairMatrix 0 0) *ᵥ F)
    rw [one_mulVec, one_mulVec]
  · rfl

theorem rational_diagonal (M : ℕ) (v w : ℂ) :
    liftR (Rational.restricted M 0 (v-w)) * liftA M (Rational.L M I v) * liftB M (Rational.L M I w) =
      liftB M (Rational.L M I w) * liftA M (Rational.L M I v) * liftR (Rational.restricted M 0 (v-w)) := by
  rw [← rational_matrix]
  exact rational M M I v w

#print axioms s_one
#print axioms three_weights
#print axioms restriction
#print axioms localL_spin_zero
#print axioms rll
#print axioms rational
#print axioms sinh_rll
#print axioms sin_rll
#print axioms sinh_matrix
#print axioms sin_matrix
#print axioms rational_matrix
#print axioms rational_diagonal
end XXZ.Reading.RLL
end
