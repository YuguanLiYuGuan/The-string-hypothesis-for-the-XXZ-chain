import XXZ.PhaseThreeParameterChoose

/-! Step 61 §6. The determinant inequality of PhaseThreeWedgeBound,
retaining twice the logarithm of the same minor at every conjugate. -/
noncomputable section
open Matrix Polynomial Finset Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Uniform
open Step22 Step33 Step34 Step36 Step37 Arithmetic
variable {n : ℕ}

open Real

theorem orthogonal_entry (U : Mat n) (hU : Uᵀ * U = 1) (s j : Word n) : |U s j| ≤ 1 := by
  have h : ∑ t, (U t j) ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using
      congrArg (fun M : Mat n => M j j) hU
  apply abs_le_of_sq_le_sq _ zero_le_one
  rw [one_pow, ← h]
  exact single_le_sum (f := fun t => (U t j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ s)

theorem normObs (U : Mat n) (hU : Uᵀ * U = 1) (f : Word n → Word n)
    (z : Word n → Word n → ℤ) (i j : Word n) :
    |observation U f z i j| ≤ |(Uᵀ *ᵥ realVector (z i)) j| := by
  change |U (f i) j * (Uᵀ *ᵥ realVector (z i)) j| ≤ _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (orthogonal_entry U hU _ _)

theorem bound_det (U : Mat n) (hU : Uᵀ * U = 1) (f : Word n → Word n)
    (z : Word n → Word n → ℤ) (hs : ∀ i, SmallRow (z i)) (G H : Finset (Word n))
    (hp : ∀ i ∈ G, ∀ j ∈ H, |(Uᵀ *ᵥ realVector (z i)) j| ≤ exp (-γ * n ^ 2 + 4 * n)) :
    |(observation U f z).det| ≤ exp (6 * n * dimR n -
      γ * n ^ 2 * ((H.card : ℝ) - Gᶜ.card)) := by
  have hc : Fintype.card (Word n) = n.centralBinom := sector_card _ _
  have hd := hc.le.trans (Nat.centralBinom_le_four_pow n)
  have hn : (Fintype.card (Word n) : ℝ) ≤ exp (2 * n) := by
    refine (show (Fintype.card (Word n) : ℝ) ≤ 4 ^ n by exact_mod_cast hd).trans ?_
    rw [← Real.log_le_iff_le_exp (by positivity), log_pow, log_four_eq, mul_comm (2 : ℝ) (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (Nat.cast_nonneg _)
  rw [show dimR n = (Fintype.card (Word n):ℝ) by rw [hc]; rfl]
  refine determinant_le _ G H hd ?_ (fun i hi j hj =>
    (normObs U hU f z i j).trans (hp i hi j hj))
  intro i j
  refine (normObs U hU f z i j).trans ?_
  calc
    _ ≤ ∑ t, |U t j * realVector (z i) t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Word n, (1 : ℝ) := by
      refine sum_le_sum fun t _ => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (orthogonal_entry U hU _ _)).trans (hs _ _)
    _ ≤ exp (4*n) := by
      simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact hn.trans (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))

def gain (x : ℝ) := if 1 ≤ |x| then 2*γ else 0

theorem Choice.select_high {a : OrderBasis n} {y : ℝ} (c : Choice a y)
    (hn : 2 ≤ n) (x : ℝ) (U : Mat n) (E : Word n → ℝ) (hU : Uᵀ*U = 1)
    (hE : ∀ j, (hopping n + (x/2) • W n) *ᵥ Uᵀ j = E j • Uᵀ j) :
    ∃ H : Finset (Word n),
      (2*γ * n^2 * ((H.card:ℝ)-c.Gᶜ.card) ≥
        gain x * dimR n * n^2 - 2*γ * n^2 * (c.Gᶜ.card:ℝ) - 2250000*γ*n*dimR n) ∧
      ∀ i ∈ c.G, ∀ j ∈ H, |(Uᵀ *ᵥ realVector (c.z i)) j| ≤ exp (-γ * n ^ 2 + 4 * n) := by
  by_cases h : 1 ≤ |x|
  · obtain ⟨H,hh,h₁⟩ := high_columns hn x h U E hU hE
    refine ⟨H,?_,fun i hi => h₁ _ (c.good i hi)⟩
    have hc : (H.card:ℝ) + Hᶜ.card = dimR n := by
      rw [←Nat.cast_add,card_add_card_compl,show Fintype.card (Word n) = n.centralBinom from sector_card _ _]
      rfl
    rw [gain,ite_eq_left h]
    have hγ := γ_pos
    linarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 2*γ*n by positivity),
      congrArg (fun t => 2*γ*n^2*t) hc]
  refine ⟨∅,?_,by simp⟩
  have hγ := γ_pos
  have hd : 0 ≤ dimR n := by unfold dimR; positivity
  simp only [gain,ite_eq_right h,card_empty,Nat.cast_zero,zero_mul]
  linarith only [show (0:ℝ) ≤ 2250000*γ*n*dimR n by positivity]

end XXZ.Step61.Fixed.Uniform

