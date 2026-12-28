import XXZ.PhaseFourMinorSelection

/-! Window dependent polynomial rates disappear after dividing by n²,
even for an inverse of size exp(B n log n) on log-squared many rows. -/
noncomputable section
open Matrix Real Finset Filter
open scoped Topology
namespace XXZ.Step70.Volume

def small (B : ℝ) (n : ℕ) :=
  10*B*(log n/n) + 18*B^2*((log n)^3/n)

theorem small_zero (B : ℝ) : Tendsto (small B) atTop (𝓝 0) := by
  have h (k : ℕ) : Tendsto (fun n : ℕ => log (n:ℝ)^k / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  unfold small
  simpa using ((h 1).const_mul (10*B)).add ((h 3).const_mul (18*B^2))

def poly (B : ℝ) (n : ℕ) := exp (B*log n)
def scale (B : ℝ) (n : ℕ) := exp (B*n*log n)
def price (C : ℝ) (n : ℕ) := exp (C*n)

lemma scale_bounds {n : ℕ} {B C : ℝ} (hB : 2 ≤ B)
    (hC : 2 ≤ C) (hCB : C ≤ B) (hn : 2 ≤ (n:ℝ)) (hl : 1 ≤ log n) :
    2*n ≤ price C n ∧ 2*n ≤ poly B n ∧
    price C n ≤ scale B n ∧ poly B n ≤ scale B n := by
  have hm : 0 < (n:ℝ) := by linarith
  have h₁ : 1 ≤ (n:ℝ) := by linarith
  have hr : 0 ≤ B := by linarith
  have hz : 0 ≤ log n := by linarith
  unfold price poly scale
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans (b:=C*n)
    · gcongr
    linarith [add_one_le_exp (C*n)]
  · calc
      _ ≤ (n:ℝ)^2 := by nlinarith
      _ = exp (2 * log n) := by rw [two_mul,exp_add,exp_log hm,sq]
      _ ≤ _ := by gcongr
  · apply exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right hCB hm.le).trans
      (le_mul_of_one_le_right (by positivity) hl)
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hr h₁) hz

variable {m N : Type} [Fintype m] [DecidableEq m] [Fintype N] [DecidableEq N]

/-- The linear-algebra inputs of (12), in the coordinates of §4.1.
B may depend on the fixed window. C may depend on the limiting angle. -/
def Conditions (n b : ℕ) (C B : ℝ) (w : m → ℝ) (J : Matrix N N ℂ)
    (U : Matrix N m ℂ) (V : Matrix m N ℂ) : Prop :=
  Fintype.card N = 2*n ∧ Fintype.card m+2*b = Fintype.card N ∧
  (∀ i, 0 ≤ w i) ∧
  Entry J (price C n * price C n) ∧ Entry (V*J*U) (poly B n * poly B n) ∧
  (∀ i a, ‖V i a‖ ≤ poly B n*price C n*exp (C*n*w i)) ∧
  (∀ a i, ‖U a i‖ ≤ poly B n*price C n*exp (C*n*w i)) ∧
  ∃ (I : Matrix N N ℂ) (S : Matrix m N ℂ) (T : Matrix N m ℂ)
    (r : ℕ) (W : Matrix m (Fin r) ℂ) (Z : Matrix (Fin r) m ℂ) (F : Matrix m m ℂ),
  r ≤ Fintype.card m ∧ (r:ℝ) ≤ B*(log n)^2 ∧
  J*I=1 ∧ S*U=1 ∧ V*T=1 ∧ (V*J*U-W*Z)*F=1 ∧
  Entry I (price C n * price C n) ∧ Entry S (scale B n) ∧ Entry T (scale B n) ∧
  Entry W (poly B n) ∧ Entry Z (poly B n) ∧ Entry F (poly B n)

end XXZ.Step70.Volume
end

