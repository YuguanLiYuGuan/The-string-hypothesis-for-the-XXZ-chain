import XXZ.PhaseFourDetFixedControl
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Descending elimination in Appendix A of the frozen 93B paper

In the last projection onto the chosen complement, the column removed at
degree p = a + j*m is R times the j-th power of the orbit polynomial.
Its coefficient at i ≤ p is bounded by B^(p-i). Consequently the weight
B^(N-i) keeps the cost of each elimination step at most two.

The coefficient estimate uses Polynomial.coeff_le_of_roots_le and
Nat.choose_le_pow from leanprover-community/mathlib4, Apache-2.0,
revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/

noncomputable section
open Polynomial
namespace XXZ.Paper93B.JK
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart
open Step65.Orbits.Annulus Step65.Orbits.Nodes

variable {N p a m d K : ℕ} {A B S : ℝ} {P R Q : ℂ[X]}

/-- The exponent is the distance from the leading coefficient.
The statement includes p = 0 and makes no assumption of simple roots. -/
theorem coeff_below_leading (hQ : Q.IsMonicOfDegree p) (hp : p ≤ N) (hs : 0 ≤ S)
    (hr : ∀ z, Q.IsRoot z → ‖z‖ ≤ S) (i : ℕ) (hi : i ≤ p) :
    ‖Q.coeff i‖ ≤ (S * (N:ℝ)) ^ (p - i) := by
  have h := Polynomial.coeff_le_of_roots_le (f := RingHom.id ℂ) (B := S) i hQ.monic
    (IsAlgClosed.splits _) (by
      rw [Polynomial.map_id]
      exact fun z hz => hr z ((mem_roots hQ.monic.ne_zero).mp hz))
  rw [Polynomial.map_id, hQ.natDegree_eq, ← Nat.choose_symm hi] at h
  rw [mul_pow]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (Nat.choose_le_pow p (p - i)).trans (Nat.pow_le_pow_left hp _)

/-- The input bound can cover coefficients above N as well. Such
coefficients cannot contribute to any of the eliminated entries. -/
private theorem subtract_column (hQ : Q.natDegree = p)
    (hc : ∀ i, i ≤ p → ‖Q.coeff i‖ ≤ B ^ (p - i))
    (hp : p ≤ N) (hb : 0 ≤ B) (ha : 0 ≤ A)
    (hP : ∀ i, ‖P.coeff i‖ ≤ B ^ (N - i) * A) (i : ℕ) :
    ‖(P - C (P.coeff p) * Q).coeff i‖ ≤ B ^ (N - i) * (2 * A) := by
  have hu : ‖P.coeff p * Q.coeff i‖ ≤ B ^ (N - i) * A := by
    rcases le_or_gt i p with hi | hi
    · rw [norm_mul]
      apply (mul_le_mul (hP p) (hc i hi) (norm_nonneg _) (by positivity)).trans_eq
      rw [mul_right_comm _ A, ← pow_add, show N - p + (p - i) = N - i by omega]
    rw [coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hi), mul_zero, norm_zero]
    positivity
  rw [coeff_sub, coeff_C_mul]
  exact (norm_sub_le _ _).trans ((add_le_add (hP i) hu).trans_eq (by ring))

/-- Descending triangular elimination. Each subtraction doubles the
bound in the given weights, without introducing another full power B^N. -/
theorem reduce_weighted (hb : 0 ≤ B)
    (hc : ∀ j, j < K → a + j*m ≤ N ∧
      (R * (orbitLambda m d)^j).natDegree = a + j*m ∧
      ∀ i, i ≤ a + j*m → ‖(R * (orbitLambda m d)^j).coeff i‖ ≤ B ^ (a + j*m - i))
    (ha : 0 ≤ A) (hP : ∀ i, ‖P.coeff i‖ ≤ B ^ (N - i) * A) (i : ℕ) :
    ‖(Step61.Chart.reduce a m d K R P).coeff i‖ ≤ B ^ (N - i) * (2 ^ K * A) := by
  induction K generalizing P A with
  | zero => simpa only [Step61.Chart.reduce, pow_zero, one_mul] using hP i
  | succ j ih =>
    obtain ⟨hp, hQ, he⟩ := hc j (Nat.lt_succ_self _)
    rw [Step61.Chart.reduce]
    apply (ih (P := dropAt a m d j R P) (A := 2 * A)
      (fun l hl => hc l (Nat.lt_succ_of_lt hl)) (by positivity)
      (subtract_column hQ he hp hb ha hP)).trans_eq
    rw [pow_succ, mul_assoc (2 ^ j)]

/-- Fixed weights for every column of the actual projection. -/
def weight (f : Frame) : ℝ := f.budget * ((2 * f.n : ℕ) : ℝ)

def cost (f : Frame) : ℝ := weight f ^ (2 * f.n) * 2 ^ (2 * f.k)

theorem weight_ge (f : Frame) : 1 ≤ weight f := by
  apply one_le_mul_of_one_le_of_one_le f.budget_ge
  exact_mod_cast (show 1 ≤ 2 * f.n by have := f.positive.trans_le f.hn; omega)

theorem cost_control : Controlled Frame.growth cost := by
  have hw : Controlled Frame.logScale weight := by
    have hn := (Frame.log_scale.const 2 (by norm_num)).mul Frame.log_n
    apply Frame.budget_control.mul
    simpa using hn
  have hpow : Controlled Frame.growth (fun f => weight f ^ (2 * f.n)) := by
    obtain ⟨a, ha, h⟩ := hw
    refine ⟨2 * a, by positivity, fun f =>
      ⟨pow_nonneg (h f).1 _, (pow_le_pow_left₀ (h f).1 (h f).2 _).trans ?_⟩⟩
    rw [← Real.exp_nat_mul, Real.exp_le_exp, Frame.growth]
    push_cast
    have hp := zero_le_one.trans (Frame.log_scale f)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f.le
      (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg ha hp)).trans_eq (by ring)
  have hk : LinearSize Frame.scale (fun f => 2 * f.k) := by
    apply (Frame.n_size.add Frame.n_size).of_le
    intro f
    have h := (Nat.le_mul_of_pos_right f.k f.positive).trans f.base.bound
    omega
  exact hpow.mul (Frame.level (hk.power 2 (by norm_num)))

private theorem column_degree (f : Frame) (j : ℕ) (hj : j < 2 * f.k) :
    f.M₀ + j * f.m ≤ 2 * f.n := by
  have hj' := Nat.mul_le_mul_right f.m hj.le
  rw [Nat.mul_assoc] at hj'
  unfold Frame.M₀
  have := f.base.bound
  omega

private theorem column_bound (f : Frame) (hb : f.bounded) (y : Param f.n f.m f.k 0)
    (hy : ‖y - f.u‖ ≤ 1) (j : ℕ) (hj : j < 2 * f.k) :
    f.M₀ + j * f.m ≤ 2 * f.n ∧
    (Step61.Chart.monic y.1 * (orbitLambda f.m f.d)^j).natDegree = f.M₀ + j * f.m ∧
    ∀ i, i ≤ f.M₀ + j * f.m →
      ‖(Step61.Chart.monic y.1 * (orbitLambda f.m f.d)^j).coeff i‖ ≤
        weight f ^ (f.M₀ + j * f.m - i) := by
  have hs : ∀ i, ‖y.1 i - f.u.1 i‖ ≤ 1 := fun i =>
    (norm_le_pi_norm (y.1 - f.u.1) i).trans ((le_max_left _ _).trans hy)
  have hR := monic_degree y.1
  have horbit := disc f.positive f.d
  have hQ : (Step61.Chart.monic y.1 * (orbitLambda f.m f.d)^j).IsMonicOfDegree
      (f.M₀ + j * f.m) := by
    refine ⟨?_, hR.1.mul (horbit.monic.pow j)⟩
    rw [natDegree_mul hR.1.ne_zero (horbit.monic.pow j).ne_zero, natDegree_pow,
      hR.2, horbit.degree]
    rfl
  have hp := column_degree f j hj
  refine ⟨hp, hQ.natDegree_eq, coeff_below_leading hQ hp (zero_le_one.trans f.budget_ge) ?_⟩
  intro z hz
  rw [IsRoot.def, eval_mul, eval_pow] at hz
  rcases mul_eq_zero.mp hz with he | he
  · exact (le_add_of_nonneg_right zero_le_one).trans (f.near_budget hb hs z he)
  exact (horbit.roots z (eq_zero_of_pow_eq_zero he)).trans f.budget_ge

/-- Coefficient bound for the moving representative used in encodeInput.
The input polynomial can have arbitrary degree. -/
theorem reduce_bound (f : Frame) (hb : f.bounded) (y : Param f.n f.m f.k 0)
    (hy : ‖y - f.u‖ ≤ 1) (P : ℂ[X]) {A : ℝ} (hA : 0 ≤ A)
    (hP : ∀ i : ℕ, ‖P.coeff i‖ ≤ A) (i : ℕ) :
    ‖(Step61.Chart.reduce f.M₀ f.m f.d (2 * f.k) (Step61.Chart.monic y.1) P).coeff i‖ ≤
      cost f * A := by
  have hw := weight_ge f
  have hp (l : ℕ) : ‖P.coeff l‖ ≤ weight f ^ (2 * f.n - l) * A :=
    (hP l).trans (le_mul_of_one_le_left hA (one_le_pow₀ hw))
  apply (reduce_weighted (zero_le_one.trans hw) (column_bound f hb y hy) hA hp i).trans
  rw [cost, mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw (Nat.sub_le _ _)) (by positivity)

end XXZ.Paper93B.JK
end
