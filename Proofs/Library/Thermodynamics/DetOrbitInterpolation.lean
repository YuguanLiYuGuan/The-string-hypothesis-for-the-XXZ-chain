import XXZ.PhaseFourDetOrbitTransfer
import Mathlib.LinearAlgebra.Lagrange

/-! Step 65 orbit §2. Lagrange interpolation with bounded nodes and
a lower bound on the derivative of the nodal polynomial. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
variable {s m N : ℕ} {v : Fin s → ℂ} {P L R G : ℂ[X]}
    {r g : Rows s} {B : ℝ} {z : ℂ}

structure Samples (v : Fin s → ℂ) : Prop where
  inj : Function.Injective v
  size : ∀ i, ‖v i‖ ≤ 11
  lower : ∀ i, 1 ≤ ‖∏ j ∈ univ.erase i, (v i - v j)‖

def interpolationCost (s : ℕ) := (s:ℝ)*12^s

theorem interpolationCost_nonneg (s : ℕ) : 0 ≤ interpolationCost s := by
  unfold interpolationCost
  positivity

theorem Samples.evaluate (h : Samples v) (hp : P.degree < s)
    (he : ∀ i, ‖P.eval (v i)‖ ≤ B) (hz : ‖z‖ = 1) :
    ‖P.eval z‖ ≤ interpolationCost s * B := by
  rw [Lagrange.eq_interpolate (f:=P) (v:=v) (s:=univ) h.inj.injOn (by simpa using hp),
    Lagrange.interpolate_eq_sum,eval_finsetSum]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ : Fin s, B*12^s)
  · refine sum_le_sum fun i _ => ?_
    rw [eval_mul,norm_mul,eval_C,norm_div,eval_prod]
    apply mul_le_mul ((div_le_self (norm_nonneg _) (h.lower i)).trans (he i)) _
      (norm_nonneg _) ((norm_nonneg _).trans (he i))
    rw [norm_prod]
    apply le_trans (b:=∏ _ ∈ (univ : Finset (Fin s)).erase i, (12:ℝ))
    · refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      rw [eval_sub,eval_X,eval_C]
      exact (norm_sub_le _ _).trans (by linarith [h.size j])
    rw [prod_const]
    exact pow_le_pow_right₀ (by norm_num) (by simp)
  simp [interpolationCost]
  exact le_of_eq (by ring)

def localPoly (u : Fin s → ℂ) := ∑ i : Fin s, C (u i) * X^i.val

theorem local_coeff (u : Fin s → ℂ) (i : Fin s) :
    (localPoly u).coeff i.val = u i := by
  rw [localPoly,finsetSum_coeff,sum_eq_single i]
  · simp
  · intro j _ hji
    simp [coeff_X_pow,show i.val ≠ j.val from mt Fin.ext hji.symm]
  simp

theorem Samples.coeff (h : Samples v) (hB : 0 ≤ B) {u : Fin s → ℂ}
    (he : ∀ i, ‖(localPoly u).eval (v i)‖ ≤ B) (j : Fin s) :
    ‖u j‖ ≤ interpolationCost s * B := by
  have hu : (localPoly u).coeff j.val ≠ 0 ∨ u j = 0 := by
    rw [local_coeff]
    exact ne_or_eq _ _
  rcases hu with hu|hu
  · rw [←local_coeff u j]
    have hk := euclidean_le (P:=localPoly u) (mul_nonneg (interpolationCost_nonneg s) hB)
      (fun _ hz => h.evaluate (degree_sum_fin_lt u) he hz)
    have hn := single_le_sum (s:=(localPoly u).support)
      (f:=fun i => ‖(localPoly u).coeff i‖^2) (fun _ _ => sq_nonneg _) (mem_support_iff.mpr hu)
    exact (Real.le_sqrt (norm_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _))).mpr hn |>.trans hk
  rw [hu,norm_zero]
  exact mul_nonneg (interpolationCost_nonneg s) hB

theorem Expanded.local_eval (hr : Expanded L R r m) {u : ℂ} (he : L.eval u = z) :
    (localPoly (fun i => (r i).eval z)).eval u = R.eval u := by
  rw [hr.eq]
  simp only [localPoly,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,eval_comp,he]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem Expanded.row_eval (hr : Expanded L R r m) (h : Samples v)
    (hv : ∀ i, L.eval (v i) = z) (hB : 0 ≤ B) (he : ∀ i, ‖R.eval (v i)‖ ≤ B)
    (i : Fin s) : ‖(r i).eval z‖ ≤ interpolationCost s * B :=
  h.coeff hB (u:=fun j => (r j).eval z)
    (fun j => by rw [hr.local_eval (hv j)];exact he j) i

end XXZ.Step65.Orbits.Annulus
