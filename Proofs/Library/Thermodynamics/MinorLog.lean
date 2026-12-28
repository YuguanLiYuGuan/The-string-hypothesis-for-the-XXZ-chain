import XXZ.PhaseFourMinorComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Additive form of the finite comparison in Step 70 (12). -/
noncomputable section
open Matrix Real Finset
namespace XXZ.Step70.Volume
variable {m N r : Type} [Fintype m] [Fintype N] [Fintype r]

def penalty (m N r : Type) [Fintype m] [Fintype N] [Fintype r] (d : ℕ)
    (R K z p : ℝ) :=
  log ((Fintype.card r + d).factorial:ℝ) +
    2*(Fintype.card r * log (adjCost m z (Fintype.card N*R*loss N (Fin d) K)) +
      d*log (Fintype.card N*R)) +
    (log ((Fintype.card m).factorial:ℝ) + Fintype.card m*log p)

theorem log_charge (m N r : Type) [Fintype m] [Fintype N] [Fintype r] [Nonempty N]
    (d : ℕ) {R K z p : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hz : 0 ≤ z) (hp : 0 < p) :
    0 < charge m N r d R K z p ∧ log (charge m N r d R K z p) = penalty m N r d R K z p := by
  have h : 0 < adjCost m z (Fintype.card N*R*loss N (Fin d) K) := by
    unfold adjCost loss
    positivity
  unfold charge penalty
  refine ⟨by positivity,?_⟩
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_mul (x:= ((Fintype.card m).factorial:ℝ)) (by positivity) (by positivity),log_pow]
  norm_num

def allowance (N : Type) [Fintype N] (d : ℕ) (R H : ℝ) (u v : m → ℝ) :=
  log ((Fintype.card N).factorial:ℝ) +
  (∑ i, log (v i)) + (∑ i, log (u i)) + 2*d*log (compCost N (R*R) H)

theorem log_bound (N : Type) [Fintype N] (d : ℕ) (u v : m → ℝ)
    {R H : ℝ} (hh : 1 ≤ H) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    log (((Fintype.card N).factorial:ℝ) *
      ((∏ i, v i)*compCost N (R*R) H^d * ((∏ i, u i)*compCost N (R*R) H^d))) =
      allowance N d R H u v := by
  have h' : 0 ≤ H := zero_le_one.trans hh
  have h : 0 < compCost N (R*R) H := by
    unfold compCost
    have := mul_self_nonneg R
    positivity
  have hu' := prod_pos (s:=univ) (fun i _ => hu i)
  have hv' := prod_pos (s:=univ) (fun i _ => hv i)
  unfold allowance
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_prod (fun i _ => (hu i).ne'),log_prod (fun i _ => (hv i).ne'),log_pow]
  ring

end XXZ.Step70.Volume
end

