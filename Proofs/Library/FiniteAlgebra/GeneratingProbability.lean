import XXZ.PhaseThreeGeneratingTail
import XXZ.PhaseThreeCountFibre
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Step 61 arithmetic §2, the second assertion of (2).
The random branch has k-law proportional to dₖ tₖ. The error in replacing
log dₖ by k log 4 is uniformly at most log(2n+1). -/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.PhaseThreeCount

variable {s : ℕ} {ε : ℝ}

theorem log_dimension_bound {n k : ℕ} (hk : k ≤ n) :
    |log (k.centralBinom:ℝ) - k*log 4| ≤ log (2*(n:ℝ)+1) := by
  have hd : (0:ℝ) < k.centralBinom := by exact_mod_cast Nat.centralBinom_pos k
  have hu : (k.centralBinom:ℝ) ≤ 4^k := by exact_mod_cast Nat.centralBinom_le_four_pow k
  have hl : (4:ℝ)^k ≤ (2*(k:ℝ)+1)*k.centralBinom := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
  have hi := log_le_log hd hu
  have hj := log_le_log (by positivity) hl
  rw [log_pow] at hi
  rw [log_mul (by positivity) hd.ne',log_pow] at hj
  rw [abs_of_nonpos (sub_nonpos.mpr hi)]
  exact le_trans (b := log (2*(k:ℝ)+1)) (by linarith) (log_le_log (by positivity) (by gcongr))

theorem log_error_limit :
    Tendsto (fun n : ℕ => log (2*(n:ℝ)+1) / n) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ 2*(n:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) n])
      tendsto_natCast_atTop_atTop
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hi).mul
    (((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop).const_add 2)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,id_eq]
  field_simp

def logFar (n s : ℕ) (ε : ℝ) : Finset ℕ :=
  (range (n/s+1)).filter fun k => ε ≤ |log (k.centralBinom:ℝ)/n - log 4/(s:ℝ)^2|

theorem log_concentration (hs : 0 < s) (he : 0 < ε) (t : ℕ → ℕ → ℕ)
    (ht : ∀ᶠ n in atTop, Rows n s (t n)) :
    Tendsto (fun n : ℕ => (∑ k ∈ logFar n s ε, branchWeight (t n) k) /
      (n.centralBinom:ℝ)) atTop (𝓝 0) := by
  have hl : 0 < log 4 := log_pos (by norm_num)
  have hp : 0 < ε/(2*log 4) := by positivity
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (sum_nonneg fun k _ => branchWeight_nonneg _ _) (by positivity))
    ?_ (concentration hs hp t ht)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    log_error_limit.eventually (gt_mem_nhds (half_pos he))] with n hn herr
  have hn' : (0:ℝ) < n := by positivity
  change log (2*(n:ℝ)+1) / n < ε/2 at herr
  refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_
    (fun k _ _ => branchWeight_nonneg _ _)) (by positivity)
  intro k hk
  obtain ⟨hk,hbad⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hk,?_⟩
  have hkn := (Nat.le_of_lt_succ (mem_range.mp hk)).trans (Nat.div_le_self n s)
  have h1 := (div_le_div_of_nonneg_right (log_dimension_bound hkn) hn'.le).trans_lt herr
  have h2 := abs_add_le ((log (k.centralBinom:ℝ) - k*log 4)/n)
    (((k:ℝ)/n - 1/(s:ℝ)^2)*log 4)
  rw [show (log (k.centralBinom:ℝ) - k*log 4)/n + ((k:ℝ)/n - 1/(s:ℝ)^2)*log 4 =
      log (k.centralBinom:ℝ)/n - log 4/(s:ℝ)^2 by ring,
      abs_div, abs_of_pos hn',abs_mul,abs_of_pos hl] at h2
  rw [div_le_iff₀ (by positivity)]
  linarith

namespace Fibres

theorem event_probability {n : ℕ} (D : Fibres n s) (P : ℕ → Prop) [DecidablePred P] :
    ((univ.filter fun b : D.branch 0 => P (D.level b)).card:ℝ) /
        Fintype.card (D.branch 0) =
      (∑ k ∈ range (n/s+1) with P k, branchWeight D.count k) / (n.centralBinom:ℝ) := by
  rw [D.degree 0 (Nat.zero_le _),zero_mul,Nat.sub_zero,Nat.centralBinom_eq_two_mul_choose]
  have h := congrArg (fun i : ℤ => (i:ℝ))
    (D.sum_level (fun k => if P k then 1 else 0))
  congr 1
  simpa [branchWeight,Nat.centralBinom_eq_two_mul_choose, mul_ite, sum_filter] using h

theorem level_probability (hs : 0 < s) (he : 0 < ε) (D : ∀ n, Fibres n s) :
    Tendsto (fun n : ℕ =>
      ((univ.filter fun b : (D n).branch 0 =>
        ε ≤ |((D n).level b : ℝ)/n - 1/(s:ℝ)^2|).card:ℝ) /
        Fintype.card ((D n).branch 0)) atTop (𝓝 0) := by
  apply (concentration hs he (fun n => (D n).count)
    (Eventually.of_forall fun n => (D n).rows)).congr'
  exact Eventually.of_forall fun n =>
    ((D n).event_probability (fun k => ε ≤ |(k:ℝ)/n - 1/(s:ℝ)^2|)).symm

theorem log_dimension_probability (hs : 0 < s) (he : 0 < ε) (D : ∀ n, Fibres n s) :
    Tendsto (fun n : ℕ =>
      ((univ.filter fun b : (D n).branch 0 =>
        ε ≤ |log (((D n).level b).centralBinom:ℝ)/n - log 4/(s:ℝ)^2|).card:ℝ) /
        Fintype.card ((D n).branch 0)) atTop (𝓝 0) := by
  apply (log_concentration hs he (fun n => (D n).count)
    (Eventually.of_forall fun n => (D n).rows)).congr'
  exact Eventually.of_forall fun n =>
    ((D n).event_probability (fun k => ε ≤ |log (k.centralBinom:ℝ)/n - log 4/(s:ℝ)^2|)).symm

end Fibres
end XXZ.PhaseThreeCount
