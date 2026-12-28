import XXZ.PhaseThreeGeneratingSlope
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central

/-! Step 61 arithmetic §2. Apply exponential Markov bounds on either
side of the limiting density. In passing to the actual branch counts
we use dₖ ≤ 4^k and 4^n ≤ (2n+1)dₙ. -/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.PhaseThreeCount

variable {n s : ℕ} {t : ℕ → ℕ} {ε c : ℝ}

def branchWeight (t : ℕ → ℕ) (k : ℕ) : ℝ := t k * (k.centralBinom : ℝ)

theorem branchWeight_nonneg (t : ℕ → ℕ) (k : ℕ) : 0 ≤ branchWeight t k := by
  unfold branchWeight
  positivity

private theorem one_tail (hs : 0 < s) (he : 0 < ε) (hc : c = 1 ∨ c = -1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n t, Rows n s t →
      ∀ A : Finset ℕ, A ⊆ range (n/s+1) →
        (∀ k ∈ A, c*((k:ℝ) - (1/(s:ℝ)^2)*n) ≥ ε*n) →
        ∑ k ∈ A, branchWeight t k ≤ (4:ℝ)^n * ρ^n := by
  obtain ⟨τ,γ,ht,hg,hgen⟩ := generating_tilt hs he hc
  let a := 1/(s:ℝ)^2 + c*ε
  refine ⟨exp γ / exp (a*τ), by positivity,
    (div_lt_one (exp_pos _)).mpr (exp_lt_exp.mpr hg), ?_⟩
  intro n t h A ha htail
  rw [div_pow, ← mul_div_assoc, ← mul_pow, le_div_iff₀ (by positivity),sum_mul]
  refine le_trans ?_ (hgen n t h)
  unfold generating
  refine le_trans (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => by positivity))
  intro k hk
  have e := htail k hk
  have het : exp (a*τ)^n ≤ exp τ ^ k := by
    rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]
    unfold a
    rcases hc with rfl|rfl
    · have ht' : 0 ≤ τ := by linarith
      nlinarith [mul_le_mul_of_nonneg_right e ht']
    · have ht' : τ ≤ 0 := by linarith
      nlinarith [mul_le_mul_of_nonpos_right e ht']
  have hd : (k.centralBinom:ℝ) ≤ 4^k := by exact_mod_cast Nat.centralBinom_le_four_pow k
  rw [branchWeight,mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hd het (by positivity) (by positivity)) (by positivity)

def far (n s : ℕ) (ε : ℝ) : Finset ℕ :=
  (range (n/s+1)).filter fun k => ε ≤ |(k:ℝ)/n - 1/(s:ℝ)^2|

theorem exponential_tail (hs : 0 < s) (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n t, Rows n s t → 0 < n →
      (∑ k ∈ far n s ε, branchWeight t k) / (n.centralBinom:ℝ) ≤
        2 * (2 * (n:ℝ) + 1) * ρ^n := by
  obtain ⟨ρ,hr,hr',hu⟩ := one_tail hs he (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1)
  obtain ⟨σ,hsig,hsig',hl⟩ := one_tail hs he (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1)
  refine ⟨max ρ σ,lt_max_of_lt_left hr,max_lt hr' hsig',?_⟩
  intro n t h hn
  have hn' : (0:ℝ) < n := by positivity
  let P (k : ℕ) := 1/(s:ℝ)^2 ≤ k/n
  have hsub : far n s ε ⊆ range (n/s+1) := filter_subset _ _
  have hplus := hu n t h ((far n s ε).filter P) ((filter_subset _ _).trans hsub) (by
    intro k hk
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    have ha := (mem_filter.mp hk).2
    rw [abs_of_nonneg (sub_nonneg.mpr hk'), le_sub_iff_add_le,le_div_iff₀ hn'] at ha
    linarith)
  have hminus := hl n t h ((far n s ε).filter fun k => ¬P k) ((filter_subset _ _).trans hsub) (by
    intro k hk
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    have ha := (mem_filter.mp hk).2
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hk')),neg_sub,
      le_sub_iff_add_le',← le_sub_iff_add_le,div_le_iff₀ hn'] at ha
    linarith)
  have hd : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have hc : (4:ℝ)^n ≤ (2*(n:ℝ)+1)*n.centralBinom := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  rw [div_le_iff₀ hd,← sum_filter_add_sum_filter_not _ P]
  refine (add_le_add hplus hminus).trans ?_
  have h1 := mul_le_mul hc (pow_le_pow_left₀ hr.le (le_max_left ρ σ) n)
    (pow_nonneg hr.le n) (by positivity)
  have h2 := mul_le_mul hc (pow_le_pow_left₀ hsig.le (le_max_right ρ σ) n)
    (pow_nonneg hsig.le n) (by positivity)
  linarith

theorem concentration (hs : 0 < s) (he : 0 < ε) (t : ℕ → ℕ → ℕ)
    (ht : ∀ᶠ n in atTop, Rows n s (t n)) :
    Tendsto (fun n : ℕ => (∑ k ∈ far n s ε, branchWeight (t n) k) /
      (n.centralBinom:ℝ)) atTop (𝓝 0) := by
  obtain ⟨ρ,hr,hr',h⟩ := exponential_tail hs he
  have lim := ((tendsto_self_mul_const_pow_of_lt_one hr.le hr').const_mul 4).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (sum_nonneg fun k _ => branchWeight_nonneg _ _) (by positivity)) ?_ lim
  filter_upwards [ht,eventually_gt_atTop (0:ℕ)] with n hn hn'
  exact (h n (t n) hn hn').trans_eq (by ring)

end XXZ.PhaseThreeCount
