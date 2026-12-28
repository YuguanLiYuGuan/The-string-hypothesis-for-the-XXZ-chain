import StringsIX.ThermoAffinity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! Lower estimates on a block event by testing against one tilted law.
All constants are independent of the block size. -/
noncomputable section
namespace XXZ.StringsIX.Thermo
open Finset Real
variable {ι : Type*} [Fintype ι] {p q : ι → ℝ} {A : Finset ι} {c ε : ℝ}
set_option maxHeartbeats 800000

theorem event_upper (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hc : 0 ≤ c) (h : ∀ i ∈ A, q i ≤ p i * c) : event q A ≤ c := by
  calc
    _ ≤ ∑ i ∈ A, p i * c := sum_le_sum h
    _ ≤ ∑ i, p i * c :=
      sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ => mul_nonneg (hp i) hc)
    _ = _ := by rw [←sum_mul,ht,one_mul]

theorem event_lower (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hc : 0 < c) (h : ∀ i ∈ A, q i ≤ p i * c)
    (h' : ∀ i ∉ A, q i ≤ p i * (1/2)) :
    (1/2)/c ≤ event p A := by
  classical
  have he : event q Aᶜ ≤ 1/2 :=
    event_upper hp ht (by norm_num) (fun i hi => h' i (mem_compl.mp hi))
  have hh : event q A + event q Aᶜ = 1 := (sum_add_sum_compl A _).trans hq
  have ha : event q A ≤ event p A * c := by
    unfold event
    rw [sum_mul]
    exact sum_le_sum h
  exact (div_le_iff₀ hc).mpr (by linarith)

theorem exists_cost {x y : ℝ} (h : x < y) (c : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ exp (2*c-K*(y-x)) ≤ ε := by
  let K := max 1 ((2*c-log ε)/(y-x))
  refine ⟨K,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  apply (Real.log_le_log_iff (Real.exp_pos _) he).mp
  rw [Real.log_exp]
  have hk := (div_le_iff₀ (sub_pos.mpr h)).mp
    (show (2*c-log ε)/(y-x) ≤ K from le_max_right ..)
  linarith

theorem constants {a x d : ℝ} (ha : a < x) (hd : x < d) (B C : ℝ) (hc : 0 < C) :
    ∃ K T r : ℝ, 0 < K ∧ 0 < T ∧ 0 < r ∧ r ≤ 1 ∧
      exp (2*B-K*(x-a)) ≤ 1/2 ∧ C^3*r ≤ (1/2)/exp (2*B+K*(a+1/2)) ∧
      C^3 * exp (2*B-T*(d-x)) ≤ r/4 := by
  obtain ⟨K,hk,he⟩ := exists_cost ha B (by norm_num : (0:ℝ)<1/2)
  let r := min 1 ((1/2)/exp (2*B+K*(a+1/2))/C^3)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨T,ht,he'⟩ := exists_cost hd B (by positivity : 0 < (r/4)/C^3)
  refine ⟨K,T,r,hk,ht,hr,min_le_left ..,he,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp he'

#print axioms event_lower
#print axioms constants
end XXZ.StringsIX.Thermo
end
