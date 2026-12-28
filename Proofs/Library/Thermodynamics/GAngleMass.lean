import XXZ.PhaseFourGAngleDensity
import XXZ.PhaseFourGAngleRational

/-! Step 70 §5.1. At a rational tie the ordinary rows stop. The two
terminal rows will be accounted for separately. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace XXZ.Step70.Angles

namespace Pair

variable (p : Pair) {α : ℝ}

def advance (α : ℝ) : Pair :=
  if p.b α < p.a α then p.left else if p.a α < p.b α then p.right else p

def rowLength (α : ℝ) := if p.b α < p.a α then p.u else p.v

def rowDensity (α : ℝ) : ℝ → ℝ :=
  if p.b α < p.a α then stringDensity p.u p.v (p.a α) (p.b α)
  else if p.a α < p.b α then stringDensity p.v p.u (p.b α) (p.a α)
  else 0

def remainder : ℝ := remainingMass p.u p.v

theorem advance_active (hα : p.Active α) : (p.advance α).Active α := by
  unfold advance
  split
  · exact p.active_left hα ‹_›
  split
  · exact p.active_right hα ‹_›
  · exact hα

theorem advance_size (h : p.a α ≠ p.b α) :
    p.u+p.v+1 ≤ (p.advance α).u + (p.advance α).v := by
  have hu := p.hu
  have hv := p.hv
  rcases lt_or_gt_of_ne h with ht | ht
  · simp only [advance,ite_eq_right (not_lt.mpr ht.le),ite_eq_left ht,right]
    omega
  · simp only [advance,ite_eq_left ht,left]
    omega

theorem advance_step (hα : p.Active α) (k : ℕ) :
    p.atStep (k+1) α = (p.advance α).atStep k α := by
  rcases lt_trichotomy (p.a α) (p.b α) with h | h | h
  · rw [advance,ite_eq_right (not_lt.mpr h.le),ite_eq_left h]
    exact (p.step_right h k).eq_of_nhds
  · simp only [advance,h,lt_self_iff_false,ite_false,atStep,term_tie _ _ _ hα.2.1.le]
  · rw [advance,ite_eq_left h]
    exact (p.step_left h k).eq_of_nhds

theorem row_data (hα : p.Active α) :
    Integrable (p.rowDensity α) ∧ (∀ x, 0 ≤ p.rowDensity α x) ∧
      (p.rowLength α:ℝ) * (∫ x, p.rowDensity α x) =
        p.remainder - (p.advance α).remainder := by
  rcases lt_trichotomy (p.a α) (p.b α) with h | h | h
  · have he : p.v*p.a α + p.u*p.b α = 1 := by rw [add_comm,p.invariant]
    simp only [rowDensity,rowLength,advance,ite_eq_right (not_lt.mpr h.le),ite_eq_left h]
    refine ⟨stringDensity_integrable _ _ hα.2.2 hα.1.1 h,
      fun x => (stringDensity_pos p.hv p.hu hα.2.2 hα.1.1 h he x).le,?_⟩
    rw [stringDensity_integral p.hv p.hu hα.2.2 hα.1.1 h he,stringMass_cancel p.hv p.hu]
    exact congrArg₂ (· - ·) (remainingMass_swap _ _) (remainingMass_swap _ _)
  · simp [rowDensity,rowLength,advance,h]
  · simp only [rowDensity,rowLength,advance,ite_eq_left h]
    refine ⟨stringDensity_integrable _ _ hα.1.2 hα.2.1 h,
      fun x => (stringDensity_pos p.hu p.hv hα.1.2 hα.2.1 h (p.invariant α) x).le,?_⟩
    rw [stringDensity_integral p.hu p.hv hα.1.2 hα.2.1 h (p.invariant α)]
    exact stringMass_cancel p.hu p.hv

end Pair

def state (α : ℝ) : ℕ → Pair
  | 0 => Pair.start
  | n+1 => (state α n).advance α

def rowMass (α : ℝ) (n : ℕ) : ℝ :=
  ((state α n).rowLength α:ℝ) * (∫ x, (state α n).rowDensity α x)

variable {α : ℝ}

theorem state_active (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) : (state α n).Active α := by
  induction n with
  | zero => exact Pair.start_active hα
  | succ n ih => exact (state α n).advance_active ih

/-- The same Euclidean state supplies the term of the previously defined G. -/
theorem state_summand (hα : α ∈ Ioo (0:ℝ) 1) (n k : ℕ) :
    (state α n).atStep k α = summand (k+n) α := by
  induction n generalizing k with
  | zero => simp [state]
  | succ n ih =>
    rw [state,← (state α n).advance_step (state_active hα n),ih,
      show k+1+n = k+(n+1) by omega]

theorem rowMass_nonneg (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) : 0 ≤ rowMass α n :=
  mul_nonneg (Nat.cast_nonneg _) (integral_nonneg ((state α n).row_data (state_active hα n)).2.1)

theorem rowMass_cancel (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    rowMass α n = (state α n).remainder - (state α (n+1)).remainder :=
  ((state α n).row_data (state_active hα n)).2.2

theorem mass_used (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, rowMass α i) = 2 - (state α n).remainder := by
  induction n with
  | zero => norm_num [state,Pair.start,Pair.remainder,remainingMass]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,rowMass_cancel hα]
    ring

theorem state_size (hi : Irrational α) (n : ℕ) :
    n+2 ≤ (state α n).u + (state α n).v := by
  induction n with
  | zero => simp [state,Pair.start]
  | succ n ih =>
    have h := (state α n).advance_size ((state α n).no_tie hi)
    rw [state]
    omega

theorem remainder_zero_limit (hi : Irrational α) :
    Tendsto (fun n => (state α n).remainder) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop
    (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop)
  intro n
  exact_mod_cast (show n ≤ (state α n).u + (state α n).v by have := state_size hi n; omega)

theorem mass_total (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) :
    HasSum (rowMass α) 2 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (rowMass_nonneg hα)]
  simp_rw [mass_used hα]
  simpa using (remainder_zero_limit hi).const_sub 2

theorem mass_tail (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (n : ℕ) :
    HasSum (fun k => rowMass α (k+n))
      (4 / (((state α n).u:ℝ)+(state α n).v)) := by
  have h := (hasSum_nat_add_iff' n).mpr (mass_total hα hi)
  rw [mass_used hα,sub_sub_cancel] at h
  exact h

end XXZ.Step70.Angles
