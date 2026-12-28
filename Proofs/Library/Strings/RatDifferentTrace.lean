import StringsIX.RatDifferentCharacters

/-! At b=0 the extra-site trace is the finite sum of the
Boltzmann factors for k-(d-1)/2. Evaluate it also at z=0. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}

def trace (z : ℝ) (d : ℕ) := ∑ k ∈ range d, Real.exp (z*(k-((d:ℝ)-1)/2))

theorem trace_sinh (z : ℝ) (d : ℕ) :
    trace z d * Real.sinh (z/2) = Real.sinh (d*(z/2)) := by
  let F := fun k : ℕ => Real.exp (z*(k-(d:ℝ)/2))/2
  have he (k : ℕ) : Real.exp (z*(k-((d:ℝ)-1)/2)) * Real.sinh (z/2) = F (k+1) - F k := by
    unfold F
    push_cast
    rw [Real.sinh_eq,←mul_div_assoc,mul_sub,←Real.exp_add,←Real.exp_add,
      show z*(k-((d:ℝ)-1)/2) + z/2 = z*(k+1-(d:ℝ)/2) by ring,
      show z*(k-((d:ℝ)-1)/2) + -(z/2) = z*(k-(d:ℝ)/2) by ring]
    ring
  rw [trace,Finset.sum_mul,Finset.sum_congr rfl (fun k _ => he k),Finset.sum_range_sub]
  unfold F
  rw [Nat.cast_zero,Real.sinh_eq,
    show z*(d-(d:ℝ)/2) = d*(z/2) by ring,
    show z*(0-(d:ℝ)/2) = -(d*(z/2)) by ring]
  ring

theorem trace_eq (z : ℝ) (d : ℕ) : trace z d = chi (|z|/2) d := by
  have ht : trace z d = chi (z/2) d := by
    by_cases hz : z = 0
    · simp [hz,trace,chi]
    have hd : z/2 ≠ 0 := div_ne_zero hz two_ne_zero
    rw [chi,ite_eq_right hd,eq_div_iff (Real.sinh_ne_zero.mpr hd)]
    exact trace_sinh z d
  rw [ht]
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,neg_div]
  simp [chi,mul_neg,Real.sinh_neg]

#print axioms XXZ.AnnalsGibbs.Distinct.trace_sinh
#print axioms XXZ.AnnalsGibbs.Distinct.trace_eq
end XXZ.AnnalsGibbs.Distinct
end
