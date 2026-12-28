import AFODeriv

/-! Pair nearby parameters with the densities at the base point. -/
noncomputable section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Classical Real Topology ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane.Direct

variable {α : ℝ} {J j : ℕ}

def term (α b z : ℝ) (j : ℕ) (u v x : ℝ) :=
  (tot α b z j).fn x * hE α u v j x - (hole α b z j).fn x * lE α u v j x

theorem int_term (h : Complete α J) (b z u v : ℝ) (j : ℕ) :
    Integrable (term α b z j u v) :=
  (mul_bdd_int (tot α b z j).integrable ((half_sP h.pos).bm (hE α u v j))).sub
    (mul_bdd_int (hole α b z j).integrable ((half_sP h.pos).bm (lE α u v j)))

/-- Finite transposition before differentiation. -/
theorem transpose (h : Complete α J) (b z u v : ℝ) :
    Pr α u v = (∑ i ∈ Finset.range J, ∫ x, term α b z (i+1) u v x) - u * enE J α b z := by
  have ht := (eqComp h.isLen b z).linear_prefix' h.isLen.eq_len h.pos h.le_half u v (J-1)
    (by rw [Nat.sub_add_cancel h.one_le])
  rw [Nat.sub_add_cancel h.one_le, ite_eq_right (lt_irrefl _), sub_zero] at ht
  have e (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ J) :
      holes J (TE α b z) (rhoE J α b z) (tauE J α b z) i = (hole α b z i).fn :=
    funext (holes_eq h.isLen b z h1 (by exact_mod_cast h2))
  rw [e 1 le_rfl h.one_le] at ht
  have eq : (∑ i ∈ Finset.range J, ∫ x, term α b z (i+1) u v x) =
      conv (sP α) (hE α u v 1) 0 - ampl α u * conv (sP α) (hole α b z 1).fn 0 := by
    rw [← ht]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold term
    rw [e _ (by omega) (Finset.mem_range.mp hi),
      integral_sub (mul_bdd_int (tot α b z (i+1)).integrable ((half_sP h.pos).bm _))
        (mul_bdd_int (hole α b z (i+1)).integrable ((half_sP h.pos).bm _))]
    rfl
  rw [eq, Pr_eq, enE_eq h.isLen, ampl]
  ring

def response (α b z : ℝ) (j : ℕ) (x : ℝ) :=
    (tot α b z j).fn x * dz α z j (lE α b z j x)

theorem response_int (h : Complete α J) (b z : ℝ) (hj : 1 ≤ j) (hj' : j ≤ J) :
    Integrable (response α b z j) := by
  unfold response
  refine mul_bdd_int (tot α b z j).integrable ⟨?_, _, fun x => (Real.norm_eq_abs _).le.trans (dz_bound α z j _)⟩
  unfold dz
  rcases hj'.eq_or_lt with rfl | hlt
  · simp_rw [fun x => (hasDerivAt_hP_z h.d_last z (lE α b z j x)).deriv]
    unfold thp thm
    fun_prop
  · simp only [hP, ite_eq_right (h.d_pos j hj hlt).ne', deriv_const']
    exact measurable_const

#print axioms transpose
#print axioms response_int
end XXZ.AnnalsGibbs.TBA.Plane.Direct
