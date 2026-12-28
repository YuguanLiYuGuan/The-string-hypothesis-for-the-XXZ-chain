import AnnalsGibbs.ClaudeTBAOdd
import AnnalsGibbs.ClaudeTBAPlaneX

/-! Annals 2ceadfc, 08_easyplane.tex 504. Field differentiation on a finite table. -/
noncomputable section
open MeasureTheory Set BoundedContinuousFunction
open scoped Classical Real

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {J j : ℕ}

/-- The field derivative of each l is bounded and continuous in rapidity. -/
theorem finite_l_field (h : Complete α J) (b z : ℝ) (hj : 1 ≤ j) (hj' : j ≤ J) :
    ∃ D : ℝ →ᵇ ℝ, ∀ x, HasDerivAt (fun y => lE α b y j x) (D x) z := by
  have hd : DifferentiableAt ℝ (fun y => dev α b y j) z := by
    have he : (fun y => dev α b y j) = fun y => Sys.rowL j (h.toAdm.W (b, y)) :=
      funext fun y => (sol_eq h b y hj hj').1
    rw [he]
    exact (h.toAdm.W_analytic j (b,z) (mem_univ _)).differentiableAt.comp z
      ((differentiableAt_const b).prodMk differentiableAt_id)
  have hc := (lP0_analytic α hj z (mem_univ _)).differentiableAt.hasDerivAt
  refine ⟨const ℝ (deriv (fun y => lP0 α y j) z) + (deriv (fun y => dev α b y j) z).fn, ?_⟩
  intro x
  exact hc.add ((ev x).hasFDerivAt.comp_hasDerivAt z hd.hasDerivAt)

/-- Chain rule with the explicit derivative taken at fixed l. -/
theorem hP_field_chain (α z : ℝ) (hj : 1 ≤ j) {f : ℝ → ℝ} {u : ℝ}
    (hf : HasDerivAt f u z) :
    HasDerivAt (fun y => hP α y j (f y))
      (qP α z j (f z) * u + deriv (fun y => hP α y j (f z)) z) z := by
  let F : ℝ × ℝ → ℝ := fun p => hP α p.1 j p.2
  have hd : DifferentiableAt ℝ F (z, f z) := by
    unfold F hP Step.gam
    by_cases hh : (row α j).d = 0
    · simp only [ite_eq_left hh]
      apply DifferentiableAt.log
      · fun_prop
      · have := Real.cosh_pos ((((row α j).u + (row α j).v : ℕ) : ℝ) * z / 2)
        positivity
    · simp only [ite_eq_right hh]
      apply DifferentiableAt.log
      · fun_prop
      · positivity
  let L := fderiv ℝ F (z, f z)
  have ht : HasDerivAt (fun y => hP α z j y) (L (0,1)) (f z) :=
    hd.hasFDerivAt.comp_hasDerivAt (f z) ((hasDerivAt_const (f z) z).prodMk (hasDerivAt_id (f z)))
  have hz : HasDerivAt (fun y => hP α y j (f z)) (L (1,0)) z :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun y => (y, f z)) z hd.hasFDerivAt
      ((hasDerivAt_id z).prodMk (hasDerivAt_const z (f z))) rfl
  have ha : HasDerivAt (fun y => hP α y j (f y)) (L (1,u)) z :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun y => (y, f y)) z hd.hasFDerivAt
      ((hasDerivAt_id z).prodMk hf) rfl
  refine ha.congr_deriv ?_
  rw [show ((1,u) : ℝ × ℝ) = u • ((0,1) : ℝ × ℝ) + (1,0) by ext <;> simp,
    map_add, map_smul, ht.unique (hasDerivAt_hP α z hj (f z)), hz.deriv, smul_eq_mul, mul_comm u]

#print axioms finite_l_field
#print axioms hP_field_chain
end XXZ.AnnalsGibbs.TBA.Plane

