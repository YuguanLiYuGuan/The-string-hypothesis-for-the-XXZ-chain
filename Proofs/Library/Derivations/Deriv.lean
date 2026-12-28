import AFWField
import AnnalsGibbs.ClaudeTBAPlaneEq

/-! Propositions 4.9 and 4.10. Extend the computation in AFWField to paths varying both parameters. -/
noncomputable section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Classical Real Topology ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane.Direct

variable {α : ℝ} {J j : ℕ}

def dz (α z : ℝ) (j : ℕ) (t : ℝ) := deriv (fun y => hP α y j t) z

theorem dz_bound (α z : ℝ) (j : ℕ) (t : ℝ) :
    |dz α z j t| ≤ (((row α j).u + (row α j).v : ℕ) : ℝ) / 2 := by
  unfold dz
  by_cases hd : (row α j).d = 0
  · rw [(hasDerivAt_hP_z hd z t).deriv, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (((row α j).u + (row α j).v : ℕ) : ℝ) / 2)]
    refine mul_le_of_le_one_right (by positivity) (abs_le.mpr ?_)
    have hp : 0 < thp α z j t ∧ thp α z j t < 1 := inv_one_add_exp _
    have hm := thm_mem α z j t
    constructor <;> linarith
  · simp only [hP, ite_eq_right hd, deriv_const', abs_zero]
    positivity

set_option maxHeartbeats 650000 in
theorem chain (α : ℝ) (hj : 1 ≤ j) {a f : ℝ → ℝ} {y u v : ℝ}
    (ha : HasDerivAt a v y) (hf : HasDerivAt f u y) :
    HasDerivAt (fun t => hP α (a t) j (f t))
      (qP α (a y) j (f y) * u + dz α (a y) j (f y) * v) y := by
  let F : ℝ × ℝ → ℝ := fun p => hP α p.1 j p.2
  have hd : DifferentiableAt ℝ F ((a y), f y) := by
    unfold F hP Step.gam
    by_cases hh : (row α j).d = 0
    · simp only [ite_eq_left hh]
      apply DifferentiableAt.log
      · fun_prop
      · have := Real.cosh_pos ((((row α j).u + (row α j).v : ℕ) : ℝ) * (a y) / 2)
        positivity
    · simp only [ite_eq_right hh]
      apply DifferentiableAt.log
      · fun_prop
      · positivity
  let L := fderiv ℝ F ((a y), f y)
  have ht : HasDerivAt (fun w => hP α (a y) j w) (L (0,1)) (f y) :=
    hd.hasFDerivAt.comp_hasDerivAt (f y) ((hasDerivAt_const (f y) (a y)).prodMk (hasDerivAt_id (f y)))
  have hz : HasDerivAt (fun w => hP α w j (f y)) (L (1,0)) (a y) :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun w => (w, f y)) (a y) hd.hasFDerivAt
      ((hasDerivAt_id (a y)).prodMk (hasDerivAt_const (a y) (f y))) rfl
  have ht' : HasDerivAt (fun t => hP α (a t) j (f t)) (L (v,u)) y :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun t => (a t, f t)) y hd.hasFDerivAt (ha.prodMk hf) rfl
  refine ht'.congr_deriv ?_
  unfold dz
  rw [show ((v,u) : ℝ × ℝ) = u • ((0,1) : ℝ × ℝ) + v • ((1,0) : ℝ × ℝ) by ext <;> simp,
    map_add, map_smul, map_smul, ht.unique (hasDerivAt_hP α (a y) hj (f y)), hz.deriv,
    smul_eq_mul, smul_eq_mul, mul_comm u, mul_comm v]

theorem rowC1 (h : Complete α J) (hj : 1 ≤ j) (hj' : j ≤ J)
    {B Z : ℝ → ℝ} (hb : ContDiff ℝ 1 B) (hz : ContDiff ℝ 1 Z) :
    ContDiff ℝ 1 (fun t => lE α (B t) (Z t) j) := by
  have hd : ContDiff ℝ 1 (fun t => dev α (B t) (Z t) j) := by
    have he : (fun t => dev α (B t) (Z t) j) =
        fun t => Sys.rowL j (h.toAdm.W (B t, Z t)) :=
      funext fun t => (sol_eq h _ _ hj hj').1
    rw [he]
    exact ((h.toAdm.W_analytic j).contDiff).comp (hb.prodMk hz)
  have hc : ContDiff ℝ 1 (fun t => lP0 α (Z t) j) :=
    (lP0_analytic α hj).contDiff.comp hz
  have e : (fun t => lE α (B t) (Z t) j) =
      fun t => lP0 α (Z t) j • (1 : ℝ →ᵇ ℝ) + BInt.incl (dev α (B t) (Z t) j) := by
    ext t x
    change lP0 _ _ _ + _ = _ * 1 + _
    rw [mul_one]
    rfl
  rw [e]
  exact (hc.smul contDiff_const).add (BInt.incl.contDiff.comp hd)

#print axioms chain
#print axioms rowC1
end XXZ.AnnalsGibbs.TBA.Plane.Direct
