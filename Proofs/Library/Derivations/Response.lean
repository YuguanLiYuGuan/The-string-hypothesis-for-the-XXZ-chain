import AFOTangent
/-! The field and temperature derivatives in 08_easyplane.tex 502–509 and 627. -/
noncomputable section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Classical Real Topology ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane.Direct

variable {α : ℝ} {J j : ℕ}


theorem last_only (h : Complete α J) (b z : ℝ) :
    (∑ i ∈ Finset.range J, ∫ x, response α b z (i+1) x) =
    ∫ x, response α b z J x := by
  rw [Finset.sum_eq_single_of_mem (J-1) (Finset.mem_range.mpr (by have := h.one_le; omega)),
    Nat.sub_add_cancel h.one_le]
  intro i hi hne
  have hi' := Finset.mem_range.mp hi
  simp only [response, dz, hP, ite_eq_right (h.d_pos (i+1) (by omega) (by omega)).ne',
    deriv_const', mul_zero, integral_zero]

theorem pressure_path (h : Complete α J) {B Z : ℝ → ℝ}
    (hb : ContDiff ℝ 1 B) (hz : ContDiff ℝ 1 Z) (a : ℝ) :
    HasDerivAt (fun y => Pr α (B y) (Z y))
      ((∫ x, response α (B a) (Z a) J x) * deriv Z a -
        deriv B a * enE J α (B a) (Z a)) a := by
  have hs : HasDerivAt (fun y => ∑ i ∈ Finset.range J, ∫ x, term α (B a) (Z a) (i+1) (B y) (Z y) x)
      (∑ i ∈ Finset.range J, (∫ x, response α (B a) (Z a) (i+1) x) * deriv Z a) a :=
    HasDerivAt.fun_sum fun i hi => row_integral h (by omega) (Finset.mem_range.mp hi) hb hz a
  rw [← Finset.sum_mul, last_only h] at hs
  exact (hs.sub (((hb.differentiable one_ne_zero a).hasDerivAt).mul_const (enE J α (B a) (Z a)))).congr_of_eventuallyEq
    (Eventually.of_forall fun y => transpose h (B a) (Z a) (B y) (Z y))

theorem field (h : Complete α J) (b z : ℝ) :
    HasDerivAt (fun y => Pr α b y)
      (∫ x, response α b z J x) z := by
  simpa using pressure_path h (B := fun _ => b) (Z := id) contDiff_const contDiff_id z

theorem field_formula (h : Complete α J) (b z : ℝ) :
    HasDerivAt (fun y => Pr α b y) (((row α J).u + (row α J).v) / 2 *
      ∫ x, (tot α b z J).fn x *
        (thp α z J (lE α b z J x) + thm α z J (lE α b z J x) - 1)) z := by
  refine (field h b z).congr_deriv ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [response, dz]
  rw [(hasDerivAt_hP_z h.d_last z _).deriv, Nat.cast_add]
  ring

theorem energy (h : Complete α J) (b z : ℝ) :
    HasDerivAt (fun y => Pr α y z) (-enE J α b z) b := by
  simpa using pressure_path h (B := id) (Z := fun _ => z) contDiff_id contDiff_const b

#print axioms field_formula
#print axioms energy
end XXZ.AnnalsGibbs.TBA.Plane.Direct
