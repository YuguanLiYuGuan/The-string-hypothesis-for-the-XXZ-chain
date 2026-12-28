import StringsIX.SelectLog

/-! A root of the open polynomial is a value of φ(u)^2. The identity
in w below gives both lifted factors even at a branch point. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

def plane (w : ℂ) := w/2
def hyperbolic (w : ℂ) := sinh (w/2)
def circular (w : ℂ) := sin (w/2)

/-- Identities used when lifting every root twice. -/
structure Lifts (F : ℂ → ℂ) : Prop where
  onto : ∀ x, ∃ u, F u ^ 2 = x
  pair : ∀ w u, F w ^ 2 - F u ^ 2 = F (w-u) * F (w+u)

theorem plane_lifts : Lifts plane := by
  constructor
  · intro x
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq x zero_lt_two
    exact ⟨2*a,by simpa [plane] using ha⟩
  · intro w u
    unfold plane
    ring

theorem sinh_onto (a : ℂ) : ∃ w, sinh w = a := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (a^2+1) zero_lt_two
  have he : (a+b)*(b-a) = 1 := by linear_combination hb
  have hn : a+b ≠ 0 := left_ne_zero_of_mul_eq_one he
  have hi : (a+b)⁻¹ = b-a := inv_eq_of_mul_eq_one_right he
  refine ⟨log (a+b),?_⟩
  rw [sinh,exp_neg,exp_log hn,hi]
  ring

theorem hyperbolic_lifts : Lifts hyperbolic := by
  constructor
  · intro x
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq x zero_lt_two
    obtain ⟨w,hw⟩ := sinh_onto a
    exact ⟨2*w,by simp [hyperbolic,hw,ha]⟩
  · intro w u
    unfold hyperbolic
    rw [sub_div,add_div,sinh_sub,sinh_add]
    linear_combination sinh (u/2)^2 * (cosh_sq_sub_sinh_sq (w/2)) -
      sinh (w/2)^2 * (cosh_sq_sub_sinh_sq (u/2))

theorem circular_lifts : Lifts circular := by
  constructor
  · intro x
    obtain ⟨u,hu⟩ := hyperbolic_lifts.onto (-x)
    unfold hyperbolic at hu
    refine ⟨u*I,?_⟩
    rw [circular,show u*I/2 = (u/2)*I by ring,sin_mul_I,mul_pow,hu,I_sq,neg_mul_neg,mul_one]
  · intro w u
    unfold circular
    rw [sub_div,add_div,sin_sub,sin_add]
    linear_combination sin (u/2)^2 * (sin_sq_add_cos_sq (w/2)) -
      sin (w/2)^2 * (sin_sq_add_cos_sq (u/2))

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.plane_lifts
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sinh_onto
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.hyperbolic_lifts
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.circular_lifts
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
