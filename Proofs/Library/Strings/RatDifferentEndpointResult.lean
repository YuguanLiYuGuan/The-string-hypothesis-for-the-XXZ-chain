import StringsIX.RatDifferentInput
import StringsIX.RatDifferentPole
import StringsIX.RatDifferentSingularity

/-! Compute the singularity of the original quotient. The auxiliary
extension of Z at g = 0 changes no values in the punctured germ. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
open Impurity
variable {W : Q.Weights} {t : ℝ} {P : Source W t}

theorem Shape.density_extend (s : Shape) (P : Source W t) (hw : Separated W 0) (x : ℝ) :
    s.density ((P.extend x).impurity hw) =ᶠ[𝓝[≠] (0:ℂ)] s.density (P.impurity hw) := by
  filter_upwards [(s.regular_often hw.nonzero).filter_mono (nhdsNE_le_codiscrete 0)] with z hz
  have he {i j : ℤ} (hij : i ≤ j) (hi : clean W i z) (hj : clean W j z) :
      ((P.extend x).impurity hw).F i j z = (P.impurity hw).F i j z :=
    P.extend_minor x hij hi hj t
  rw [density,density,N,N,R,R,
    he (show (s.v:ℤ) ≤ s.D by exact_mod_cast s.v_lt.le) hz.2.1 hz.2.2.1,
    he (show (s.D:ℤ) ≤ s.d by exact_mod_cast s.D_lt.le) hz.2.2.1 hz.2.2.2,
    he (show (0:ℤ) ≤ s.d by omega) hz.1 hz.2.2.2,
    he (show (0:ℤ) ≤ s.v by omega) hz.1 hz.2.1]
  rfl

namespace Input
variable (H : Input P) (hw : Separated W 0) (s : Shape)

theorem pole (ht : t = 0) :
    MeromorphicAt (s.density (P.impurity hw)) 0 ∧
    meromorphicOrderAt (s.density (P.impurity hw)) 0 = -1 ∧
    Res (s.density (P.impurity hw)) (s.residue W (|H.field|/2)) ∧
    s.residue W (|H.field|/2) ≠ 0 := by
  have h := ((H.thermal.identities hw).family hw).plucker
  rw [show (t:ℂ) = 0 by rw [ht,ofReal_zero]] at h
  have hc : ((P.extend H.thermal.field).impurity hw).Constant (|H.thermal.field|/2) := by
    intro d y
    change (P.extend H.thermal.field).Z t d y = _
    rw [H.thermal.constant ht,trace_eq]
  obtain ⟨hm,_,hr,hn⟩ := s.pole hw.nonzero h hc (by positivity)
  have e := s.density_extend P hw H.thermal.field
  have m := hm.congr e
  have r := hr.congr e
  exact ⟨m,r.order hn m,r,hn⟩

include H in
theorem not_meromorphic (ht : t ≠ 0) {scale : ℂ} (hn : scale ≠ 0) {T : ℝ → ℝ}
    (hp : ∀ x, 0 < T x) (he : (firstShape hn).Equation P T) :
    ¬ MeromorphicAt (s.density (P.impurity hw)) 0 :=
  s.not_meromorphic hw ((H.thermal.expansion hw).identities H.dimensionOne.one) ht hn hp he

end Input

#print axioms XXZ.AnnalsGibbs.Distinct.Shape.density_extend
#print axioms XXZ.AnnalsGibbs.Distinct.Input.pole
#print axioms XXZ.AnnalsGibbs.Distinct.Input.not_meromorphic
end XXZ.AnnalsGibbs.Distinct
end
