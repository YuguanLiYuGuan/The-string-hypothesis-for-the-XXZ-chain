import StringsIX.SelectProjection
import StringsIX.SelectMeasure

/-! Assemble the normalized atomic measure from a full list of finite
roots and the endpoint counts. It is finite, has mass M/L and
represents log |Q|/(dL) up to one additive real constant. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open MeasureTheory
variable {M d L j k : ℕ} {Q : ℂ → ℂ}

def PotentialIdentity (L M d : ℕ) (Q : ℂ → ℂ) (G : ℂ → Point → ℝ)
    (μ : Measure Point) : Prop :=
  IsFiniteMeasure μ ∧ μ.real Set.univ = (M:ℝ)/L ∧
  ∃ C : ℝ, ∀ w : ℂ, Q w ≠ 0 →
    (∫ y, G w y ∂μ) = ((d:ℝ)*L)⁻¹ * Real.log ‖Q w‖ + C

theorem of_positions {ι : Type} [Fintype ι] {G : ℂ → Point → ℝ} {C : ℝ}
    (hd : 0 < d) (hL : 0 < L)
    (v : ι → ℂ) (π : ℂ → Point) (a b : Point) (hn : Fintype.card ι + j + k = d*M)
    (he : ∀ w, Q w ≠ 0 → Real.log ‖Q w‖ =
      C + ((∑ i, G w (π (v i))) + j*G w a + k*G w b)) :
    PotentialIdentity L M d Q G (rootMeasure d L (positions v π a b j k)) := by
  have : MeasurableSingletonClass Point := by
    constructor
    intro x
    cases x with
    | inl z =>
      have hz : MeasurableSet (Sum.inl '' ({z} : Set ℂ) : Set Point) :=
        measurableSet_inl_image.mpr (measurableSet_singleton _)
      simpa only [Set.image_singleton] using hz
    | inr z =>
      have hz : MeasurableSet (Sum.inr '' ({z} : Set Unit) : Set Point) :=
        measurableSet_inr_image.mpr (measurableSet_singleton _)
      simpa only [Set.image_singleton] using hz
  refine ⟨rootMeasure_finite _ _ _,positions_mass v π a b hd hL hn,
    -(((d:ℝ)*L)⁻¹ * C),fun w hw => ?_⟩
  rw [positions_integral,he w hw]
  ring

def planePoint (u : ℂ) : Point := Sum.inl u

theorem plane_periodic_measure {q : Fin (M+1) → ℂ} (hL : 0 < L)
    (hn : Q ≠ 0) (he : ∀ w, Q w = (ordinary q).eval (w/2)) :
    let k := (ordinary q).natDegree
    ∃ (u : Fin k → ℂ), k ≤ M ∧
      (∀ w, Q w = (ordinary q).leadingCoeff * ∏ i, ((w-u i)/2)) ∧
      PotentialIdentity L M 1 Q planeKernel
        (rootMeasure 1 L (positions u planePoint infinity infinity 0 (M-k))) := by
  obtain ⟨u,C,hk,hm,hu,hl⟩ := rational_periodic hn he
  refine ⟨u,hk,hu,of_positions (C:=C) zero_lt_one hL u planePoint infinity infinity ?_ ?_⟩
  · simpa using hm
  intro w hw
  rw [hl w hw]
  simp [planePoint,infinity,planeKernel]
  rfl

theorem rational_measure {q : Fin (M+1) → ℂ} {τ : ℂ → ℂ} {η z : ℂ}
    (hL : 0 < L) (hn : (XXZ.AnnalsGibbs.Q.periodic L M id (fun _ => 1) τ η z).RealSolution q) :
    let f := (XXZ.AnnalsGibbs.Q.periodic L M id (fun _ => 1) τ η z).eval q
    let k := (ordinary q).natDegree
    ∃ (u : Fin k → ℂ), k ≤ M ∧
      (∀ w, f w = (ordinary q).leadingCoeff * ∏ i, ((w-u i)/2)) ∧
      PotentialIdentity L M 1 f planeKernel
        (rootMeasure 1 L (positions u planePoint infinity infinity 0 (M-k))) := by
  refine plane_periodic_measure (q:=q) hL hn.1 ?_
  intro w
  rw [ordinary_eval]
  simp only [XXZ.AnnalsGibbs.Q.Equation.eval,XXZ.AnnalsGibbs.Q.periodic,dotProduct,id_eq,one_pow,mul_one]

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.of_positions
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.plane_periodic_measure
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.rational_measure
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
