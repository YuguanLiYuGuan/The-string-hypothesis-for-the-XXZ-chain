import StringsIX.VertExtract
import StringsIX.VertComplex
import StringsIX.ProbIXPoints
import StringsIX.JoinSobolev

/-! Pass from the joint sample estimates to the differences of
logarithmic potentials for each weak limit of the selected sequence. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane.Family
open Filter MeasureTheory MeasureTheory.Measure
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open scoped Topology Classical ENNReal
set_option maxHeartbeats 750000
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] {T : Type}
  {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {η : Measure (AddCircle (2*Real.pi))} [η.IsAddHaarMeasure] [IsProbabilityMeasure η]
  {J : ℕ → T → Plane.Point → ℝ} {r : T}
  {f : Family T ι} {u : ℕ → Sigma ι}
  {ρ : FiniteMeasure (OnePoint ℂ)}

local notation "Root" => XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Point

def gapAt (ρ : FiniteMeasure (OnePoint ℂ)) (a : ℕ → ℂ) (D : ℕ) (p : Plane.Point) :=
  limitPotential ρ (projectedKernel id) (2*spectral p + a D) -
    limitPotential ρ (projectedKernel id) (2*spectral p + a 1)

def representsSamples (f : Family T ι) (r : T) (y : Sigma ι) (m : Measure Root)
    (a : ℕ → ℂ) : Prop :=
  ∀ p : Plane.Point, f.Regular p → ∀ D : ℕ,
    (∫ v, projectedKernel id (2*spectral p + a D) v ∂m) -
      (∫ v, projectedKernel id (2*spectral p + a 1) v ∂m) = f.sampled r D p y

theorem represent {y : Sigma ι} {m : Measure Root} {a : ℕ → ℂ}
    {N d : ℕ} {q : ℂ → ℂ}
    (hq : PotentialIdentity y.1 N d q (projectedKernel id) m)
    (he : ∀ p D, f.Q r y p D = q (2 * spectral p + a D))
    (hs : f.m y.1 = d * y.1) :
    f.representsSamples r y m a := by
  obtain ⟨_,_,C,hC⟩ := hq
  intro p hp D
  have hn (j : ℕ) : q (2*spectral p + a j) ≠ 0 := by
    rw [← he]
    simpa [Q,initial] using hp r y 0 j
  rw [hC _ (hn D),hC _ (hn 1),sampled,he,he,scale,hs,Nat.cast_mul]
  simp only [div_eq_inv_mul]
  ring

theorem identify {m : ℕ → Measure Root} {a : ℕ → ℂ} (hac : μ ≪ volume)
    (hr : ∀ᵐ p ∂μ.prod η, f.Regular p)
    (hp : ∀ᵐ p ∂μ.prod η, f.follows J r p u)
    (hs : ∀ n, f.representsSamples r (u n) (m n) a)
    (hm : ∀ n, IsFiniteMeasure (m n))
    (hw : Tendsto (fun n => onSphere (m n) (hm n)) atTop (𝓝 ρ)) :
    ∀ᵐ p ∂μ.prod η, ∀ D, test f.e.α D p → gapAt ρ a D p = normalized J D r p := by
  obtain ⟨s,hs',ht⟩ := ProbIX.sobolev_points
    (u:=fun j _ => a j) (a:=a) (hyperbolic_sobolev hm hw)
    (fun _ => 1) (fun _ => tendsto_const_nhds)
  filter_upwards [hr,hp,(complex_measure hac η).ae ht] with p hq hl hi D hD
  refine tendsto_nhds_unique ?_ ((hl D hD).comp hs'.tendsto_atTop)
  refine ((hi D).1.sub (hi 1).1).congr' ?_
  exact Eventually.of_forall fun n => hs (s n) p hq D

#print axioms represent
#print axioms identify
end XXZ.StringsIX.Segment.Plane.Family
end
