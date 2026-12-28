import StringsIX.OpSegDifference
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Measurability of the two error events is reduced to measurability
of the input functions. The finite ordered sums use the same total
field operations as the segment identities. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open MeasureTheory AnnalsGibbs.Inversion
set_option maxHeartbeats 1150000

variable {X : Type*} [MeasurableSpace X] {ι : ℕ → Type}
  {q h : Sigma ι → X → ℕ → ℂ} {P : X → Prop} {D : ℕ}

theorem strict_measurable {H : X → ℕ → ℝ} (hm : ∀ k, Measurable fun x => H x k)
    (i j : ℕ) : MeasurableSet {x | Strict (H x) i j} := by
  unfold Strict
  rw [Set.ofPred_and,Set.ofPred_forall]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun k => ?_)
  refine (MeasurableSet.const _).imp ((MeasurableSet.const _).imp ?_)
  exact (measurableSet_lt (hm k) (hm i)).inter (measurableSet_lt (hm k) (hm j))

theorem F_measurable {q h : X → ℕ → ℂ} (hq : ∀ k, Measurable fun x => q x k)
    (hh : ∀ k, Measurable fun x => h x k) (i j : ℕ) :
    Measurable (fun x => F (q x) (h x) i j) := by
  unfold F
  refine ((hq i).mul (hq j)).mul (Finset.measurable_fun_sum _ fun k _ => ?_)
  exact (hh k).div ((hq k).mul (hq (k+1)))

theorem exceptional_measurable (hP : MeasurableSet {x | P x})
    (hq : ∀ y k, Measurable fun x => q y x k)
    (hh : ∀ y k, Measurable fun x => h y x k)
    (y : Sigma ι) : MeasurableSet {x | exceptional P D q h y x} := by
  have hZ : Measurable fun x => Z (q y x) (h y x) 0 D :=
    ((F_measurable (hq y) (hh y) 0 D).mul (hq y 1)).div ((hh y 0).mul (hq y D))
  have hW : Measurable fun x => W (q y x) (h y x) 0 D :=
    ((F_measurable (hq y) (hh y) 1 (D+1)).mul (hq y D)).div ((hh y D).mul (hq y 1))
  exact hP.inter (measurableSet_lt measurable_const
    (((hZ.sub measurable_const).norm).add (hW.sub measurable_const).norm))

theorem discrepancy_measurable {I : X → ℝ} (hP : MeasurableSet {x | P x})
    (hq : ∀ y k, Measurable fun x => q y x k) (hI : Measurable I)
    (s : Sigma ι → ℝ) (ε : ℝ) (y : Sigma ι) :
    MeasurableSet {x | discrepancy P D q s I ε y x} := by
  have hr (k : ℕ) : Measurable fun x => Real.log ‖q y x k‖ / s y :=
    (hq y k).norm.log.div measurable_const
  exact hP.inter (measurableSet_le measurable_const (continuous_abs.measurable.comp (((hr D).sub (hr 1)).sub hI)))

#print axioms XXZ.StringsIX.Segment.strict_measurable
#print axioms XXZ.StringsIX.Segment.exceptional_measurable
#print axioms XXZ.StringsIX.Segment.discrepancy_measurable
end XXZ.StringsIX.Segment
end
