import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Linarith

/-! Local Lᵖ continuity of translations. Cut the kernel off on one
larger ball containing every translated observation window nearby. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000


open Metric
open scoped ENNReal
variable {p : ℝ≥0∞} {k : ℂ → ℝ}

def window (R : ℝ) : Measure ℂ := volume.restrict (closedBall 0 R)

def shift : C(ℂ,C(ℂ,ℂ)) :=
  (⟨fun q : ℂ × ℂ => q.2 - q.1,continuous_snd.sub continuous_fst⟩ : C(ℂ × ℂ,ℂ)).curry

theorem shift_preserves (a : ℂ) : MeasurePreserving (shift a) volume volume :=
  measurePreserving_sub_right volume a

theorem cutoff_shift (R : ℝ) (k : ℂ → ℝ) {a b : ℂ} (hb : dist b a < 1) :
    ((closedBall (0:ℂ) (R+‖a‖+1)).indicator k) ∘ (shift b) =ᵐ[window R]
      (fun w => k (w-b)) := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℂ))
    (show MeasurableSet (closedBall (0:ℂ) R) from measurableSet_closedBall)] with w hw
  apply indicator_of_mem
  change w-b ∈ closedBall (0:ℂ) (R+‖a‖+1)
  rw [mem_closedBall,dist_zero_right] at hw ⊢
  rw [dist_eq_norm] at hb
  linarith [norm_sub_le w b,norm_sub_norm_le b a]

theorem mem_shift (hk : ∀ S : ℝ, MemLp k p (window S)) (R : ℝ) (a : ℂ) :
    MemLp (fun w => k (w-a)) p (window R) := by
  have h : MemLp ((closedBall (0:ℂ) (R+‖a‖+1)).indicator k) p volume :=
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr (hk (R+‖a‖+1))
  exact (memLp_congr_ae (cutoff_shift R k (a:=a) (b:=a) (by simp))).mp
    ((h.comp_measurePreserving (shift_preserves a)).mono_measure Measure.restrict_le_self)

theorem local_translation [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hk : ∀ S : ℝ, MemLp k p (window S)) (R : ℝ) :
    ∃ F : ℂ → Lp ℝ p (window R), Continuous F ∧
      ∀ a : ℂ, ⇑(F a) =ᵐ[window R] fun w => k (w-a) := by
  let F := fun a => (mem_shift hk R a).toLp (fun w => k (w-a))
  have he (a) : ⇑(F a) =ᵐ[window R] fun w => k (w-a) := (mem_shift hk R a).coeFn_toLp
  refine ⟨F,continuous_iff_continuousAt.mpr fun a => ?_,he⟩
  let g := (closedBall (0:ℂ) (R+‖a‖+1)).indicator k
  have hg : MemLp g p volume :=
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr
      (hk (R+‖a‖+1))
  let G := fun b => Lp.compMeasurePreserving (shift b) (shift_preserves b) (hg.toLp g)
  have hG : Continuous G :=
    continuous_const.compMeasurePreservingLp shift.continuous shift_preserves hp
  have hf (b) (hb : dist b a < 1) : ⇑(G b) =ᵐ[window R] ⇑(F b) := by
    have ht : ⇑(G b) =ᵐ[volume] g ∘ shift b :=
      (Lp.coeFn_compMeasurePreserving _ _).trans
        ((shift_preserves b).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)
    exact ((ht.filter_mono ae_restrict_le).trans (cutoff_shift R k hb)).trans (he b).symm
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' G (G a)).mp (hG.tendsto a)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F (F a)).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [ball_mem_nhds a (show (0:ℝ) < 1 from zero_lt_one)] with b hb
  rw [← eLpNorm_congr_ae ((hf b hb).sub (hf a (by simp)))]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.shift_preserves
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.cutoff_shift
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.mem_shift
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.local_translation
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
