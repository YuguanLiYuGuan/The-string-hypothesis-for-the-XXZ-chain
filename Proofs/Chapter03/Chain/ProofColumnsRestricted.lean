import ProofColumnsExpanded

/-! The symmetric subspace consists of functions depending only on
the counts of down spins in each block. The fundamental inclusion is
the general-weight restriction in Bridge.ExtraAxisLine. -/
noncomputable section
namespace XXZ.Annals55.Columns
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open XXZ.StringsIX.QtmClose XXZ.StringsIX.QtmClose.Expansion
open AnnalsGibbs.TBA.Bridge AnnalsGibbs.TBA.Bridge.AxisPair
open Bethe Filter
open scoped Topology
set_option maxHeartbeats 600000

variable {W : Q.Weights}

variable {J : Type} [DecidableEq J] (m : J → ℕ) {a : List J}

def restricted (W : Q.Weights) (z : ℝ) (ξ : J → ℂ) (a : List J)
    (l : ℕ) (y : ℂ) (w : Vector m) : Vector m :=
  fun x => column W z (expand m W.η ξ) (blocks m a) l y (lift m w) (unpack m x)

theorem symmetric (hm : ∀ j, 0 < m j) (hW : Physical W)
    (z : ℝ) (ξ : J → ℂ) (hn : a.Nodup) (l : ℕ) (y : ℂ)
    (w : Vector m) (x x' : Points m → Bool) (he : coords m x = coords m x') :
    op W z (expand m W.η ξ) (blocks m a) l y (lift m w) x =
      op W z (expand m W.η ξ) (blocks m a) l y (lift m w) x' := by
  let C := op W z (expand m W.η ξ) (blocks m a)
  have hf (r : ℂ) (v : Vector m) : C 1 r (lift m v) =
      ExtraAxis.divisorF m W.s W.η ξ a r • lift m (rawF W.s m W.η z ξ a r v) :=
    ExtraAxis.restrict_column m hm hW z ξ a r v
  induction l using Nat.twoStepInduction generalizing y w with
  | zero =>
    rw [fundamental_zero]
    simp only [Pi.smul_apply,lift,he]
  | one =>
    change C 1 y (lift m w) x = C 1 y (lift m w) x'
    rw [hf]
    simp only [Pi.smul_apply,lift,he]
  | more l ih ih' =>
    have hc := op_cont W z (expand m W.η ξ) (blocks m a) (l+2) (lift m w)
    refine continuous_ext ((continuous_apply x).comp hc).continuousAt
      ((continuous_apply x').comp hc).continuousAt ?_
    filter_upwards [vacuum_away W (expand m W.η ξ) (blocks m a) (l*W.η)] with r hr
    have e := fusion hW z (expand m W.η ξ) (blocks_nodup m hn) l r (lift m w)
    unfold C at hf
    rw [hf,map_smul] at e
    have ex := congrFun e x
    have ex' := congrFun e x'
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ex ex'
    rw [ih',ih] at ex
    exact mul_left_cancel₀ hr (add_right_cancel (ex.symm.trans ex'))

theorem invariance (hm : ∀ j, 0 < m j) (hW : Physical W)
    (z : ℝ) (ξ : J → ℂ) (hn : a.Nodup) (l : ℕ) (y : ℂ) (w : Vector m) :
    column W z (expand m W.η ξ) (blocks m a) l y (lift m w) =
      lift m (restricted m W z ξ a l y w) := by
  funext x
  exact symmetric m hm hW z ξ hn l y w x (unpack m (coords m x))
    (coords_unpack m _).symm

theorem restricted_smul (W : Q.Weights) (z : ℝ) (ξ : J → ℂ)
    (a : List J) (l : ℕ) (y : ℂ) (w : Vector m) (c : ℂ) :
    restricted m W z ξ a l y (c • w) = c • restricted m W z ξ a l y w :=
  funext fun x => column_smul z _ _ _ _ _ c (unpack m x)

theorem fundamental (hm : ∀ j, 0 < m j) (hW : Physical W)
    (z : ℝ) (ξ : J → ℂ) (a : List J) (y : ℂ) (w : Vector m) :
    restricted m W z ξ a 1 y w =
      ExtraAxis.divisorF m W.s W.η ξ a y • rawF W.s m W.η z ξ a y w := by
  funext x
  rw [restricted,ExtraAxis.restrict_column m hm hW,Pi.smul_apply,lift_unpack]
  rfl

variable [Fintype J]

theorem restricted_commute (hm : ∀ j, 0 < m j) (hW : Physical W)
    (z : ℝ) (ξ : J → ℂ) (hn : a.Nodup) (ha : ∀ i, i ∈ a)
    (l k : ℕ) (y r : ℂ) (w : Vector m) :
    restricted m W z ξ a l y (restricted m W z ξ a k r w) =
      restricted m W z ξ a k r (restricted m W z ξ a l y w) := by
  apply lift_injective m
  rw [← invariance m hm hW z ξ hn,← invariance m hm hW z ξ hn,
    ← invariance m hm hW z ξ hn,← invariance m hm hW z ξ hn]
  exact expanded hW z _ (blocks_nodup m hn) (blocks_mem m ha) l k y r _

#print axioms invariance
#print axioms fundamental
#print axioms restricted_commute
end XXZ.Annals55.Columns
