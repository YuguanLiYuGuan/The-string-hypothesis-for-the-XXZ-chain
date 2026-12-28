import Bridge.ExtraAxisLine
import StringsIX.ImpRank

/-! §3.3, 139–141. The fundamental RLL theorem suffices. A linear
operator commuting with all fundamental columns also commutes with
every higher column by the operator fusion law and continuation. -/
noncomputable section
namespace XXZ.Annals55.Columns
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open XXZ.StringsIX.QtmClose XXZ.StringsIX.QtmClose.Expansion
open AnnalsGibbs.TBA.Bridge AnnalsGibbs.TBA.Bridge.AxisPair
open Bethe Complex Filter
open scoped Topology
set_option maxHeartbeats 600000

variable {W : Q.Weights}

theorem phi_away (W : Q.Weights) (c : ℂ) :
    ∀ᶠ u in codiscrete ℂ, phi W (-u+c) ≠ 0 := by
  have ha : AnalyticOnNhd ℂ (fun u => phi W (-u+c)) Set.univ := by
    intro y _
    exact (phi_analytic W _).comp (f:=fun u => -u+c) (x:=y)
      (analyticAt_id.neg.add analyticAt_const)
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with he | he
  · obtain ⟨v,hv⟩ := W.nonzero.exists
    have h := he (Set.mem_univ (c-2*v))
    change phi W (-(c-2*v)+c) = 0 at h
    rw [phi,show (-(c-2*v)+c)/2 = v by ring] at h
    exact (hv h).elim
  exact he

variable {ι : Type}

theorem vacuum_away (W : Q.Weights) (ξ : ι → ℂ) (a : List ι) (c : ℂ) :
    ∀ᶠ y in codiscrete ℂ, vacuum W ξ a (y-c) ≠ 0 := by
  induction a with
  | nil => exact Eventually.of_forall fun _ => by simp [vacuum]
  | cons i a ih =>
    filter_upwards [phi_away W (ξ i+c),ih] with y hh h
    rw [show -y+(ξ i+c) = ξ i-(y-c) by ring] at hh
    exact mul_ne_zero hh h

variable [DecidableEq ι] {a : List ι} {ξ : ι → ℂ} {z : ℝ}

def op (W : Q.Weights) (z : ℝ) (ξ : ι → ℂ) (a : List ι) (m : ℕ) (y : ℂ) :
    SpinAmplitudes ι →ₗ[ℂ] SpinAmplitudes ι where
  toFun := column W z ξ a m y
  map_add' w u := by
    funext x
    simp only [column,add_action,Pi.add_apply,mul_add]
  map_smul' c v := funext (column_smul z ξ a m y v c)

theorem fundamental_zero (W : Q.Weights) (z : ℝ) (ξ : ι → ℂ) (a : List ι)
    (y : ℂ) (w : SpinAmplitudes ι) :
    op W z ξ a 0 y w = vacuum W ξ a y • w := funext (column_zero z ξ a y w)

theorem fusion (hW : Physical W) (z : ℝ) (ξ : ι → ℂ) (hn : a.Nodup)
    (m : ℕ) (y : ℂ) (w : SpinAmplitudes ι) :
    op W z ξ a (m+1) (y+W.η) (op W z ξ a 1 (y-((m+1:ℕ):ℂ)*W.η) w) =
    vacuum W ξ a (y-m*W.η) • op W z ξ a (m+2) y w +
    vacuum W ξ a (y-((m+2:ℕ):ℂ)*W.η) • op W z ξ a m (y+2*W.η) w := by
  funext x
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_comm (vacuum W ξ a (y-m*W.η)),mul_comm (vacuum W ξ a (y-((m+2:ℕ):ℂ)*W.η))]
  exact column_fusion hW z ξ a hn m y w x

theorem op_cont (W : Q.Weights) (z : ℝ) (ξ : ι → ℂ) (a : List ι)
    (m : ℕ) (w : SpinAmplitudes ι) :
    Continuous (fun y => op W z ξ a m y w) := by
  apply continuous_pi
  intro x
  exact continuous_iff_continuousAt.mpr fun y =>
    (column_analytic (p:=y) W z a m (ξ:=fun _ => ξ) (y:=id) (w:=fun _ => w)
      (fun _ => analyticAt_const) analyticAt_id (fun _ => analyticAt_const) x).continuousAt

variable [Fintype ι]

theorem commute_of_one (hW : Physical W) (hn : a.Nodup)
    (P : SpinAmplitudes ι →ₗ[ℂ] SpinAmplitudes ι)
    (h : ∀ y w, P (op W z ξ a 1 y w) = op W z ξ a 1 y (P w))
    (m : ℕ) (y : ℂ) (w : SpinAmplitudes ι) :
    P (op W z ξ a m y w) = op W z ξ a m y (P w) := by
  induction m using Nat.twoStepInduction generalizing y w with
  | zero => rw [fundamental_zero,fundamental_zero,map_smul]
  | one => exact h y w
  | more m ih ih' =>
    have hl := P.continuous_of_finiteDimensional.comp (op_cont W z ξ a (m+2) w)
    have hr := op_cont W z ξ a (m+2) (P w)
    funext x
    refine continuous_ext ((continuous_apply x).comp hl).continuousAt
      ((continuous_apply x).comp hr).continuousAt ?_
    filter_upwards [vacuum_away W ξ a (m*W.η)] with u hu
    have e := congrArg P (fusion hW z ξ hn m u w)
    rw [ih',h,fusion hW z ξ hn m u (P w),map_add,map_smul,map_smul,ih] at e
    exact congrFun ((smul_right_injective _ hu (add_right_cancel e)).symm) x

theorem expanded (hW : Physical W) (z : ℝ) (ξ : ι → ℂ) (hn : a.Nodup)
    (ha : ∀ i, i ∈ a) (l m : ℕ) (y r : ℂ) (w : SpinAmplitudes ι) :
    column W z ξ a l y (column W z ξ a m r w) =
      column W z ξ a m r (column W z ξ a l y w) := by
  refine commute_of_one (ξ:=ξ) (z:=z) hW hn (op W z ξ a l y) ?_ m r w
  intro u v
  exact (commute_of_one (ξ:=ξ) (z:=z) hW hn (op W z ξ a 1 u)
    (expanded_commute hW z ξ hn ha u) l y v).symm

#print axioms fusion
#print axioms commute_of_one
#print axioms expanded
end XXZ.Annals55.Columns
