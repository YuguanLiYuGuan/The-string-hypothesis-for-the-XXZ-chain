import ProofColumnsRestricted

/-! Cancel the site-fusion factor before specializing to spectral
parameter zero. The final scalar normalization is that of AxisPair.colF. -/
noncomputable section
namespace XXZ.Annals55.Columns
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open XXZ.StringsIX.QtmClose XXZ.StringsIX.QtmClose.Expansion
open AnnalsGibbs.TBA.Bridge AnnalsGibbs.TBA.Bridge.AxisPair
open Bethe Filter
open scoped Topology
set_option maxHeartbeats 600000

variable {W : Q.Weights}

variable {J : Type} (m : J → ℕ)

theorem factor_away (W : Q.Weights) (ξ : J → ℂ) (a : List J) :
    ∀ᶠ y in codiscrete ℂ, ExtraAxis.divisorF m W.s W.η ξ a y ≠ 0 := by
  induction a with
  | nil => exact Eventually.of_forall fun _ => by simp [ExtraAxis.divisorF,ExtraAxis.coeffF]
  | cons j a ih =>
    have h : ∀ᶠ y in codiscrete ℂ, ∀ k ∈ Finset.range (m j-1),
        W.s (origin m W.η ξ y j + (k+1:ℕ)*W.η) ≠ 0 := by
      refine (eventually_all_finset _).mpr fun k _ => ?_
      filter_upwards [phi_away W (ξ j-m j*W.η+2*((k+1:ℕ):ℂ)*W.η)] with y hy
      rw [phi,show (-y+(ξ j-m j*W.η+2*((k+1:ℕ):ℂ)*W.η))/2 =
        origin m W.η ξ y j + ((k+1:ℕ):ℂ)*W.η by unfold origin;ring] at hy
      exact hy
    filter_upwards [h,ih] with y h hy
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr h) hy

variable [DecidableEq J] [Fintype J] {a : List J}

theorem cancelled (hm : ∀ j, 0 < m j) (hW : Physical W) (z : ℝ) (ξ : J → ℂ)
    (hn : a.Nodup) (ha : ∀ i, i ∈ a) (l : ℕ) (y r : ℂ) (w : Vector m) :
    restricted m W z ξ a l y (rawF W.s m W.η z ξ a r w) =
      rawF W.s m W.η z ξ a r (restricted m W z ξ a l y w) := by
  let C := restricted m W z ξ a l y
  let T := rawF W.s m W.η z ξ a
  have hr (v : Vector m) (x : Config m) : AnalyticAt ℂ (fun u => T u v x) r :=
    rawF_analytic W.s m (weight_analytic hW) W.η z (ξ:=fun _ => ξ) a (y:=id)
      (w:=fun _ => v) (fun _ => analyticAt_const) analyticAt_id (fun _ => analyticAt_const) x
  funext x
  have hc : AnalyticAt ℂ (fun u => C (T u w) x) r :=
    column_analytic W z (blocks m a) l (ξ:=fun _ => expand m W.η ξ) (y:=fun _ => y)
      (w:=fun u => lift m (T u w)) (fun _ => analyticAt_const) analyticAt_const
      (fun b => hr w (coords m b)) (unpack m x)
  refine continuous_ext hc.continuousAt (hr (C w) x).continuousAt ?_
  filter_upwards [factor_away m W ξ a] with t ht
  have he := restricted_commute m hm hW z ξ hn ha l 1 y t w
  rw [fundamental m hm hW,fundamental m hm hW,restricted_smul] at he
  exact congrFun (smul_right_injective _ ht he) x

variable {N : ℕ} (d : Fin N → ℕ)
local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

def paired (W : Q.Weights) (z : ℝ) (ζ δ : Variables N) :=
  restricted (mult d) W z (centers W.η ζ δ) (pairs N)

theorem commute_W (hd : ∀ i, 0 < d i) (hW : Physical W) (z : ℝ) (ζ δ : Variables N)
    (l : ℕ) (y : ℂ) (w : Vector (mult d)) :
    paired d W z ζ δ l y (colF W.s d W.η z ζ δ w) =
      colF W.s d W.η z ζ δ (paired d W z ζ δ l y w) := by
  unfold paired colF
  rw [restricted_smul,cancelled (mult d) (fun j => hd j.1) hW z _
    (pairs_nodup N) mem_pairs]

theorem simple (hd : ∀ i, 0 < d i) (hW : Physical W)
    {z : ℝ} {ζ δ : Variables N} {x : Config (mult d)} {w : Vector (mult d)}
    (h : LocalLine.Simple (colF W.s d W.η z ζ) x δ w)
    (l : ℕ) (y : ℂ) :
    paired d W z ζ δ l y w = paired d W z ζ δ l y w x • w := by
  apply h.unique
  rw [← commute_W d hd hW,h.eigen,Pi.smul_apply,h.normalized,smul_eq_mul,mul_one]
  exact restricted_smul (mult d) W z (centers W.η ζ δ) (pairs N) l y w _

theorem simple_value (hd : ∀ i, 0 < d i) (hW : Physical W)
    {z : ℝ} {ζ δ : Variables N} {w : Vector (mult d)}
    (h : LocalLine.Simple (colF W.s d W.η z ζ) (distinguished d) δ w)
    (l : ℕ) (y : ℂ) :
    paired d W z ζ δ l y w =
      (pairFrame d W.η ζ δ w).q W z (l+1) y • w := by
  rw [Frame.succ]
  exact simple d hd hW h l y

#print axioms cancelled
#print axioms commute_W
#print axioms simple
#print axioms simple_value
end XXZ.Annals55.Columns
