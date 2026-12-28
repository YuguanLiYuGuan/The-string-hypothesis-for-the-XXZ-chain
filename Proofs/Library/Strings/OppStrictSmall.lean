import StringsIX.OppHolomorphic
import StringsIX.OppResult

/-! Opposite shifts at arbitrary comparison length, with a fixed or
tilted real field. The physical interaction in the free Gibbs weight
can be chosen independently of the spectral parameter. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open scoped Matrix.Norms.L2Operator
open Gibbs.Centered
open Filter hiding join
open scoped Topology
set_option maxHeartbeats 740000

variable {M n : ℕ} {η u : ℂ}


variable {b z w Δ B K δ : ℝ} {hp : Interior M η}

open AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Step61.Site.Fusion.Spin.MetricForm.Line
open XXZ.StringsIX.Returns Gibbs.Bond


open AnnalsGibbs.Inversion
variable {phaseBit : Bool} {t x y : ℝ}
def passAt (M : ℕ) (η u d : ℂ) (r : Bool) (i j : DoubleIndex M M) : Product.State :=
  fun L => Opp.error M L η u (Spin.scalar M η u) d (Product.order r L) i j

def passZero (M : ℕ) (η u : ℂ) (r : Bool) (i j : DoubleIndex M M) : Product.State :=
  fun L => Opp.pair M L η u (Spin.scalar M η u) 0 (Product.order r L) i j

private theorem strict_recentre (ha : PassNorm.Admissible (M+1) phaseBit t y) (hx : x ≠ 0)
    (d : ℝ → ℂ) (hd : ContinuousAt d z) (r : Bool) (i j : DoubleIndex (M+1) (M+1))
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 z)) :
    Tendsto (fun n => ‖passAt (M+1) (anisotropy t) (point (M+1) phaseBit t x y) (d z) r i j n -
      passAt (M+1) (anisotropy t) (point (M+1) phaseBit t x y) (d (s n)) r i j n‖ / (n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hp⟩ := admissible_pair ha hx
  have hu : Tendsto (fun n => ‖d (s n) - d z‖ * C) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self,norm_zero,zero_mul] using
      (((hd.tendsto.comp hs).sub (tendsto_const_nhds (x:=d z))).norm.mul_const C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_iff₀ hnp]
  simp only [passAt,Opp.error,sub_sub_sub_cancel_left,← sub_smul,← mul_sub,
    norm_smul,norm_mul,Complex.norm_natCast]
  rw [mul_comm _ (n:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp n _ _ _) (by positivity)

private theorem weighted_bound {C : ℝ} {A : Physical n} (hn : 1 ≤ n)
    (ha : freeNorm (rootAt b w Δ) A ≤ C * Real.sqrt (n+1)) :
    weighted (rootAt b w Δ n) A ≤ (2*C^2) * (n * (1+Real.log n)^0) := by
  have hnt : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha 2
  rw [Real.sq_sqrt (weighted_nonneg _ _),mul_pow,Real.sq_sqrt (by positivity)] at he
  simp only [pow_zero,mul_one]
  exact he.trans (by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hnt)])


theorem strict_small (hu : uniformBulk b z Δ)
    (ha : PassNorm.Admissible (M+1) phaseBit t y) (hx : x ≠ 0) :
    let v := point (M+1) phaseBit t x y
    let e := passAt (M+1) (anisotropy t) v (strictMean ha x b Δ z)
    ∀ (r : Bool) i j, sublinear b z Δ (e r i j) ∧
      sublinear b z Δ (fun n => (e r i j n)ᴴ) := by
  obtain ⟨hd,C,hw⟩ := strict_estimate hu ha hx
  let d := strictMean ha x b Δ
  let P := passAt (M+1) (anisotropy t) (point (M+1) phaseBit t x y)
  intro v e r i j
  constructor
  · intro s hs
    refine ⟨fun n => P (d (s n)) r i j n,0,2*C^2,
      strict_recentre ha hx d hd r i j s hs,?_⟩
    filter_upwards [hs.eventually hw,eventually_ge_atTop 16] with n hw hn
    exact weighted_bound (by omega) (hw n hn r i j).fwd
  · intro s hs
    refine ⟨fun n => (P (d (s n)) r i j n)ᴴ,0,2*C^2,?_,?_⟩
    · change Tendsto (fun n => ‖(P (d z) r i j n)ᴴ - (P (d (s n)) r i j n)ᴴ‖ / (n:ℝ))
        atTop (𝓝 0)
      simpa only [← conjTranspose_sub,Matrix.l2_opNorm_conjTranspose] using
        strict_recentre ha hx d hd r i j s hs
    filter_upwards [hs.eventually hw,eventually_ge_atTop 16] with n hw hn
    exact weighted_bound (by omega) (hw n hn r i j).adj

#print axioms strict_small
end XXZ.StringsIX.Resonance.Opp
end
