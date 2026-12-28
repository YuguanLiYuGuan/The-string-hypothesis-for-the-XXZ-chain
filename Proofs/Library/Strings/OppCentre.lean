import StringsIX.OppIXReflection
import StringsIX.OppIXBase
import StringsIX.OppOpen
import StringsIX.OppCosts

/-! A continuous choice of the scalar derivative suffices when the
external field is tilted with the volume. -/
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

open Step61.Site.Fusion.Spin.MetricForm.Line

private theorem recentre (c : Model) (h : c.strip)
    (d : ℝ → ℂ) (hd : ContinuousAt d z) (r : Bool) (i j : c.auxIndex)
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 z)) :
    Tendsto (fun n => ‖c.passDerivative (d z) r i j n -
      c.passDerivative (d (s n)) r i j n‖ / (n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hp⟩ := h.pair_bound
  have hu : Tendsto (fun n => ‖d (s n) - d z‖ * C) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self,norm_zero,zero_mul] using
      (((hd.tendsto.comp hs).sub (tendsto_const_nhds (x:=d z))).norm.mul_const C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_iff₀ hnp]
  simp only [passDerivative,Opp.error,sub_sub_sub_cancel_left,← sub_smul,← mul_sub,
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

theorem pass_of_centre (c : Model) (h : c.strip)
    (d : ℝ → ℂ) (hd : ContinuousAt d z) (C : ℝ)
    (hw : ∀ᶠ w in 𝓝 z, ∀ n : ℕ, 16 ≤ n → ∀ i j, Both (rootAt b w (Real.cos c.t))
      (c.passDerivative (d w) false i j n) (C * Real.sqrt (n+1))) :
    c.smallPassDerivative b z (d z) := by
  constructor
  · intro i j s hs
    refine ⟨fun n => c.passDerivative (d (s n)) false i j n,0,2*C^2,
      recentre c h d hd false i j s hs,?_⟩
    filter_upwards [hs.eventually hw,eventually_ge_atTop 16] with n hw hn
    exact weighted_bound (by omega) (hw n hn i j).fwd
  · intro i j s hs
    refine ⟨fun n => (c.passDerivative (d (s n)) true i j n)ᴴ,0,2*C^2,?_,?_⟩
    · simpa only [← conjTranspose_sub,Matrix.l2_opNorm_conjTranspose] using
        recentre c h d hd true i j s hs
    filter_upwards [hs.eventually hw,eventually_ge_atTop 16] with n hw hn
    have ha : freeNorm (rootAt b (s n) (Real.cos c.t))
        (c.passDerivative (d (s n)) true i j n)ᴴ ≤ C * Real.sqrt (n+1) :=
      (error_reflection (c.s-1) n (anisotropy c.t) (c.w/2)
        (Spin.scalar (c.s-1) (anisotropy c.t) (c.w/2)) (d (s n))
        i j b (s n) (Real.cos c.t)).2.2.le.trans (hw n hn i j).adj
    exact weighted_bound (by omega) ha

#print axioms pass_of_centre
end XXZ.StringsIX.Resonance.Opp
end
