import AFOColumnLimit
import StringsIX.MuIXPhysical
import StringsIX.HighestIXJets

set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Matrix Finset Product Gibbs Gibbs.Bond Gibbs.Centered Metric Filter
open Distinct.ColumnTrace.Charge.Grid
open StringsIX.Resonance StringsIX.Resonance.Model
open AxPass.Periodic Annals55.Truncation
open scoped Matrix.Norms.L2Operator Topology Real
variable {L : ℕ} {z Δ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ}

open Step61.Site.Fusion.Spin.Pass (Bits words)
open StringsIX.Resonance.Opp (chainK wordSite chainError)
open AxPass
set_option maxHeartbeats 680000

open StringsIX
open StringsIX.Resonance.Opp (diffF transport)
open Gibbs.Centered.Cluster
variable {W : Q.Weights} {d l n k : ℕ}

def middleMean (z Δ : ℝ) (d : ℕ) (U : (j : ℕ) → Product.Physical (j+1)) (j : ℕ) (t : ℝ) :=
  Centered.mean (freeExponent t z Δ (d+(j+1)+d)) (TraceLimit.middle U j (d+(j+1)+d))

def middleSum (z Δ : ℝ) (k d l : ℕ) (U : (j : ℕ) → Product.Physical (j+1)) :=
  ∑ j ∈ Finset.range (l+1), iteratedDeriv k (middleMean z Δ d (diffF U) j) 0

theorem grow {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    Tendsto (fun L => width γ k L + 1) atTop atTop := by
  have hp : 0 < amount γ k := by unfold amount; positivity
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hp
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (j:ℝ))] with L hL
  have hn : j ≤ width γ k L := by exact_mod_cast hL.trans (Nat.le_ceil _)
  exact Nat.le_succ_of_le hn

theorem middle_limit [Nonempty ι] {B K δ γ : ℝ} (hb : Bulk H e f 0 z Δ B K δ)
    (hg : 0 < γ) (k : ℕ) :
    Tendsto (fun L : ℕ => middleSum z Δ k (L+k) (width γ k L) (respR H e f))
      atTop (𝓝 (iteratedDeriv k (fun b => centreR H e f b z Δ) 0)) := by
  obtain ⟨hB,hret⟩ := hb.returns
  have hs (j : ℕ) : Tendsto (fun L : ℕ => L+k+(j+1)+(L+k)) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by simp; omega) tendsto_id
  have ht := TraceLimit.local_derivative hret hB hb.caps.self_of_nhds.dg
    (temperatures z Δ 0) hs (grow hg k) k
  refine ht.congr fun L => ?_
  exact iteratedDeriv_fun_sum (fun j _ =>
    (TraceLimit.mean_analytic _ _ _ _ _).contDiffAt)

end XXZ.AnnalsGibbs.TBA.Bridge.Division
