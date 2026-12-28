import AFOTelescope
import AFOReplaceLeading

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

open Distinct.ColumnTrace (Jets.mixed)
open AxisPair (PairLine shiftDir)

theorem jet_scale (z Δ : ℝ) (k : ℕ) (X : Product.Physical L) (c : ℂ) :
    jet z Δ k (c • X) = c * jet z Δ k X := by
  have hs : observable z Δ (c • X) = fun b => c * observable z Δ X b := by
    funext b
    simp only [observable, amp, Centered.mean, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, mul_div_assoc]
  unfold jet
  rw [hs,iteratedDeriv_const_mul_field]

theorem limit_single [Nonempty ι] {B K δ : ℝ}
    (hW : Distinct.ColumnTrace.Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hb : Bulk H e f 0 z Δ B K δ) (k : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ Tendsto (fun L : ℕ =>
      jet z Δ k (term H (width γ k L) (L-width γ k L-1))) atTop
      (𝓝 (iteratedDeriv k (fun b => centreR H e f b z Δ) 0)) := by
  obtain ⟨γ,hg,ht⟩ := log_truncation (AxPass.Periodic.estimate hb.laws hb.caps.self_of_nhds)
  refine ⟨γ,hg,?_⟩
  have hx := retention hW hw hΔ hb hg k
  have hh : Tendsto (fun L : ℕ =>
      jet z Δ k (term H (width γ k L) (L-width γ k L-1)) -
      jet z Δ k (retained H e f (width γ k L) (L-width γ k L-1))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (ht k).2.congr fun L => ?_
    unfold loss jet
    rw [iteratedDeriv_fun_sub (obs_smooth _ _ _ _) (obs_smooth _ _ _ _)]
  simpa only [sub_add_cancel, zero_add] using hh.add hx

/-- The same normalized periodic coefficient computed in the two orders. -/
theorem column_II [Nonempty ι] {B K δ : ℝ} {u c : ℂ} {m : ℕ}
    (hW : Distinct.ColumnTrace.Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hp : PhysicalEstimate W m u z Δ)
    (hb : Bulk H e f 0 z Δ B K δ)
    (he : ∀ l n, term (localRow W m u) l n = c • term H l n)
    {A : PairLine W k m z u} (hA : Steps.Leading A) :
    Jets.mixed (shiftDir W k) univ (fun l => Complex.log (A.value l)) 0 =
      c * iteratedDeriv k (fun b => centreR H e f b z Δ) 0 := by
  obtain ⟨γ,hg,ht⟩ := limit_single hW hw hΔ hb k
  apply tendsto_nhds_unique (periodic_limit hW hw hΔ hp hA)
  refine (ht.const_mul c).congr' ?_
  filter_upwards [cutoff hg k] with L hL
  dsimp only at hL
  let F := fun R : ℕ => 1/(R:ℂ)*iteratedDeriv k
    (observable z Δ (deriv (Steps.passP W m R u) 0)) 0
  let l := width γ k L
  let n := L-l-1
  have hl : 1+l+n = L := by unfold n l; omega
  change c * jet z Δ k (term H l n) = F L
  refine Eq.trans ?_ (congrArg F hl)
  exact (jet_scale z Δ k (term H l n) c).symm.trans
    ((congrArg (jet z Δ k) (he l n).symm).trans
      (pass_single hW hw hΔ (l:=l) (n:=n) (by omega) z u m k).symm)

#print axioms column_II
end XXZ.AnnalsGibbs.TBA.Bridge.Division
