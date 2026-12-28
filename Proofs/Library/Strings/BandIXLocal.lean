import StringsIX.BandIXTermsLimit
import StringsIX.BandIXSeries

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Metric
namespace SeriesEnd
variable {W : Q.Weights} {b z Δ ρ C K x y : ℝ} {a : ℂ} {d n m k l : ℕ}
variable {r : Bool} {P Q : ChainOp} {D F : Square (Fin d) ℂ} {X Y H : JointOp d}
variable {U V : ℝ → ℕ → ℂ} {v : Fin d → ℂ}

def totalCost (K Δ C B : ℝ) (v : Fin d → ℂ) : ℝ :=
  ∑' n : ℕ, expBound K (C+4*pairCost Δ) B * costWeight v * (1/2)^n

theorem analytic_weighted [NeZero d] (hp : Ends b z Δ ρ K) (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hh : Bound 1 (H - base d Δ) y) (hl : BoundaryInsertion Δ H C)
    (v : Fin d → ℂ) :
    Disk b ρ (fun t R => weighted t z Δ H v R t)
      (totalCost K Δ y (ρ+|b|) v) := by
  have hv (n : ℕ) := term_bound hp hK v hh n (Nat.lt_succ_self 0) (bound_one d 1)
  simp only [one_mul,Disk] at hv
  choose p dp bp tp using hv
  let g (n : ℕ) (u : ℂ) := (n.factorial : ℂ)⁻¹ * u^n * p n u
  let L := y+4*pairCost Δ
  let B := ρ+|b|
  let A := expBound K L B * costWeight v
  have hA : Summable (fun n : ℕ => A * (1/2)^n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left A
  have hg : ∀ n u, u ∈ ball (b:ℂ) ρ → ‖g n u‖ ≤ A * (1/2)^n := by
    intro n u hu
    have hB : ‖u‖ ≤ ρ + |b| := by
      have hi := norm_le_norm_sub_add u (b:ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs] at hi
      rw [mem_ball,dist_eq_norm] at hu
      exact hi.trans (add_le_add hu.le le_rfl)
    exact scaled_norm (add_nonneg hh.nonneg (mul_nonneg (by norm_num) (pairCost_pos _))) hK
      (by positivity) hB (bp n u hu)
  refine ⟨fun u => ∑' n, g n u,?_,?_,?_⟩
  · exact Complex.differentiableOn_tsum_of_summable_norm (F:=g) hA
      (fun n => ((differentiableOn_const _).mul (differentiableOn_id.pow _)).mul (dp n))
      isOpen_ball hg
  · intro u hu
    have hsm := hA.of_nonneg_of_le (fun i => norm_nonneg _) (fun n => hg n u hu)
    exact (norm_tsum_le_tsum_norm hsm).trans (hsm.tsum_le_tsum (fun n => hg n u hu) hA)
  · intro t ht
    exact limit_of_entire (F:=weighted t z Δ H v)
      (fun R => scalar_entire (eval (freeExponent t z Δ) v R) (base d Δ R) (H R) 1)
      (fun M _ => ⟨cost Δ C M v,cost_nonneg ..,(eventually_ge_atTop 2).mono fun R hR _ h =>
        hl.weighted_le t z v hR h⟩)
      (fun n => p n t) (fun n => tp n t ht) (t:ℂ)

#print axioms analytic_weighted
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
