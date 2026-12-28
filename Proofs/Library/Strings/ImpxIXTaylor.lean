import StringsIX.ImpxIXLayer
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! Cauchy's estimate on a larger circle makes the Taylor expansion
at zero summable uniformly in the chain length. This uses complex time
only in the insertion, with the reference state kept fixed. -/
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

theorem point_of_entire {F : ℕ → ℂ → ℂ} (ha : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ u, ‖u‖ ≤ M → ‖F n u‖ ≤ C)
    (hd : ∀ k : ℕ, ∃ a : ℂ, Tendsto (fun n => iteratedDeriv k (F n) 0) atTop (𝓝 a))
    (u : ℂ) : ∃ a : ℂ, Tendsto (fun n => F n u) atTop (𝓝 a) := by
  choose a h using hd
  let M := ‖u‖+1
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨C,hC,hb⟩ := hb M hM
  let q := ‖u‖/M
  have hq : q < 1 := (div_lt_one hM).mpr (by unfold M; linarith)
  have hq' : 0 ≤ q := div_nonneg (norm_nonneg _) hM.le
  let w := fun k : ℕ => (k.factorial : ℂ)⁻¹ * (u-0)^k
  let f := fun n k : ℕ => w k * iteratedDeriv k (F n) 0
  have hsum n : (∑' k, f n k) = F n u := by
    simpa only [f,w,mul_assoc,smul_eq_mul] using Complex.taylorSeries_eq_of_entire (ha n) 0 u
  have hh : ∀ᶠ n in atTop, ∀ k, ‖f n k‖ ≤ C*q^k := by
    filter_upwards [hb] with n hn
    intro k
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (c:=0) k hM (ha n).diffContOnCl (fun y hy => hn y (by
        rw [Metric.mem_sphere,dist_zero_right] at hy
        exact hy.le))
    simp only [f,w,norm_mul,norm_inv,Complex.norm_natCast,norm_pow,sub_zero]
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_
    have hk : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    unfold q
    rw [div_pow]
    field_simp
  refine ⟨∑' k, w k * a k,?_⟩
  have ht := tendsto_tsum_of_dominated_convergence (f:=f)
    ((summable_geometric_of_lt_one hq' hq).mul_left C)
    (fun k => (h k).const_mul (w k)) hh
  exact ht.congr (fun n => hsum n)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def scalar (φ : Square ι ℂ →ₗ[ℂ] ℂ) (K H A : Square ι ℂ) (u : ℂ) :=
  φ (sandwich K H A u)

theorem scalar_hasDeriv (φ : Square ι ℂ →ₗ[ℂ] ℂ) (K H A : Square ι ℂ) (u : ℂ) :
    HasDerivAt (scalar φ K H A) (scalar φ K H (A * H - K * A) u) u :=
  φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u (sandwich_deriv K H A u)

theorem scalar_entire (φ : Square ι ℂ →ₗ[ℂ] ℂ) (K H A : Square ι ℂ) :
    Differentiable ℂ (scalar φ K H A) :=
  fun u => (scalar_hasDeriv φ K H A u).differentiableAt

theorem scalar_step (φ : Square ι ℂ →ₗ[ℂ] ℂ) (K H A : Square ι ℂ) :
    deriv (scalar φ K H A) = scalar φ K H (A * H - K * A) :=
  funext fun u => (scalar_hasDeriv φ K H A u).deriv

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.point_of_entire
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.scalar_entire
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.scalar_step
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
