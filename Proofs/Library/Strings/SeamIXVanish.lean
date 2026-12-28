import StringsIX.SeamIXFactor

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

variable {R m d : ℕ} {W : Q.Weights} {b z Δ : ℝ} {y : ℂ}

open Metric

namespace Seam
variable {α : Fin d → ℂ} {A B U V : JointOp d} {P Q : ChainOp} {r s : ℝ}

theorem vanish_of_entire {F : ℕ → ℂ → ℂ} (ha : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ u, ‖u‖ ≤ M → ‖F n u‖ ≤ C)
    (hd : ∀ k : ℕ, Tendsto (fun n => iteratedDeriv k (F n) 0) atTop (𝓝 0))
    (u : ℂ) : Tendsto (fun n => F n u) atTop (𝓝 0) := by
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

  have ht := tendsto_tsum_of_dominated_convergence (f:=f)
    ((summable_geometric_of_lt_one hq' hq).mul_left C)
    (fun k => (hd k).const_mul (w k)) hh
  simp only [mul_zero,tsum_zero] at ht
  exact ht.congr (fun n => hsum n)

#print axioms vanish_of_entire
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
