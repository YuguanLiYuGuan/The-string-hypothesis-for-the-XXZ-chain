import StringsIX.BandIXDecay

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

theorem limit_of_entire {F : ℕ → ℂ → ℂ} (ha : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ u, ‖u‖ ≤ M → ‖F n u‖ ≤ C)
    (a : ℕ → ℂ) (h : ∀ k : ℕ, Tendsto (fun n => iteratedDeriv k (F n) 0) atTop (𝓝 (a k)))
    (u : ℂ) : Tendsto (fun n => F n u) atTop
      (𝓝 (∑' k : ℕ, (k.factorial : ℂ)⁻¹ * u^k * a k)) := by
  let M := ‖u‖+1
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨C,hC,hb⟩ := hb M hM
  let q := ‖u‖/M
  have hq : q < 1 := (div_lt_one hM).mpr (by unfold M; linarith)
  have hq' : 0 ≤ q := div_nonneg (norm_nonneg _) hM.le
  let w := fun k : ℕ => (k.factorial : ℂ)⁻¹ * u^k
  let f := fun n k : ℕ => w k * iteratedDeriv k (F n) 0
  have hsum n : (∑' k, f n k) = F n u := by
    simpa only [f,w,mul_assoc,smul_eq_mul,sub_zero] using Complex.taylorSeries_eq_of_entire (ha n) 0 u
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
    (fun k => (h k).const_mul (w k)) hh
  exact ht.congr (fun n => hsum n)

def expBound (K C B : ℝ) :=
  K * Real.exp ((2*B)*C) * Real.exp (K * Real.exp ((2*B)*C))

theorem expBound_nonneg (hK : 0 ≤ K) (C B : ℝ) : 0 ≤ expBound K C B := by
  unfold expBound
  positivity

theorem scaled_norm (hc : 0 ≤ C) (hK : 0 ≤ K) (hx : 0 ≤ x)
    (hu : ‖a‖ ≤ x) {w : ℂ} (hu' : ‖w‖ ≤ weight C K n 1 * costWeight v) :
    ‖(n.factorial : ℂ)⁻¹ * a^n * w‖ ≤
      expBound K C x * costWeight v * (1/2)^n := by
  simp only [norm_mul,norm_inv,Complex.norm_natCast,norm_pow]
  have hv : 0 ≤ costWeight v := by unfold costWeight; positivity
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) hu n)
      (show 0 ≤ (n.factorial:ℝ)⁻¹ by positivity))
    hu' (norm_nonneg _) (by positivity)).trans ?_
  have he := mul_le_mul_of_nonneg_right (series_bound_geometric hc hK hx n) hv
  unfold expBound
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_) <;> ring

#print axioms limit_of_entire
#print axioms expBound_nonneg
#print axioms scaled_norm
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
