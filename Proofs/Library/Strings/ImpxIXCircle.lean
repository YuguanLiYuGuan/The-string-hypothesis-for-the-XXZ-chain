import StringsIX.ImpxIXTaylor
import StringsIX.LocalUniform
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! On a smaller disk, a holomorphic function whose first n Taylor
coefficients vanish has geometric size even when the original bound
is exponential in n. We use the result both for an ordinary partition
difference and for differences of successive trace ratios. -/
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
variable {R M : ℝ} {u : ℂ} {n : ℕ}

def radius (R M : ℝ) := R / (4*M)

theorem radius_pos (hr : 0 < R) (hm : 1 ≤ M) : 0 < radius R M := by
  unfold radius
  positivity

theorem radius_lt (hr : 0 < R) (hm : 1 ≤ M) : radius R M < R := by
  unfold radius
  exact (div_lt_iff₀ (by positivity : 0 < 4*M)).mpr (by nlinarith)

theorem small (hr : 0 < R) (hm : 1 ≤ M)
    {f : ℂ → ℂ} (ha : DifferentiableOn ℂ f (closedBall 0 R))
    (hb : ∀ v, ‖v‖ ≤ R → ‖f v‖ ≤ M^n)
    (hd : ∀ k < n, iteratedDeriv k f 0 = 0) (hu : ‖u‖ ≤ radius R M) :
    ‖f u‖ ≤ 2 * (1/2:ℝ)^n := by
  have hu' : u ∈ ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right]
    exact hu.trans_lt (radius_lt hr hm)
  have hs := Complex.hasSum_taylorSeries_on_ball (ha.mono ball_subset_closedBall) hu'
  refine hs.norm_le_of_bounded (hasSum_geometric_two.mul_right ((1/2:ℝ)^n)) ?_
  intro k
  by_cases hkn : k < n
  · rw [hd k hkn,smul_zero,smul_zero,norm_zero]
    positivity
  have hn : n ≤ k := not_lt.mp hkn
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c:=0) k hr (ha.mono closure_ball_subset_closedBall).diffContOnCl
    (fun y hy => hb y (by rw [mem_sphere,dist_zero_right] at hy; exact hy.le))
  have hq : ‖u‖ / R * M ≤ 1/2 * (1/2:ℝ) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    have hx := (le_div_iff₀ (by positivity : 0 < 4*M)).mp hu
    linarith
  have hk : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  simp only [smul_eq_mul,norm_mul,norm_inv,Complex.norm_natCast,norm_pow,sub_zero]
  calc
    _ ≤ (k.factorial:ℝ)⁻¹ * (‖u‖^k * (k.factorial*M^n/R^k)) := by gcongr
    _ = (‖u‖ / R)^k * M^n := by rw [div_pow]; field_simp
    _ ≤ (‖u‖ / R)^k * M^k := by gcongr
    _ = (‖u‖ / R * M)^k := (mul_pow ..).symm
    _ ≤ (1/2 * (1/2:ℝ))^k := by gcongr
    _ ≤ (1/2:ℝ)^k * (1/2:ℝ)^n := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by positivity)

theorem split_nonzero (hr : 0 < R) (hm : 1 ≤ M)
    {f : ℕ → ℂ → ℂ} (ha : ∀ r, 2 ≤ r → Differentiable ℂ (f r))
    (h0 : ∀ r, 2 ≤ r → 2 < ‖f r 0‖)
    (hb : ∀ r s, 2 ≤ r → r ≤ s → s ≤ r+1 → ∀ v, ‖v‖ ≤ R →
      ‖f (r+s) v - f r v * f s v‖ ≤ M^r)
    (hd : ∀ r s k, k < r → k < s → iteratedDeriv k (f (r+s) - f r * f s) 0 = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∀ u : ℂ, ‖u‖ ≤ ρ → ∀ n, 2 ≤ n → 2 ≤ ‖f n u‖ := by
  have ht : ∀ᶠ v in 𝓝 (0:ℂ), ‖v‖ ≤ radius R M ∧ 2 < ‖f 2 v‖ ∧ 2 < ‖f 3 v‖ := by
    have h (i : ℕ) (hi : 2 ≤ i) : ∀ᶠ v in 𝓝 (0:ℂ), 2 < ‖f i v‖ :=
      (ha i hi).continuous.continuousAt.norm.eventually (lt_mem_nhds (h0 i hi))
    exact ((continuous_norm.continuousAt.eventually (ge_mem_nhds
      (show ‖(0:ℂ)‖ < radius R M by rw [norm_zero]; exact radius_pos hr hm)))).and
      ((h 2 le_rfl).and (h 3 (by omega)))
  obtain ⟨ρ,hρ,ht⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp ht
  refine ⟨min ρ R,lt_min hρ hr,min_le_right ..,fun u hu n => ?_⟩
  obtain ⟨hu',h₂,h₃⟩ := @ht u (by
    rw [mem_closedBall,dist_zero_right]
    exact hu.trans (min_le_left ..))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hs : n ≤ 3
    · rcases (by omega : n=2 ∨ n=3) with rfl|rfl
      · exact h₂.le
      · exact h₃.le
    let r := n/2
    let s := n-r
    have hnr : n = r+s := by unfold s r; omega
    have h₂r : 2 ≤ r := by unfold r; omega
    have hsr : r ≤ s := by unfold s r; omega
    have hrs : s ≤ r+1 := by unfold s r; omega
    have ha' : Differentiable ℂ (f (r+s) - f r * f s) :=
      (ha _ (by omega)).sub ((ha _ h₂r).mul (ha _ (by omega)))
    have hx := small hr hm ha'.differentiableOn (hb r s h₂r hsr hrs)
      (fun k hk => hd r s k hk (hk.trans_le hsr)) hu'
    have hbound : ‖f (r+s) u - f r u * f s u‖ ≤ 2 := hx.trans
      (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
    have hprod : 2*2 ≤ ‖f r u * f s u‖ := by
      rw [norm_mul]
      exact mul_le_mul (ih r (by omega) h₂r) (ih s (by omega) (by omega))
        (by norm_num) (norm_nonneg _)
    rw [hnr]
    linarith [norm_sub_norm_le (f r u * f s u) (f (r+s) u),
      norm_sub_rev (f r u * f s u) (f (r+s) u)]

theorem analytic_limit (hr : 0 < R) (hm : 1 ≤ M) {f : ℕ → ℂ → ℂ}
    (ha : ∀ r, 2 ≤ r → DifferentiableOn ℂ (f r) (closedBall 0 R))
    (hb : ∀ r, 2 ≤ r → ∀ v, ‖v‖ ≤ R → ‖f r v‖ ≤ M^r)
    (hd : ∀ r, 2 ≤ r → ∀ k < r, iteratedDeriv k (f (r+1)) 0 = iteratedDeriv k (f r) 0) :
    ∃ (ρ : ℝ) (g : ℂ → ℂ), 0 < ρ ∧ ρ ≤ R ∧ TendstoUniformlyOn f g atTop (ball 0 ρ) := by
  let A := 2*M^2
  have hA : 1 ≤ A := by unfold A; nlinarith
  let ρ := radius R A
  let δ := fun r : ℕ => f (r+1) - f r
  have hdiff : ∀ᶠ r in atTop, ∀ u ∈ ball (0:ℂ) ρ, ‖δ r u‖ ≤ 2 * (1/2:ℝ)^r := by
    filter_upwards [eventually_ge_atTop 2] with r hr' u hu
    have hf := ha (r+1) (by omega)
    have hg := ha r hr'
    rw [mem_ball,dist_zero_right] at hu
    refine small hr hA (hf.sub hg) ?_ ?_ hu.le
    · intro v hv
      refine (norm_sub_le _ _).trans ((add_le_add (hb (r+1) (by omega) v hv) (hb _ hr' v hv)).trans ?_)
      unfold A
      rw [mul_pow,←pow_mul]
      have h₂ : 2 ≤ (2:ℝ)^r := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ r by omega)
      calc
        _ ≤ M^(2*r) + M^(2*r) :=
          add_le_add (pow_le_pow_right₀ hm (by omega)) (pow_le_pow_right₀ hm (by omega))
        _ = 2*M^(2*r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)
    intro k hk
    unfold δ
    have h0 : closedBall (0:ℂ) R ∈ 𝓝 0 := closedBall_mem_nhds _ hr
    rw [iteratedDeriv_sub (hf.analyticAt h0).contDiffAt (hg.analyticAt h0).contDiffAt,
      hd _ hr' k hk,sub_self]
  let g := fun x => (∑' r, δ r x) + f 0 x
  refine ⟨ρ,g,radius_pos hr hA,(radius_lt hr hA).le,?_⟩
  have ht := tendstoUniformlyOn_tsum_nat_eventually (f:=fun r x => δ r x)
    (hasSum_geometric_two.summable.mul_left 2) hdiff
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with N hN x hx
  have he : ∑ r ∈ range N, δ r x = f N x - f 0 x := by
    simp only [δ,Pi.sub_apply]
    exact sum_range_sub (fun k => f k x) N
  have h := hN x hx
  rw [he,dist_eq_norm,show ∀ a b c : ℂ, a-(b-c) = a+c-b from fun a b c => by ring] at h
  rw [dist_eq_norm]
  exact h

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.analytic_limit
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.small
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.split_nonzero
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
