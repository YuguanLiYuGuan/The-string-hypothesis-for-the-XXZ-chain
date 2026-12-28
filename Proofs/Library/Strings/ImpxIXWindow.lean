import StringsIX.ImpxIXZero

/-! The disk for convergence can be chosen independently of the spin
dimension and of the rapidity. Only the index at which the estimates
begin depends on the compact set of regular rapidities and the spin.
We can therefore differentiate the limit in the thermal variable on
one interval for all these functions. -/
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
variable {W : Q.Weights} {m : ℕ} {z : ℝ} {K : Set ℂ} {ρ : ℝ}

theorem ratio_bound_eventually (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    (hk : IsCompact K) (hg : ∀ y ∈ K, Good W (m+1) y)
    (hρ : ρ ≤ 1) (hd : ∀ u : ℂ, ‖u‖ ≤ ρ → ∀ R, 2 ≤ R → 2 ≤ ‖D W z R u‖) :
    ∀ᶠ R in atTop, ∀ y ∈ K, ∀ u : ℂ, ‖u‖ ≤ ρ →
      ‖ratioC W z R m y u‖ ≤ (2 * growth W z)^R := by
  obtain ⟨C,_,h⟩ := compact_bound hW hw hk hg
  let v := columnWeight z m
  have hv : 0 ≤ costWeight v := by unfold costWeight; positivity
  have ht : Tendsto (fun R : ℕ => (2:ℝ)^R) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop
    (costWeight v * Real.exp C))] with R hR hC y hy u hu
  change ‖N W z m y R u / D W z R u‖ ≤ _
  rw [norm_div,mul_pow]
  have h' := h 0 y hy
  rw [norm_difference hW hw (hg y hy)] at h'
  have hn := N_control hW hw z (hg y hy) hR (hu.trans hρ)
  refine (div_le_self (norm_nonneg _) (one_le_two.trans (hd u hu R hR))).trans (hn.trans ?_)
  have hm : 1 ≤ growth W z := le_max_left ..
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h') hv).trans
    hC) (by positivity)

def Window (W : Q.Weights) (z ρ : ℝ) : Prop :=
  (∀ R, 2 ≤ R → ∀ m y, DifferentiableOn ℂ (ratioC W z R m y) (ball 0 ρ)) ∧
  ∀ m (K : Set ℂ), IsCompact K → (∀ y ∈ K, Good W (m+1) y) →
  ∀ᶠ R in atTop, ∀ y ∈ K, ∀ u ∈ ball (0:ℂ) ρ,
    ‖ratioC W z (R+1) m y u - ratioC W z R m y u‖ ≤ 2 * (1/2:ℝ)^R

theorem increment_le {r M : ℝ} {R : ℕ} (hr : 0 < r) (hm : 1 ≤ M)
    (hR : 2 ≤ R) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (hg : DifferentiableOn ℂ g (closedBall 0 r))
    (hb : ∀ u, ‖u‖ ≤ r → ‖f u‖ ≤ M^(R+1)) (hc : ∀ u, ‖u‖ ≤ r → ‖g u‖ ≤ M^R)
    (hd : ∀ k < R, iteratedDeriv k f 0 = iteratedDeriv k g 0)
    {u : ℂ} (hu : u ∈ ball (0:ℂ) (radius r (2*M^2))) :
    ‖f u - g u‖ ≤ 2 * (1/2:ℝ)^R := by
  have ha : 1 ≤ 2*M^2 := one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hm)
  rw [mem_ball,dist_zero_right] at hu
  refine small hr ha (f:=f-g) (n:=R) (hf.sub hg) ?_ ?_ hu.le
  · intro v hv
    refine (norm_sub_le (f v) (g v)).trans ((add_le_add (hb v hv) (hc v hv)).trans ?_)
    rw [mul_pow,←pow_mul]
    have h₂ : 2 ≤ (2:ℝ)^R := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ R by omega)
    calc
      _ ≤ M^(2*R) + M^(2*R) :=
        add_le_add (pow_le_pow_right₀ hm (by omega)) (pow_le_pow_right₀ hm (by omega))
      _ = 2*M^(2*R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)
  intro k hk
  have h0 : closedBall (0:ℂ) r ∈ 𝓝 0 := closedBall_mem_nhds _ hr
  rw [iteratedDeriv_sub (hf.analyticAt h0).contDiffAt (hg.analyticAt h0).contDiffAt,
    hd k hk,sub_self]

theorem exists_window (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) :
    ∃ ρ, 0 < ρ ∧ Window W z ρ := by
  obtain ⟨r,hr,hr',hd⟩ := D_lower hW hw z
  let M := 2 * growth W z
  have hm : 1 ≤ M := one_le_mul_of_one_le_of_one_le one_le_two (le_max_left ..)
  let A := 2*M^2
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hm)
  have he (R : ℕ) (hR : 2 ≤ R) (m : ℕ) (y : ℂ) :
      DifferentiableOn ℂ (ratioC W z R m y) (closedBall 0 r) := by
    intro u hu
    rw [mem_closedBall,dist_zero_right] at hu
    have hn : D W z R u ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (hd u hu R hR))
    exact ((partition_entire (J W y) (gibbs (jointField R m z)) u).div
      (D_analytic W z R u) hn).differentiableAt.differentiableWithinAt
  refine ⟨radius r A,radius_pos hr ha,fun R hR m y => (he R hR m y).mono
    ((ball_subset_ball (radius_lt hr ha).le).trans ball_subset_closedBall),?_⟩
  intro m K hk hg
  have hb := ratio_bound_eventually hW hw z hk hg hr' hd
  have hs : Tendsto (fun R : ℕ => R+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [eventually_ge_atTop 2,hb,hs.eventually hb] with R hR h h' y hy u hu
  exact increment_le hr hm hR (he (R+1) (by omega) m y) (he R hR m y)
    (h' y hy) (h y hy) (fun _ hk' => ratio_jet hW hw z (hg y hy) hk') hu

theorem telescope {α : Type} {s : Set α} {F : ℕ → α → ℂ} {w : ℕ → ℝ}
    (hw : Summable w) (hd : ∀ᶠ n in atTop, ∀ x ∈ s, ‖F (n+1) x - F n x‖ ≤ w n) :
    ∃ f : α → ℂ, TendstoUniformlyOn F f atTop s := by
  let δ := fun n x => F (n+1) x - F n x
  have ht := tendstoUniformlyOn_tsum_nat_eventually (f:=δ) hw hd
  refine ⟨fun x => (∑' n, δ n x) + F 0 x,?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with N hN x hx
  have he : ∑ r ∈ range N, δ r x = F N x - F 0 x := sum_range_sub (fun k => F k x) N
  have h := hN x hx
  rw [he,dist_eq_norm,show ∀ a b c : ℂ, a-(b-c) = a+c-b from fun a b c => by ring] at h
  rw [dist_eq_norm]
  exact h

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.ratio_bound_eventually
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.exists_window
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.telescope
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
