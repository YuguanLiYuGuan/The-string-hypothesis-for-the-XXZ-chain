import XXZ.PhaseFourGAngleRoucheRatio
import XXZ.PhaseFourGAnglePhaseBand

/-! Step 70, step70_assignment.md §4, (5) and (6). The integer
multiplicities are sums of analytic orders on a compact component.
The resulting inequalities are the inputs of Geometry.counts. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles.Contour.Segment
open Rouche

variable {K : Set ℂ} {L R b d j e : ℕ} {H : ℕ → ℝ} {ε δ : ℝ}
  (D : Segment K L R)

theorem count_formula {V : ℂ → ℂ} (hb : L ≤ b) (hd : d ≤ R+1)
    (hj : b ≤ j) (hj' : j < d) (hV : AnalyticOnNhd ℂ V K)
    (he : ∀ z ∈ frontier K, ‖D.ratio b d j z-V z‖ < ‖V z‖) :
    count (D.T b d) K + (D.q j:ℤ) + D.q (j+1) =
      (D.q b:ℤ) + D.q d + count V K := by
  have h1 := D.vertex b hb (by omega)
  have h2 := D.vertex d (by omega) hd
  have h3 := D.vertex j (by omega) (by omega)
  have h4 := D.vertex (j+1) (by omega) (by omega)
  have h5 := D.site j (by omega) (by omega)
  have h6 := D.analytic b d hb (by omega) hd
  have hB : AnalyticOnNhd ℂ (D.Q b*D.Q d*D.h j) K := (h1.mul h2).mul h5
  have hU : AnalyticOnNhd ℂ (D.Q j*D.Q (j+1)) K := h3.mul h4
  have n1 := D.vertex_ne b hb (by omega)
  have n2 := D.vertex_ne d (by omega) hd
  have n3 := D.vertex_ne j (by omega) (by omega)
  have n4 := D.vertex_ne (j+1) (by omega) (by omega)
  have n5 (z : ℂ) (hz : z ∈ frontier K) := D.h_ne (by omega : L ≤ j) (by omega) hz
  have h0 := D.compact
  have n12 (z : ℂ) (hz : z ∈ frontier K) : (D.Q b*D.Q d) z ≠ 0 :=
    mul_ne_zero (n1 z hz) (n2 z hz)
  have hc : count (D.T b d) K + count (D.Q j * D.Q (j+1)) K =
      count (D.Q b * D.Q d * D.h j) K + count V K := by
    refine compare_quotient h0 h6 hB hU hV ?_ ?_
    · intro z hz
      refine ⟨mul_ne_zero (n12 z hz) (n5 z hz),mul_ne_zero (n3 z hz) (n4 z hz),?_⟩
      exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (he z hz))
    intro z hz
    simpa only [ratio,Y,Pi.mul_apply,mul_div_assoc] using he z hz
  rw [count_mul h0 h3 h4 n3 n4,count_mul (f:=D.Q b*D.Q d) h0 (h1.mul h2) h5 n12 n5,
    count_mul h0 h1 h2 n1 n2,count_zero h5 (D.site_ne j (by omega) (by omega))] at hc
  simp only [q,Int.toNat_of_nonneg (count_nonneg h1),Int.toNat_of_nonneg (count_nonneg h2),
    Int.toNat_of_nonneg (count_nonneg h3),Int.toNat_of_nonneg (count_nonneg h4)]
  linarith

/-- Equation (5), for an arbitrary subsegment with unique largest edge. -/
theorem count_single (hu : D.Dominates H ε) (he : 0 ≤ ε) (hs : ((R:ℝ)+1)*ε < 1)
    (hb : L ≤ b) (hd : d ≤ R+1) (hj : b ≤ j) (hj' : j < d)
    (hmax : ∀ i, b ≤ i → i < d → i ≠ j → H i < H j) :
    count (D.T b d) K + (D.q j:ℤ) + D.q (j+1) = (D.q b:ℤ) + D.q d := by
  have ha : AnalyticOnNhd ℂ (fun _ => (1:ℂ)) K := fun _ _ => analyticAt_const
  have hc := D.count_formula hb hd hj hj' ha (fun z hz => by
    rw [norm_one]
    exact (D.unique_bound hu he hb hd hj hj' hmax hz).trans_lt hs)
  rw [count_zero ha (fun _ _ => one_ne_zero),add_zero] at hc
  exact hc

theorem countInequality (hu : D.Dominates H ε) (he : 0 ≤ ε) (hs : ((R:ℝ)+1)*ε < 1) :
    CountInequality D.q H L (R+1) := by
  intro i k j hi hk hj hj' hmax
  have hc := D.count_single hu he hs hi hk hj hj' hmax
  have hp := count_nonneg (D.analytic i k hi (by omega) hk)
  omega

/-- Equation (6), after cancellation of the common vertex count. -/
theorem count_double (g : Geometry H L b e R)
    (hu : D.Dominates H ε) (he : 0 ≤ ε) (hd : ((R:ℝ)+1)*ε ≤ δ) (hδ : δ ≤ 1/14)
    {P : ℂ → ℂ} (hP : AnalyticOnNhd ℂ P K) (heq : ∀ z ∈ frontier K, D.psi b e z = P z)
    (hb : ∀ z ∈ frontier K, 17*δ*max 1 ‖P z‖ < ‖1+P z‖) :
    count (D.T b (e+1)) K + D.q e =
      count (fun z => 1+P z) K + D.q (e+1) := by
  have hs := D.countInequality hu he (by linarith)
  have h0 := (g.counts hs).1
  have ha : AnalyticOnNhd ℂ (fun z => 1+P z) K := fun z hz => analyticAt_const.add (hP z hz)
  have hc := D.count_formula g.left.ordered.le (by have := g.right.ordered; omega)
    g.inner.ordered.le (Nat.lt_succ_self e) ha (fun z hz => by
      have hh := D.two_terms g hu he hd hδ hz
      rw [heq z hz] at hh
      exact hh.trans_lt (hb z hz))
  rw [h0] at hc
  linarith

theorem component_valid (g : Geometry H L b e R)
    (hu : D.Dominates H ε) (he : 0 ≤ ε) (hd : ((R:ℝ)+1)*ε ≤ δ) (hδ : δ ≤ 1/14)
    {P : ℂ → ℂ} (hP : AnalyticOnNhd ℂ P K) (heq : ∀ z ∈ frontier K, D.psi b e z = P z)
    (hb : ∀ z ∈ frontier K, 17*δ*max 1 ‖P z‖ < ‖1+P z‖)
    {A : AssignmentComponent} (hl : A.left = D.q e) (hr : A.right = D.q (e+1))
    (hn : A.numbers = (count (fun z => 1+P z) K).toNat)
    (hsmall : A.exceptional = false → A.numbers ≤ 1)
    (hsel : A.selected = true → A.exceptional = false ∧ D.q (e+1) < D.q e) :
    A.Valid := by
  have hq := D.countInequality hu he (by linarith)
  have hc := D.count_double g hu he hd hδ hP heq hb
  have h0 := g.inner.ordered
  have h1 := g.right.ordered
  have h2 := count_nonneg (D.analytic b (e+1) g.left.ordered.le (by omega) (by omega))
  have h3 := count_nonneg (f:=fun z => 1+P z) (K:=K)
    (fun z hz => analyticAt_const.add (hP z hz))
  refine g.component_valid hq hl hr (zeros:=(count (D.T b (e+1)) K).toNat) ?_ hsmall hsel
  omega

end XXZ.Step70.Angles.Contour.Segment
end

/-! Step 70, step70_assignment.md §§2–4. At a fixed step, an
exponential estimate for the smaller terms on the boundary and
separation from the zeros of 1+Ψ imply both component count formulas.
The compact components are allowed to depend on the chain length. -/
noncomputable section
open Real Set Metric Filter
open scoped Topology
namespace XXZ.Step70.Angles.Phase
open Assignment Contour Contour.Extension Rouche

variable {α l M C r κ : ℝ} {j : ℕ} {F : ℕ → Factors}

theorem exponential_small (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, exp (-κ*n) ≤ (minRadius n)^2 := by
  have ht := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).bound (half_pos hκ)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ht] with n hn
  have h1 : (log (n:ℝ))^2 ≤ κ/2*(n:ℝ) := by
    simpa only [Real.norm_eq_abs,Real.rpow_two,Real.rpow_one,abs_of_nonneg (sq_nonneg (log (n:ℝ))),
      abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))] using hn
  rw [minRadius,sq,← exp_add,exp_le_exp]
  linarith

theorem comparison_size (hκ : 0 < κ) {B : ℝ} (hB : 0 < B) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((R:ℝ)+1)*exp (-κ*n) ≤ 1/14 ∧
      17*(((R:ℝ)+1)*exp (-κ*n)) < B * minRadius n := by
  let A := (R:ℝ)+1
  have hp : 0 < A := by unfold A; positivity
  have ht : Tendsto (fun n : ℕ => minRadius n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using minRadius_power_limit 0
  have hu : Tendsto (fun n : ℕ => 17*A*minRadius n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (17*A)
  have hv : Tendsto (fun n : ℕ => A*(minRadius n)^2) atTop (𝓝 0) := by
    simpa only [sq,mul_zero] using (ht.mul ht).const_mul A
  filter_upwards [exponential_small hκ,hu.eventually_lt_const hB,
    hv.eventually_lt_const (by norm_num : (0:ℝ)<1/14)] with n hn h1 h2
  have h0 := mul_le_mul_of_nonneg_left hn hp.le
  refine ⟨h0.trans h2.le,?_⟩
  have hh := mul_lt_mul_of_pos_right h1 (show 0 < minRadius n from exp_pos _)
  change 17*(A*exp (-κ*n)) < B*minRadius n
  linarith

theorem Limits.counts (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (h : Limits (atRow hα hi j) F (Icc l M)) (hl : l ≤ M)
    (hr : 0 < r) (hC : 0 < C) (hκ : 0 < κ)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, ∀ z ∈ ball (a:ℂ) r,
      AnalyticAt ℂ (F n).psi z ∧ (F n).psi z ≠ 0 ∧
      ‖scale (atRow hα hi j).σ n (logDeriv (F n).psi z)‖ ≤ C) :
    let t := atRow hα hi j
    let R := t.u+2*t.v
    let b := t.v
    let e := t.u+t.v
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, ∀ (K : Set ℂ) (D : Segment K 0 R),
      (∀ w ∈ K, ∃ a ∈ Icc l M, w ∈ ball (a:ℂ) ρ) →
      (∀ w ∈ frontier K, D.psi b e w = (F n).psi w) →
      (∀ w ∈ frontier K, ∀ z : ℂ, 1+(F n).psi z = 0 → minRadius n ≤ dist z w) →
      D.Dominates t.H (exp (-κ*n)) →
      CountInequality D.q t.H 0 (R+1) ∧
        count (D.T b (e+1)) K + D.q e =
          count (fun z => 1+(F n).psi z) K + D.q (e+1) := by
  let t := atRow hα hi j
  let R := t.u+2*t.v
  let b := t.v
  let e := t.u+t.v
  obtain ⟨ρ,B,hρ,hB,hb⟩ := h.boundary hα hi hl hr hC hd
  refine ⟨min ρ r,lt_min hρ hr,?_⟩
  filter_upwards [hd,hb,comparison_size hκ hB R] with n hn hbp hs K D hloc heq hsep hdom
  have ha : AnalyticOnNhd ℂ (F n).psi K := by
    intro w hw
    obtain ⟨a,ha,hw'⟩ := hloc w hw
    exact (hn a ha w (ball_subset_ball (min_le_right _ _) hw')).1
  have hg : Geometry t.H 0 b e R := t.geometry hi
  refine ⟨D.countInequality hdom (exp_pos _).le (by linarith [hs.1]),
    D.count_double hg hdom (exp_pos _).le le_rfl hs.1 ha heq ?_⟩
  intro w hw
  obtain ⟨a,ha',hw'⟩ := hloc w (D.compact.isClosed.frontier_subset hw)
  have hu := hbp a ha' w (ball_subset_ball (min_le_left _ _) hw') (hsep w hw)
  exact (mul_lt_mul_of_pos_right hs.2
    (zero_lt_one.trans_le (le_max_left _ _))).trans_le hu

end XXZ.Step70.Angles.Phase
end
