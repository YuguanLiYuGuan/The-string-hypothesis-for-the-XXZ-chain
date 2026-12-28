import InsRankBounds
import InsBound

/-! thermal/03_gibbs.tex, lines 127–145, for the integral operators.
A block on d sites joins its left and right exterior sites by d+1
links. In the two-block formula the gap contains m+1 exterior sites,
with m links strictly inside that gap. -/

noncomputable section
namespace XXZ.AnnalsGibbs.Original.Insertion
open Filter Gibbs.Centered Gibbs.Centered.Cluster Product
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {b Δ z : ℝ} {t : Params → ℂ} {P : Params → H →L[ℂ] H}
  {w : Params} {C γ D : ℝ} {d e : ℕ}

def inserted (Δ : ℝ) (w : Params) (U : Data d) (X : Physical d) :=
  operator U X w.1 w.2 Δ

/-- The constant is uniform in the length and the measurable spin data. -/
theorem block_bound (h : AnalyticBranch (pairStep Δ) (b,z) (lambda b Δ z)
    (leftEnd b z) rightEnd t P) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ w in 𝓝 ((b:ℂ),(z:ℂ)), ∀ d : ℕ, ∀ (U : Data d) (X : Physical d),
      ‖block t w (d+1) (inserted Δ w U X)‖ ≤ D^(d+1) * ‖X‖ := by
  let v : Params := (b,z)
  let R := ‖v.1‖ + 1
  let S := ‖v.2‖ + ‖v.1 * (Δ:ℂ)‖ + 1
  let A := ‖(t v)⁻¹‖ + 1
  have hr : ContinuousAt (fun w : Params => ‖w.1‖) v := by fun_prop
  have hs : ContinuousAt (fun w : Params => ‖w.2‖ + ‖w.1 * (Δ:ℂ)‖) v := by fun_prop
  have ha : ContinuousAt (fun w => ‖(t w)⁻¹‖) v :=
    (h.root.continuousAt.inv₀ h.near.self_of_nhds.1).norm
  have hA : 0 ≤ A := by unfold A; positivity
  have hB := zero_le_one.trans (one_le_bound R S)
  refine ⟨A * bound R S,mul_nonneg hA hB,?_⟩
  filter_upwards [hr.eventually (gt_mem_nhds (lt_add_one _)),
    hs.eventually (gt_mem_nhds (lt_add_one _)),
    ha.eventually (gt_mem_nhds (lt_add_one _))] with w hR hS hi d U X
  rw [block,norm_smul,norm_pow,mul_pow,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hi.le _)
    (norm_operator_le U X hR.le hS.le) (norm_nonneg _) (by positivity)

private theorem add_site {K x : ℝ} (hk : 1 ≤ K) (hx : 0 ≤ x) (hg : 0 < γ) (k m : ℕ) :
    K^(k+1) * x * Real.exp (-γ*m) ≤
    (K*Real.exp γ)^(k+1) * x * Real.exp (-γ*((m+1 : ℕ):ℝ)) := by
  have he : Real.exp γ ≤ Real.exp γ ^ (k+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (Real.one_le_exp_iff.mpr hg.le)
      (show 1 ≤ k+1 by omega)
  rw [mul_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hx)
    (Real.exp_pos _).le)
  rw [mul_right_comm _ (Real.exp γ) x,mul_assoc _ (Real.exp γ),← Real.exp_add]
  push_cast
  congr 2
  ring

/-- One and two normalized insertion estimates for the actual integral
kernels. The bulk value is analytic wherever the insertion is analytic.
All distances here count sites. -/
structure LocalBounds (Δ : ℝ) (t : Params → ℂ) (P : Params → H →L[ℂ] H)
    (w : Params) (K γ : ℝ) : Prop where
  nonzero : ∀ n, den Δ w n ≠ 0
  analytic : ∀ (d : ℕ) (A : Params → H →L[ℂ] H), AnalyticAt ℂ A w →
    AnalyticAt ℂ (fun v => bulk Δ t P v d (A v)) w
  limit : ∀ (d : ℕ) (U : Data d) (X : Physical d),
    ‖bulk Δ t P w (d+1) (inserted Δ w U X)‖ ≤ K^(d+1) * ‖X‖
  boundary : ∀ (p d q : ℕ) (U : Data d) (X : Physical d),
    let A := inserted Δ w U X
    ‖one Δ w p (d+1) q A - bulk Δ t P w (d+1) A‖ ≤
      K^(d+1) * ‖X‖ * Real.exp (-γ*((min p q + 1 : ℕ):ℝ))
  correlation : ∀ (p d m e q : ℕ) (U : Data d) (V : Data e) (X : Physical d) (Y : Physical e),
    let A := inserted Δ w U X
    let B := inserted Δ w V Y
    ‖two Δ w p (d+1) m (e+1) q A B -
      one Δ w p (d+1) (m+(e+1)+q) A * one Δ w (p+(d+1)+m) (e+1) q B‖ ≤
      K^(d+e+1) * ‖X‖ * ‖Y‖ * Real.exp (-γ*((m+1 : ℕ):ℝ))

theorem local_bounds (h : AnalyticBranch (pairStep Δ) (b,z) (lambda b Δ z)
    (leftEnd b z) rightEnd t P) :
    ∃ K γ : ℝ, 1 ≤ K ∧ 0 < γ ∧ ∀ᶠ w in 𝓝 ((b:ℂ),(z:ℂ)), LocalBounds Δ t P w K γ := by
  obtain ⟨C,γ,hC,hg,hs⟩ := branch_estimates h
  obtain ⟨D,hD,hb⟩ := block_bound h
  let K := Cluster.base C D
  have hk : 1 ≤ K := base_one C D
  have hk' : K ≤ K * Real.exp γ :=
    le_mul_of_one_le_right (zero_le_one.trans hk) (Real.one_le_exp_iff.mpr hg.le)
  refine ⟨K * Real.exp γ, γ,hk.trans hk',hg,?_⟩
  filter_upwards [hs,hb,h.near,h.root.eventually_analyticAt,h.projection.eventually_analyticAt,
    branch_gap h] with w hw hb' hn ht hp hv
  have hc := hw.1.nonneg
  have hcost (d : ℕ) (U : Data d) (X : Physical d) :
      oneCost C * ‖block t w (d+1) (inserted Δ w U X)‖ ≤ K^(d+1) * ‖X‖ := by
    refine (mul_le_mul_of_nonneg_left (hb' d U X) (show 0 ≤ oneCost C by
      unfold oneCost; positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (absorb_one hc hD d) (norm_nonneg _)
  refine ⟨?_,fun d _ ha => analytic_bulk ht hn.1 hp hv.1 d ha,?_,?_,?_⟩
  · intro n
    have hz := hw.2 n
    rw [factor_den] at hz
    exact (mul_ne_zero_iff.mp hz).2
  · intro d U X
    exact (bulk_le hw.1 _ _).trans ((hcost d U X).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans hk) hk' _) (norm_nonneg X)))
  · intro p d q U X A
    exact (one_le hw.1 hw.2 hn.1 p (d+1) q A).trans ((mul_le_mul_of_nonneg_right
      (hcost d U X) (Real.exp_pos _).le).trans (add_site hk (norm_nonneg X) hg d (min p q)))
  intro p d m e q U V X Y A B
  refine (two_le hw.1 hn.1 p (d+1) m (e+1) q A B).trans ?_
  rw [mul_assoc (_^(d+e+1)) ‖X‖ ‖Y‖]
  refine le_trans ?_ (add_site hk (mul_nonneg (norm_nonneg X) (norm_nonneg Y)) hg (d+e) m)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hx : ‖block t w (d+1) A‖ ≤ D^(d+1) * ‖X‖ := hb' _ _ _
  have hy : ‖block t w (e+1) B‖ ≤ D^(e+1) * ‖Y‖ := hb' _ _ _
  calc
    _ ≤ 4*C^12 * (D^(d+1)*‖X‖) * (D^(e+1)*‖Y‖) := by gcongr
    _ = 4*C^12 * D^(d+1)*D^(e+1) * (‖X‖ * ‖Y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (absorb_two (C:=C) hD d e) (by positivity)

/-- Joint complex neighbourhood, positive real leading amplitude, and
the two finite-volume bounds, without spectral or norm assumptions. -/
theorem transfer_insertions (b Δ z : ℝ) :
    ∃ (t : Params → ℂ) (P : Params → H →L[ℂ] H) (K γ : ℝ),
      AnalyticBranch (pairStep Δ) (b,z) (lambda b Δ z) (leftEnd b z) rightEnd t P ∧
      1 ≤ K ∧ 0 < γ ∧
      (∀ᶠ r : ℝ × ℝ in 𝓝 (b,z), t (r.1,r.2) = (lambda r.1 Δ r.2 : ℂ) ∧
        ∃ a : ℝ, 0 < a ∧ amplitude (transfer Δ t P (r.1,r.2)) = (a : ℂ)) ∧
      ∀ᶠ w in 𝓝 ((b:ℂ),(z:ℂ)), LocalBounds Δ t P w K γ := by
  obtain ⟨t,P,h,hr⟩ := pair_branch b Δ z
  obtain ⟨K,γ,hK,hg,hw⟩ := local_bounds h
  refine ⟨t,P,K,γ,h,hK,hg,?_,hw⟩
  obtain ⟨_,_,_,_,hs⟩ := branch_estimates h
  have hc : Continuous (fun r : ℝ × ℝ => ((r.1:ℂ),(r.2:ℂ))) := by fun_prop
  filter_upwards [hr,(hc.tendsto (b,z)).eventually hs] with r ht he
  exact ⟨ht, amplitude_positive _ _ _ ht he.1.toApproximation⟩

#print axioms block_bound
#print axioms local_bounds
#print axioms transfer_insertions
end XXZ.AnnalsGibbs.Original.Insertion
end
