import AFQTransfer
import InsComplex
/-! Extend InsRankLocal.block_bound and local_bounds to anisotropy varying
near the real centre. The norm comparison, including add_site, is from
the project's InsRankLocal. Both operators have the same endpoints. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Insertion.Review
open Filter Gibbs Gibbs.Bond Gibbs.Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Product Propagation Gibbs.Centered
variable {p : RealParams} {t : Operator → ℂ} {P : Operator → Operator} {γ : ℝ}

theorem bound_near (h : Branch p t P) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ q in 𝓝 (toMixed p), ∀ d : ℕ, ∀ (U : Data d) (X : Physical d),
      ‖block (evT t q.1) q.2 (d+1) (inserted q.1 q.2 U X)‖ ≤ D^(d+1) * ‖X‖ := by
  let v := toMixed p
  let R := ‖v.2.1‖ + 1
  let S := ‖v.2.2‖ + ‖v.2.1 * (v.1:ℂ)‖ + 1
  let A := ‖(t (pairStep v.1 v.2))⁻¹‖ + 1
  have hr : ContinuousAt (fun w : Mixed => ‖w.2.1‖) v := by fun_prop
  have hs : ContinuousAt (fun w : Mixed => ‖w.2.2‖ + ‖w.2.1 * (w.1:ℂ)‖) v := by fun_prop
  have ht : ContinuousAt (fun w : Mixed => t (pairStep w.1 w.2)) v :=
    h.root.continuousAt.tendsto.comp (step_at p)
  have ha := (ht.inv₀ h.near.self_of_nhds.1).norm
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


theorem bounds_near (h : Branch p t P) :
    ∃ K γ : ℝ, 1 ≤ K ∧ 0 < γ ∧ ∀ᶠ q in 𝓝 (toMixed p),
      LocalBounds q.1 (evT t q.1) (evP P q.1) q.2 K γ := by
  obtain ⟨C,γ,hC,hg,hs⟩ := estimates h
  obtain ⟨D,hD,hb⟩ := bound_near h
  let K := Cluster.base C D
  have hk : 1 ≤ K := base_one C D
  have hk' : K ≤ K * Real.exp γ :=
    le_mul_of_one_le_right (zero_le_one.trans hk) (Real.one_le_exp_iff.mpr hg.le)
  refine ⟨K * Real.exp γ, γ,hk.trans hk',hg,?_⟩
  filter_upwards [hs,hb] with y hy hb'
  let Δ := y.1
  let w := y.2
  let t' := evT t Δ
  let P' := evP P Δ
  obtain ⟨hw,hf,hv,hn,ht,hp⟩ := hy
  change Estimates (Insertion.transfer Δ t' P' w) C γ at hw
  change ∀ n, Cluster.factor (Insertion.transfer Δ t' P' w) n ≠ 0 at hf
  have hc := hw.nonneg
  have hcost (d : ℕ) (U : Data d) (X : Physical d) :
      oneCost C * ‖block t' w (d+1) (inserted Δ w U X)‖ ≤ K^(d+1) * ‖X‖ := by
    refine (mul_le_mul_of_nonneg_left (hb' d U X) (show 0 ≤ oneCost C by
      unfold oneCost; positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (absorb_one hc hD d) (norm_nonneg _)
  refine ⟨?_,fun d _ ha => analytic_bulk ht hn hp hv d ha,?_,?_,?_⟩
  · intro n
    have hz := hf n
    rw [factor_den] at hz
    exact (mul_ne_zero_iff.mp hz).2
  · intro d U X
    exact (bulk_le hw _ _).trans ((hcost d U X).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans hk) hk' _) (norm_nonneg X)))
  · intro p d q U X A
    exact (one_le hw hf hn p (d+1) q A).trans ((mul_le_mul_of_nonneg_right
      (hcost d U X) (Real.exp_pos _).le).trans (add_site hk (norm_nonneg X) hg d (min p q)))
  intro p d m e q U V X Y A B
  refine (two_le hw hn p (d+1) m (e+1) q A B).trans ?_
  rw [mul_assoc (_^(d+e+1)) ‖X‖ ‖Y‖]
  refine le_trans ?_ (add_site hk (mul_nonneg (norm_nonneg X) (norm_nonneg Y)) hg (d+e) m)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hx : ‖block t' w (d+1) A‖ ≤ D^(d+1) * ‖X‖ := hb' _ _ _
  have hy : ‖block t' w (e+1) B‖ ≤ D^(e+1) * ‖Y‖ := hb' _ _ _
  calc
    _ ≤ 4*C^12 * (D^(d+1)*‖X‖) * (D^(e+1)*‖Y‖) := by gcongr
    _ = 4*C^12 * D^(d+1)*D^(e+1) * (‖X‖ * ‖Y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (absorb_two (C:=C) hD d e) (by positivity)


#print axioms bounds_near
end XXZ.AnnalsGibbs.Original.Insertion.Review
