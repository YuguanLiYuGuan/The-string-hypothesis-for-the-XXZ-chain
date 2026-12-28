import JointBulk

/-! Joint holomorphic extension of local expectations for the physical
XXZ chain. All lengths L = N+k+2+l are included, with no parity condition.
The complex ball is independent of both k and the observable. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Metric Gibbs Gibbs.Bond Gibbs.Centered Gibbs.Centered.Cluster Product
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

theorem gibbs_bulk_holomorphic (b z Δ : ℝ) :
    ∃ (M r q : ℝ) (N : ℕ), 1 ≤ M ∧ 0 < r ∧ 0 < q ∧ q < 1 ∧
    ∀ (X : (k : ℕ) → Physical (k+1)) (k : ℕ), ∃ g : Params → ℂ,
      AnalyticOnNhd ℂ g (ball ((b:ℂ),(z:ℂ)) r) ∧
      (∀ w ∈ ball (b,z) r, g (w.1,w.2) =
        bulkMean (freeExponent w.1 w.2 Δ) (translates false X) k) ∧
      ∀ v ∈ ball ((b:ℂ),(z:ℂ)) r,
        ‖g v‖ ≤ M^(k+1) * ‖X k‖ ∧
        Tendsto (fun n => middleRatio Δ X k n v) atTop (𝓝 (g v)) ∧
        ∀ l : ℕ, ‖middleRatio Δ X k (N+k+2+l) v - g v‖ ≤
          M^(k+1) * ‖X k‖ * q^l := by
  obtain ⟨D,δ,r,N,hD,hδ,hr,h⟩ := middle_ratio_window b z Δ
  let q := Real.exp (-2*δ)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let c := 2 / (1-q) + 1
  have hc : 1 ≤ c := by
    unfold c
    exact le_add_of_nonneg_left (div_nonneg (by norm_num) (sub_nonneg.mpr hq'.le))
  refine ⟨c*D,r/34,q,N,one_le_mul_of_one_le_of_one_le hc hD,by positivity,hq,hq',?_⟩
  intro X k
  let W := D^(k+1) * ‖X k‖
  have hW : 0 ≤ W := by unfold W; positivity
  obtain ⟨g,hg,hv,hw⟩ := continue_bulk (b:=b) (z:=z) hr hδ hW
    (f := fun l => middleRatio Δ X k (N+k+2+l)) (a := realBulk Δ X k)
    (fun l n hn hm => h X k l _ (by omega) (by omega))
  refine ⟨g,hg,hw,?_⟩
  intro v hmem
  obtain ⟨ht,h0,h1⟩ := hv v hmem
  have hW' : c*W ≤ (c*D)^(k+1) * ‖X k‖ := by
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by omega)) hW
  refine ⟨h0.trans hW',?_,?_⟩
  · apply (tendsto_add_atTop_iff_nat (N+k+2)).mp
    simpa only [Nat.add_comm (N+k+2)] using ht
  intro l
  refine (h1 l).trans ?_
  change 2 * W * q^l / (1-q) ≤ _
  rw [show 2 * W * q^l / (1-q) = 2 / (1-q) * W * q^l by ring]
  have hs : 2 / (1-q) ≤ c := le_add_of_nonneg_right zero_le_one
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hs hW).trans hW') (by positivity)

theorem gibbs_bulk_analytic (Δ : ℝ) (X : (k : ℕ) → Physical (k+1)) (k : ℕ) :
    AnalyticOnNhd ℝ (fun w : ℝ × ℝ =>
      bulkMean (freeExponent w.1 w.2 Δ) (translates false X) k) Set.univ := by
  rintro ⟨b,z⟩ _
  obtain ⟨_,r,_,_,_,hr,_,_,h⟩ := gibbs_bulk_holomorphic b z Δ
  obtain ⟨g,hg,hw,_⟩ := h X k
  have ha : AnalyticAt ℝ (fun w : ℝ × ℝ => ((w.1:ℂ),(w.2:ℂ))) (b,z) :=
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))).analyticAt _
  refine ((hg _ (mem_ball_self hr)).restrictScalars.comp_of_eq ha rfl).congr ?_
  exact Filter.eventuallyEq_of_mem (ball_mem_nhds (b,z) hr) (fun w h => hw w h)

#print axioms gibbs_bulk_holomorphic
#print axioms gibbs_bulk_analytic
end XXZ.AnnalsGibbs.Original
end
