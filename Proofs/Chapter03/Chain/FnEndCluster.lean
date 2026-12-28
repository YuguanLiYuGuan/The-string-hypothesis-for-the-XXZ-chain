import FnEndRatio

/-! Section 3.1. All real fields in a common neighbourhood, with no
restriction on the outer margins or on the number of intervening sites. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

open Filter
open scoped Topology
variable {L p d u e : ℕ}

theorem place_succ (L p : ℕ) (X : Physical d) : place L (p+1) X = placed L p X := by
  ext i j
  have ho (k : Fin L) : k.val < p+1 ∨ p+1+d ≤ k.val ↔ k.val ≤ p ∨ p+d < k.val := by omega
  simp only [place,placed,Matrix.of_apply,ho]
  rfl

private theorem monotone_cost {C K γ η : ℝ} (hC : 0 ≤ C) (h : C ≤ K) (hg : η ≤ γ)
    (d m : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    C^(d+1) * a * Real.exp (-γ * (m : ℝ)) ≤ K^(d+1) * a * Real.exp (-η * m) := by
  have hk := hC.trans h
  gcongr

theorem touching (b z Δ : ℝ) (X : Physical d) (h : p+d ≤ L)
    (htouch : min p (L-(p+d)) = 0) {a : ℂ} {K γ : ℝ} (hK : 1 ≤ K)
    (ha : ‖a‖ ≤ K^(d+1) * ‖X‖) :
    ‖mean b z Δ (place L p X) - a‖ ≤
      (2*K)^(d+1)*‖X‖*Real.exp (-γ * (min p (L-(p+d)) : ℕ)) := by
  simp only [htouch,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mean_place b z Δ X h) ha).trans ?_)
  have hk : 1 ≤ K^(d+1) := one_le_pow₀ hK
  have h2 : (2:ℝ) ≤ 2^(d+1) := le_self_pow₀ (by norm_num) (by omega)
  rw [mul_pow,← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

theorem all_positions (b z Δ : ℝ) :
    ∃ (t : Params → ℂ) (P : Params → H →L[ℂ] H) (K γ ε : ℝ),
      2 ≤ K ∧ 0 < γ ∧ 0 < ε ∧
      AnalyticBranch (pairStep Δ) (b,z) (lambda b Δ z) (leftEnd b z) rightEnd t P ∧
      (∀ w ∈ Metric.ball ((b:ℂ),(z:ℂ)) ε, ∀ d, 0 < d → ∀ X : Physical d,
        AnalyticAt ℂ (fun v => physicalBulk Δ t P v X) w ∧
          ‖physicalBulk Δ t P w X‖ ≤ K^(d+1) * ‖X‖) ∧
      ∀ b' z' : ℝ, ((b':ℂ),(z':ℂ)) ∈ Metric.ball ((b:ℂ),(z:ℂ)) ε →
      (∀ L p d, 0 < d → p+d ≤ L → ∀ X : Physical d,
        ‖mean b' z' Δ (place L p X) - physicalBulk Δ t P (b',z') X‖ ≤
          K^(d+1)*‖X‖*Real.exp (-γ * (min p (L-(p+d)) : ℕ))) ∧
      (∀ L p d u e : ℕ, 0 < d → 0 < e → p+d ≤ u → u+e ≤ L →
        ∀ (X : Physical d) (Y : Physical e), conserving X →
        ‖mean b' z' Δ (place L p X * place L u Y) -
          mean b' z' Δ (place L p X) * mean b' z' Δ (place L u Y)‖ ≤
          K^(d+e+1)*‖X‖*‖Y‖*Real.exp (-γ * ((u-(p+d) : ℕ):ℝ))) := by
  obtain ⟨t,P,V,ψ,J,η,r,hJ,hη,hr,hb,hs,hi⟩ := gibbs_insertion_expansion b z Δ
  obtain ⟨C,γ,_,hγ,he⟩ := branch_estimates hb
  obtain ⟨R,hR,hr'⟩ := end_bounds hb
  let K := max (2*J) (costBound C γ R)
  have hj : 2*J ≤ K := le_max_left ..
  have hc : costBound C γ R ≤ K := le_max_right ..
  have h2 := (two_le_costBound C γ R).trans hc
  have h0 : 0 ≤ J := by linarith
  have hJK : J ≤ K := by linarith
  obtain ⟨ε,hε,hall⟩ := Metric.eventually_nhds_iff.mp
    (((he.and hr').and hb.near).and (Metric.ball_mem_nhds ((b:ℂ),(z:ℂ)) hr))
  refine ⟨t,P,K,min η γ,ε,h2,lt_min hη hγ,hε,hb,?_,?_⟩
  · intro w hw d _ X
    have h := (hs w (hall hw).2).single d X
    exact ⟨h.2.1,h.2.2.1.trans (by gcongr)⟩
  intro b' z' hw
  obtain ⟨⟨⟨⟨hf,hn⟩,hop⟩,ht⟩,hball⟩ := hall hw
  constructor
  · intro L p d hd hp X
    obtain ⟨_,hX,_,hx⟩ := (hi b' z' hball).1 d hd X
    by_cases h : min p (L-(p+d)) = 0
    · exact (touching (γ:=η) b' z' Δ X hp h hJ hX).trans
        (monotone_cost (by positivity) hj (min_le_left ..) _ _ _ (norm_nonneg _))
    have h0' : 0 < p := by omega
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0'.ne'
    let q := L-(p+1+d+1)
    have hl : L = p+(d+1)+q+1 := by unfold q; omega
    have hm : min (p+1) (L-(p+1+d)) = min p q + 1 := by omega
    rw [place_succ,hm,hl]
    exact (hx p q).trans (monotone_cost h0 hJK (min_le_left ..) _ _ _ (norm_nonneg _))
  · intro L p d u e hd he' hs' hu X Y hX
    have hp : p+d ≤ L := by omega
    rcases hs'.eq_or_lt with h|h
    · rw [← h,Nat.sub_self,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
      have hk : 2 ≤ K^(d+e+1) := h2.trans (le_self_pow₀ (by linarith) (by omega))
      exact (norm_covariance b' z' Δ X Y hp (by omega : p+d+e ≤ L)).trans (by gcongr)
    obtain ⟨L,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    let m := u-(p+(d+1))
    let q := (L+1)-(u+e)
    have hu' : u = p+(d+1)+m := by unfold m; omega
    have hlen : L = p+d+m+e+q := by unfold m q; omega
    rw [show u-(p+d) = m+1 by omega,hu']
    refine (connected ht.1 hf hn hR hop p m q X Y hd he' hX hlen).trans ?_
    rw [mul_assoc (_^_) ‖X‖,mul_assoc (_^_) ‖X‖]
    exact monotone_cost (by linarith [two_le_costBound C γ R]) hc (min_le_right ..) _ _ _ (by positivity)

#print axioms all_positions

end XXZ.AnnalsGibbs.Original.Insertion.Ends
end
