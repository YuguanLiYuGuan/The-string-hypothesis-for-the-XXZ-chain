import InsRankBounds

/-! The rank-one limit for arbitrary bounded L² insertions, including
the cases of zero transfer distances and b = 0. The lengths in this
statement count links replaced by each operator, not sites. -/

noncomputable section
namespace XXZ.AnnalsGibbs.Original.Insertion
open Filter Gibbs.Centered.Cluster
open scoped Topology
set_option maxHeartbeats 1100000

theorem arbitrary_insertions (b Δ z : ℝ) :
    ∃ (t : Params → ℂ) (P : Params → H →L[ℂ] H)
      (u : Params → H) (ψ : Params → H →L[ℂ] ℂ) (C γ : ℝ),
      1 ≤ C ∧ 0 < γ ∧ AnalyticAt ℂ t (b,z) ∧ AnalyticAt ℂ P (b,z) ∧
      AnalyticAt ℂ u (b,z) ∧ AnalyticAt ℂ ψ (b,z) ∧
      (∀ᶠ r : ℝ × ℝ in 𝓝 (b,z), t (r.1,r.2) = (lambda r.1 Δ r.2 : ℂ) ∧
        ∃ a : ℝ, 0 < a ∧ amplitude (transfer Δ t P (r.1,r.2)) = (a : ℂ)) ∧
      ∀ᶠ w in 𝓝 ((b:ℂ),(z:ℂ)), t w ≠ 0 ∧ ψ w (u w) = 1 ∧
        pairStep Δ w (u w) = t w • u w ∧
        (∀ x, ψ w (pairStep Δ w x) = t w * ψ w x) ∧
        (∀ x, P w x = ψ w x • u w) ∧
        (∀ (a c : H →L[ℂ] ℂ) (x y : H),
          a (P w x) * c (P w y) = a (P w y) * c (P w x)) ∧
        (∀ n : ℕ, ‖((t w)⁻¹ • pairStep Δ w)^n - P w‖ ≤ C * Real.exp (-γ*n) ∧
          den Δ w n ≠ 0 ∧ ‖(factor (transfer Δ t P w) n)⁻¹‖ ≤ C) ∧
        (∀ (p d q : ℕ) (A : H →L[ℂ] H),
          ‖one Δ w p d q A - (t w)⁻¹ ^ d * ψ w (A (u w))‖ ≤
            oneCost C * ‖(t w)⁻¹‖^d * ‖A‖ * Real.exp (-γ*(min p q : ℕ))) ∧
        ∀ (p d m e q : ℕ) (A B : H →L[ℂ] H),
          ‖two Δ w p d m e q A B -
            one Δ w p d (m+e+q) A * one Δ w (p+d+m) e q B‖ ≤
            4*C^12 * ‖(t w)⁻¹‖^(d+e) * ‖A‖ * ‖B‖ * Real.exp (-γ*m) := by
  obtain ⟨t,P,h,hr⟩ := pair_branch b Δ z
  obtain ⟨u,ψ,hu,hψ,hp⟩ := h.vectors
  obtain ⟨C,γ,hC,hg,hs⟩ := branch_estimates h
  refine ⟨t,P,u,ψ,C,γ,hC,hg,h.root,h.projection,hu,hψ,?_,?_⟩
  · have hc : Continuous (fun r : ℝ × ℝ => ((r.1:ℂ),(r.2:ℂ))) := by fun_prop
    filter_upwards [hr,(hc.tendsto (b,z)).eventually hs] with r ht he
    exact ⟨ht, amplitude_positive _ _ _ ht he.1.toApproximation⟩
  filter_upwards [h.near,hp,hs,branch_gap h] with w hn hv hw hg'
  refine ⟨hn.1,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,rank_cancel hw.1.rank,?_,?_,?_⟩
  · intro n
    have hz := hw.2 n
    rw [factor_den] at hz
    exact ⟨hw.1.gap n,(mul_ne_zero_iff.mp hz).2,hw.1.normal n⟩
  · intro p d q A
    have he := one_le hw.1 hw.2 hn.1 p d q A
    rw [bulk_value hg'.1 d A hv.2.2.2,block,norm_smul,norm_pow,← mul_assoc] at he
    exact he
  · intro p d m e q A B
    refine (two_le hw.1 hn.1 p d m e q A B).trans_eq ?_
    rw [block,block,norm_smul,norm_smul,norm_pow,norm_pow,pow_add]
    ring

#print axioms arbitrary_insertions
end XXZ.AnnalsGibbs.Original.Insertion
end
