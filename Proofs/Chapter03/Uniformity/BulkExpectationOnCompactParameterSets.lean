import AFQBlock
import AFQCompact
/-! Proposition 3.2(iv) of annals_final, 03_gibbs.tex:30–34,142–155.
A common radius for all real centres of a compact set, independent of
the observable, its translate and the volume. The real identification
uses the central sequence of InsState.rank_one_bulk. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Insertion.Review
open Filter Gibbs Gibbs.Bond Gibbs.Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Propagation Product Gibbs.Centered

def ComplexBound (p : RealParams) (K γ ε : ℝ) : Prop :=
  let U := Metric.ball (toMixed p).2 ε
  (∀ w ∈ U, ∀ n : ℕ, matrixPairZ p.1 (n+1) w ≠ 0) ∧
  ∀ (X : (k : ℕ) → Physical (k+1)) (k : ℕ),
    ∃ a : Params → ℂ, AnalyticOnNhd ℂ a U ∧
      (∀ b z : ℝ, ((b:ℂ),(z:ℂ)) ∈ U →
        bulkMean (freeExponent b z p.1) (translates false X) k = a (b,z)) ∧
      ∀ w ∈ U, ‖a w‖ ≤ K^(k+2) * ‖X k‖ ∧
        ∀ l r : ℕ, let L := l+(k+2)+r+1
        ‖pairNumerator p.1 (placed L l (X k)) w / matrixPairZ p.1 L w - a w‖ ≤
          K^(k+2) * ‖X k‖ * Real.exp (-γ*((min l r + 1 : ℕ):ℝ))

theorem of_local {p : RealParams} {K γ ε : ℝ} (hg : 0 < γ)
    (t : Params → ℂ) (P : Params → Operator)
    (h : ∀ w ∈ Metric.ball (toMixed p).2 ε, LocalBounds p.1 t P w K γ) :
    ComplexBound p K γ ε := by
  refine ⟨fun w hw n => ?_,fun X k =>
    ⟨fun w => physicalBulk p.1 t P w (X k),fun w hw => ?_,?_,?_⟩⟩
  · rw [den_spin]
    exact mul_ne_zero (Complex.exp_ne_zero _) ((h w hw).nonzero n)
  · exact (h w hw).analytic (k+2) (fun v => physicalOp p.1 v (X k))
      (analytic_operator (physical _) (X k) p.1 w)
  · intro b z hw
    have ht := (h _ hw).bulk_limit hg (physical _) (X k)
    have hdiag : Tendsto (fun l : ℕ => (l,l)) atTop atTop := by
      refine tendsto_atTop.2 fun v => ?_
      filter_upwards [eventually_ge_atTop (max v.1 v.2)] with l hl
      exact ⟨le_trans (le_max_left ..) hl,le_trans (le_max_right ..) hl⟩
    have hl : Tendsto (central (freeExponent b z p.1) (translates false X) k)
        atTop (𝓝 (physicalBulk p.1 t P (b,z) (X k))) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      exact (ht.comp hdiag).congr fun l => ((central_spin b z p.1 X k l).trans
        (spin_one b z p.1 l l (Nat.succ_pos k) (X k))).symm
    exact hl.limUnder_eq
  · intro w hw
    refine ⟨(h w hw).limit _ (physical _) (X k),fun l r => ?_⟩
    have hr : pairNumerator p.1 (placed (l+(k+2)+r+1) l (X k)) w /
        matrixPairZ p.1 (l+(k+2)+r+1) w = physicalOne p.1 w l r (X k) := by
      rw [numerator_one p.1 l r (Nat.succ_pos k) (X k),physicalOne,one,normalize]
    dsimp only
    rw [hr]
    exact (h w hw).boundary l _ r (physical _) (X k)

theorem local_complex (p : RealParams) :
    ∃ K γ ε : ℝ, 1 ≤ K ∧ 0 < γ ∧ 0 < ε ∧ ∀ᶠ y in 𝓝 p, ComplexBound y K γ ε := by
  obtain ⟨t,P,h⟩ := op_branch p
  obtain ⟨K,γ,hK,hg,hl⟩ := bounds_near h
  obtain ⟨ε,he,hh⟩ := Metric.eventually_nhds_iff.mp hl
  have h2 := half_pos he
  refine ⟨K,γ,ε/2,hK,hg,h2,?_⟩
  filter_upwards [(mixed_continuous.tendsto p).eventually
    (Metric.ball_mem_nhds (toMixed p) h2)] with y hy
  apply of_local hg (evT t y.1) (evP P y.1)
  intro w hw
  apply hh (y := (y.1,w))
  apply lt_of_le_of_lt (dist_triangle _ (toMixed y) _)
  have hd : dist (y.1,w) (toMixed y) < ε/2 := by
    rw [Prod.dist_eq]
    exact max_lt (by simp [toMixed,h2]) hw
  exact (add_lt_add hd (Metric.mem_ball.mp hy)).trans_eq (add_halves ε)

theorem compact_bulk {S : Set RealParams} (hS : IsCompact S) :
    ∃ K γ ε : ℝ, 1 ≤ K ∧ 0 < γ ∧ 0 < ε ∧
      ∀ p ∈ S, ComplexBound p K γ ε := by
  apply compact_uniform ComplexBound _ local_complex hS
  intro p K γ ε A c r hK hc hr hk hg he h
  have sub := Metric.ball_subset_ball he (x := (toMixed p).2)
  refine ⟨fun w hw => h.1 w (sub hw),fun X k => ?_⟩
  obtain ⟨a,ha,ha',hb⟩ := h.2 X k
  refine ⟨a,fun w hw => ha w (sub hw),fun b z hw => ha' b z (sub hw),fun w hw => ?_⟩
  have hk' : 0 ≤ K := zero_le_one.trans hK
  have hd := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk' hk (k+2)) (norm_nonneg (X k))
  refine ⟨(hb w (sub hw)).1.trans hd,fun l r => ?_⟩
  exact ((hb w (sub hw)).2 l r).trans (mul_le_mul hd
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hg) (Nat.cast_nonneg _)))
    (Real.exp_pos _).le (by have := hk'.trans hk; positivity))

#print axioms compact_bulk
end XXZ.AnnalsGibbs.Original.Insertion.Review
