import AnnalsGibbs.NormConjugate
import AnnalsGibbs.NormTrace

/-! Recover estimates on the entire unit sphere, including scalar matrices. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

open Step61.Site.Fusion.Spin.Exchange
variable {R C : PairMatrix m m} {ρ : ℕ → ℝ}
theorem J_trace (hu : IsUnit C) (Z Y : EndSpace m) :
    (J C ρ R Z Y).trace = pairing R (auxAdj ρ Z) Y := by
  rw [J,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),Matrix.one_mul]
  rfl

theorem J_linear (hu : IsUnit C) : LinearTrace (J C ρ R) := by
  intro n r A
  have ha : auxA m (∑ y, r y • A y) = ∑ y, r y • auxA m (A y) := by
    ext i j
    by_cases h : i.2 = j.2 <;> simp [auxA,h,Matrix.sum_apply]
  have hb : auxB m (auxAdj ρ (∑ y, r y • A y)) =
      ∑ y, conj (r y) • auxB m (auxAdj ρ (A y)) := by
    ext i j
    by_cases h : i.1 = j.1
    · simp only [auxB,h,ite_true,Matrix.of_apply,auxAdj,adj,Matrix.sum_apply,
        Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,Finset.mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    simp [auxB,h,Matrix.sum_apply]
  simp only [J_trace hu,pairing,ha,hb,Finset.sum_mul,Finset.mul_sum,trace_sum,
    smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem field_coercive (Q : EndSpace m → ℝ) (hq : Continuous Q)
    (hs : ∀ c : ℂ, ∀ G, Q (c • G) = ‖c‖^2 * Q G)
    (hp : ∀ G, G ≠ 0 → 0 < Q G) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (G : EndSpace m) i j, ‖G i j‖^2 ≤ c * Q G := by
  let K := _root_.Metric.sphere (0 : EndSpace m) 1
  have hk : IsCompact K := isCompact_sphere _ _
  have hn (G) (hG : G ∈ K) : G ≠ 0 := by
    intro h
    simp [K,h] at hG
  have he (a : Fin (m+1) × Fin (m+1)) :
      ∃ c : ℝ, ∀ G ∈ K, ‖G a.1 a.2‖^2 / Q G ≤ c := by
    have hc : ContinuousOn (fun G : EndSpace m => ‖G a.1 a.2‖^2 / Q G) K :=
      (show Continuous (fun G : EndSpace m => ‖G a.1 a.2‖^2) by fun_prop).continuousOn.div
        hq.continuousOn (fun G hG => (hp G (hn G hG)).ne')
    obtain ⟨c,hc'⟩ := (hk.image_of_continuousOn hc).bddAbove
    exact ⟨c,fun G hG => hc' (Set.mem_image_of_mem _ hG)⟩
  choose c hc using he
  obtain ⟨B,hB⟩ := (Set.finite_range c).bddAbove
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro G i j
  by_cases hG : G = 0
  · have h₀ : Q 0 = 0 := by simpa using hs 0 0
    simp [hG,h₀]
  let z := (‖G‖:ℂ)⁻¹
  have hz : ‖z‖ = ‖G‖⁻¹ := by simp [z]
  have hg := norm_pos_iff.mpr hG
  have hmem : z • G ∈ K := by
    rw [_root_.Metric.mem_sphere,dist_zero_right,norm_smul,hz,inv_mul_cancel₀ hg.ne']
  have he' := (div_le_iff₀ (hp _ (hn _ hmem))).mp
    ((hc (i,j) _ hmem).trans ((hB (Set.mem_range_self _)).trans (le_max_left B 0)))
  rw [Matrix.smul_apply,norm_smul,mul_pow,hs,mul_left_comm (max B 0)] at he'
  exact le_of_mul_le_mul_left he' (by rw [hz];positivity)

#print axioms J_linear
#print axioms field_coercive
end XXZ.AnnalsGibbs.Product.PassNorm
end
