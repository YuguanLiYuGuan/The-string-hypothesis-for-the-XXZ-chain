import AnnalsGibbs.NormMetric

/-! Coercivity persists locally, uniformly in the output coordinate. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

open Filter Line
open scoped Topology
variable {X : Type} [TopologicalSpace X]

theorem field_near (Q : X → EndSpace m → ℝ) (s : X)
    (hq : Continuous (fun p : X × EndSpace m => Q p.1 p.2))
    (hs : ∀ z, ∀ c : ℂ, ∀ G, Q z (c • G) = ‖c‖^2 * Q z G)
    (hp : ∀ G, G ≠ 0 → 0 < Q s G) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ z in 𝓝 s, ∀ (G : EndSpace m) i j, ‖G i j‖^2 ≤ c * Q z G := by
  let K := _root_.Metric.sphere (0 : EndSpace m) 1
  have hk : IsCompact K := isCompact_sphere _ _
  have hn (G) (hG : G ∈ K) : G ≠ 0 := by
    intro h
    simp [K,h] at hG
  have hc := hq.comp ((show Continuous (fun _ : EndSpace m => s) from continuous_const).prodMk
    continuous_id)
  obtain ⟨c,hc',he⟩ := field_coercive (Q s) hc (hs s) hp
  have hi (i j : Fin (m+1)) :
      ∀ᶠ z in 𝓝 s, ∀ G ∈ K, ‖G i j‖^2 < (c+1) * Q z G := by
    apply hk.eventually_forall_of_forall_eventually
    intro G hG
    have ha : Continuous (fun p : X × EndSpace m => ‖p.2 i j‖^2) := by fun_prop
    apply (isOpen_lt ha ((continuous_const (y:=c+1)).mul hq)).eventually_mem
    change ‖G i j‖^2 < (c+1) * Q s G
    rw [add_mul,one_mul]
    exact lt_add_of_le_of_pos (he G i j) (hp G (hn G hG))
  refine ⟨c+1,by positivity,?_⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hi i))] with z hstep G i j
  by_cases hG : G = 0
  · have h₀ : Q z 0 = 0 := by simpa using hs z 0 0
    simp [hG,h₀]
  let r := (‖G‖:ℂ)⁻¹
  have hz : ‖r‖ = ‖G‖⁻¹ := by simp [r]
  have hg := norm_pos_iff.mpr hG
  have hmem : r • G ∈ K := by
    rw [_root_.Metric.mem_sphere,dist_zero_right,norm_smul,hz,inv_mul_cancel₀ hg.ne']
  have hh := (hstep i j _ hmem).le
  rw [Matrix.smul_apply,norm_smul,mul_pow,hs,mul_left_comm (c+1)] at hh
  exact le_of_mul_le_mul_left hh (by rw [hz];positivity)

#print axioms field_near
end XXZ.AnnalsGibbs.Product.PassNorm
end
