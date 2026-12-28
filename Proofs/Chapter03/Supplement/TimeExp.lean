import AFXWeights
/- 03_gibbs.tex 432–434. Sum the infinite tail before introducing a positive
exponential tilt. The ith summand uses the shift r+(r+i)+3. -/
noncomputable section
open Filter Set
open scoped Topology
namespace XXZ.AnnalsGibbs.TBA.Bridge.Clu

set_option maxHeartbeats 800000
theorem tilted_sum {J : ℝ} (hj : 0 ≤ J) : ∃ (r : ℕ) (c A : ℝ),
    errC J * (2:ℝ)⁻¹ ^ r ≤ gain J / 2 ∧ 0 < c ∧ Real.exp c < 2 ∧
    HasSum (fun i : ℕ => 12 * errC J * (2:ℝ)⁻¹ ^ (r+i) *
      Real.exp c ^ (r+(r+i)+3)) A ∧
    (1 - gain J / 2) * Real.exp c ^ (2*r+2) + A < 1 := by
  obtain ⟨r,hr,A,ha,ht⟩ := gap_radius hj
  let f := fun c : ℝ => 12 * errC J * (2:ℝ)⁻¹ ^ r * Real.exp c ^ (r+r+3) *
    (1 - (2:ℝ)⁻¹ * Real.exp c)⁻¹
  have hs (c : ℝ) (hc : Real.exp c < 2) : HasSum (fun i : ℕ =>
      12 * errC J * (2:ℝ)⁻¹ ^ (r+i) * Real.exp c ^ (r+(r+i)+3)) (f c) := by
    have h := (hasSum_geometric_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ * Real.exp c by positivity)
        (by linarith)).mul_left (12 * errC J * (2:ℝ)⁻¹ ^ r * Real.exp c ^ (r+r+3))
    convert h using 1
    funext i
    rw [show r+(r+i)+3 = r+r+3+i by omega, pow_add _ r i, pow_add _ (r+r+3) i, mul_pow]
    ring
  have h0 := hs 0 (by norm_num)
  simp only [Real.exp_zero, one_pow, mul_one] at h0
  have hf : ContinuousAt (fun c => (1 - gain J / 2) * Real.exp c ^ (2*r+2) + f c) 0 := by
    unfold f
    fun_prop (disch := norm_num)
  have ht0 : (1 - gain J / 2) * Real.exp 0 ^ (2*r+2) + f 0 < 1 := by
    rw [Real.exp_zero, one_pow, mul_one, h0.unique ha]; exact ht
  obtain ⟨c,hc,hc',hc''⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (((Real.continuous_exp.continuousAt.eventually (gt_mem_nhds (show Real.exp 0 < 2 by norm_num))).and
      (hf.eventually (gt_mem_nhds ht0))).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r,c,f c,hr,hc,hc',hs c hc',hc''⟩

#print axioms tilted_sum
end XXZ.AnnalsGibbs.TBA.Bridge.Clu
