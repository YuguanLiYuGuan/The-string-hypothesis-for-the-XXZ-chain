import XXZ.Paper93BHNode

/-! Appendix A.2. The angular parameter is changed to δ before differentiating.
The same formula P serves for all sites, all regular angles, and all nodes. -/
noncomputable section
open Complex Filter
open scoped Topology
namespace XXZ.Paper93B.H
open Step33 Step60.Fusion Step37 Step37.FcWronskian Step61.Site Step61.Site.Node Step61.Orbit
  Step61.Chart Step65.Det Step65.Station
variable {n m d : ℕ} {P : Formula n}

theorem choose_read (n : ℕ) : ∃ P : Formula n, UnscaledRead P ∧ Defined P := by
  obtain ⟨P,hr,he⟩ := regular_read n
  exact ⟨P,hr,fun z hu => he z hu.sinh_ne (pivot_all hu)⟩

def slope (P : Formula n) (m : ℕ) (θ : FcSite n) (j : Index n) (g : ℂ → ℂ) : FcMat n :=
  fun i l => deriv (fun t => extended P m θ j (g t) i l) 0

lemma node_op {A : FcMat n} (ha : ∀ i l, ‖A i l‖ ≤ Real.exp (320*n)) :
    ‖Matrix.toEuclideanCLM (𝕜:=ℂ) A‖ ≤ Real.exp (328*n) := by
  refine (op_le (by positivity) ha).trans ?_
  refine (mul_le_mul_of_nonneg_right (dim_exp n) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith

theorem exceptional_all (hr : UnscaledRead P) (hel : Defined P)
    (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = angle d m ∧
    (∀ᶠ t in 𝓝 0, δ m (g t) = t) ∧
    (∀ᶠ t in 𝓝[≠] 0, ∀ θ j, extended P m θ j (g t) = scaled P m θ j (g t)) ∧
    ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) → ∀ j : Index n,
      (∀ i l, AnalyticAt ℂ (fun t => extended P m θ j (g t) i l) 0) ∧
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (extended P m θ j (g 0))‖ ≤ Real.exp (328*n) ∧
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (slope P m θ j g)‖ ≤ Real.exp (328*n) := by
  obtain ⟨g,hg,hg₀,hδ,h₁⟩ := GB.delta_inverse hm hd
  refine ⟨g,hg,hg₀,hδ,?_,?_⟩
  · have hv := hg.continuousAt.tendsto
    rw [hg₀] at hv
    have hb := hv.eventually (Metric.ball_mem_nhds (angle d m) (radius_pos (by omega : 0 < n)))
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds, hδ.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht he ht₀ θ j
    have hne : g t ≠ angle d m := by
      intro ha
      rw [ha,delta_zero (by omega) d] at he
      exact ht₀ he.symm
    rw [dist_eq_norm] at ht
    exact on_regular (hel _ (Node.pivots hm hn hd ht.le hne) θ) m j
  intro θ ht j
  have hv := at_node hr hel hm hn hd h0 h1 ht j
  refine ⟨fun i l => ?_, ?_, node_op (fun i l => ?_)⟩
  · exact (show AnalyticAt ℂ (fun z => extended P m θ j z i l) (g 0) by
      rw [hg₀]; exact (hv i l).1).comp hg
  · rw [hg₀]
    exact node_op (fun i l => (hv i l).2.1)
  · have h' := (hv i l).1.differentiableAt.hasDerivAt.comp_of_eq 0
      hg.differentiableAt.hasDerivAt hg₀.symm
    unfold slope
    change ‖deriv ((fun z => extended P m θ j z i l) ∘ g) 0‖ ≤ _
    rw [h'.deriv,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) h₁).trans (hv i l).2.2

end XXZ.Paper93B.H

