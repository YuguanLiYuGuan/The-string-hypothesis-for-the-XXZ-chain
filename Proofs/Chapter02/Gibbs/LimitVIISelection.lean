import AnnalsGibbs.LimitVIIResult
import AnnalsGibbs.LimitVIIRational

/-! Local projective charts in the two conventions of the paper.
For real trigonometric parameters, the boundary denominator is
nonzero exactly when the anisotropy parameter is nonzero. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
set_option maxHeartbeats 850000
variable {L M : ℕ} {l : List (Fin L)}

theorem trig_denominator (a : ℝ) : s I (I*a) ≠ 0 ↔ a ≠ 0 := by
  rw [s_I,mul_comm I,sin_mul_I,← ofReal_sinh]
  rw [mul_ne_zero_iff,ofReal_ne_zero,Real.sinh_ne_zero,and_iff_left I_ne_zero]

theorem rat_denominator : s 0 (I*↑(1:ℝ)) ≠ 0 := by simp [s_zero]

variable {x : ℝ} {a g h φ : ℝ → ℝ} {τ : ℝ → ℂ → ℂ}

theorem trig_periodic_branch (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (ha : AnalyticAt ℝ a x) (hφ : AnalyticAt ℝ φ x)
    (hloc : ∀ᶠ r in 𝓝 x, ∃ v : Sector L M → ℂ, v ≠ 0 ∧
      ∀ u, periodicTransfer M l I (a r) (φ r) u *ᵥ v = τ r u • v)
    (hev : ∀ᶠ r in 𝓝 x, ∀ u, AnalyticAt ℝ (fun t => τ t u) r) :
    ∃ (j : Fin (M+1)) (q : ℝ → Fin (M+1) → ℂ), ∀ᶠ r in 𝓝 x,
      AnalyticAt ℝ q r ∧ q r j = 1 ∧ q r ∈ closure (products M I) ∧
      (Q.periodic L M sin cos (τ r) (I*a r) (twist (φ r))).RealSolution (q r) := by
  obtain ⟨j,q,hq⟩ := periodic_branch (z := fun _ => I) (τ := τ) hl hall analyticAt_const ha hφ
    (.of_forall fun _ => Or.inr conj_I) hloc hev
  rw [s_I,c_I] at hq
  exact ⟨j,q,hq.mono fun r h => ⟨h.1,h.2.1,products_closure I _,h.2.2⟩⟩

theorem trig_open_branch (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (ha : AnalyticAt ℝ a x) (hg : AnalyticAt ℝ g x) (hh : AnalyticAt ℝ h x) (hn : a x ≠ 0)
    (hloc : ∀ᶠ r in 𝓝 x, ∃ v : Sector L M → ℂ, v ≠ 0 ∧
      ∀ u, openTransfer M l I (a r) (g r) (h r) u *ᵥ v = τ r u • v)
    (hev : ∀ᶠ r in 𝓝 x, ∀ u, AnalyticAt ℝ (fun t => τ t u) r) :
    ∃ (j : Fin (M+1)) (q : ℝ → Fin (M+1) → ℂ), ∀ᶠ r in 𝓝 x,
      AnalyticAt ℝ q r ∧ q r j = 1 ∧
      (Q.openEnds L M sin cos (τ r) (I*a r) (g r) (h r)).RealSolution (q r) := by
  simpa only [s_I,c_I] using open_branch (z := fun _ => I) (τ := τ)
    hl hall analyticAt_const ha hg hh ((trig_denominator _).mpr hn)
    (.of_forall fun _ => Or.inr conj_I) hloc hev

theorem rat_periodic_branch (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hφ : AnalyticAt ℝ φ x)
    (hloc : ∀ᶠ r in 𝓝 x, ∃ v : Sector L M → ℂ, v ≠ 0 ∧
      ∀ u, periodicTransfer M l 0 1 (φ r) u *ᵥ v = τ r u • v)
    (hev : ∀ᶠ r in 𝓝 x, ∀ u, AnalyticAt ℝ (fun t => τ t u) r) :
    ∃ (j : Fin (M+1)) (q : ℝ → Fin (M+1) → ℂ), ∀ᶠ r in 𝓝 x,
      AnalyticAt ℝ q r ∧ q r j = 1 ∧ q r ∈ closure (products M 0) ∧
      (Q.periodic L M id (fun _ => 1) (τ r) I (twist (φ r))).RealSolution (q r) := by
  obtain ⟨j,q,hq⟩ := periodic_branch (z := fun _ => 0) (a := fun _ => 1) (τ := τ)
    hl hall analyticAt_const analyticAt_const hφ (.of_forall fun _ => Or.inl (map_zero _)) hloc hev
  simp only [s_zero,c_zero,ofReal_one,mul_one] at hq
  exact ⟨j,q,hq.mono fun r h => ⟨h.1,h.2.1,products_closure 0 _,h.2.2⟩⟩

theorem rat_open_branch (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hg : AnalyticAt ℝ g x) (hh : AnalyticAt ℝ h x)
    (hloc : ∀ᶠ r in 𝓝 x, ∃ v : Sector L M → ℂ, v ≠ 0 ∧
      ∀ u, openTransfer M l 0 1 (g r) (h r) u *ᵥ v = τ r u • v)
    (hev : ∀ᶠ r in 𝓝 x, ∀ u, AnalyticAt ℝ (fun t => τ t u) r) :
    ∃ (j : Fin (M+1)) (q : ℝ → Fin (M+1) → ℂ), ∀ᶠ r in 𝓝 x,
      AnalyticAt ℝ q r ∧ q r j = 1 ∧
      (Q.openEnds L M id (fun _ => 1) (τ r) I (g r) (h r)).RealSolution (q r) := by
  simpa only [s_zero,c_zero,ofReal_one,mul_one] using
    open_branch (z := fun _ => 0) (a := fun _ => 1) (τ := τ) hl hall
      analyticAt_const analyticAt_const hg hh rat_denominator
      (.of_forall fun _ => Or.inl (map_zero _)) hloc hev

#print axioms trig_denominator
#print axioms rat_denominator
#print axioms trig_periodic_branch
#print axioms trig_open_branch
#print axioms rat_periodic_branch
#print axioms rat_open_branch
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
end
