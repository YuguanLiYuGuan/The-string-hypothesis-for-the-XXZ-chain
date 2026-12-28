import XXZ.Paper93BHSLine

/-! Apply HS.joint_line at an arbitrary base point. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.HR
variable {ι κ E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Z : E → κ → Matrix ι ι ℂ} {W : Matrix ι ι ℂ} {x : ι → κ → ℂ}

theorem joint_line_at (a : E) (ha : ∀ j, AnalyticAt ℂ (fun t => Z t j) a)
    (hc : ∀ᶠ t in 𝓝 a, ∀ j k, Commute (Z t j) (Z t k))
    (hw : IsUnit W.det) (hx : Function.Injective x)
    (hd : ∀ j, Z a j * W = W * Matrix.diagonal (fun i => x i j)) (i : ι) :
    ∃ χ : E → κ → ℂ, AnalyticAt ℂ χ a ∧ χ a = x i ∧
      (∀ᶠ t in 𝓝 a, ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ j, Z t j *ᵥ v = χ t j • v) := by
  let f := fun t : E => a + t
  let g := fun t : E => t - a
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.add analyticAt_id
  have hg : AnalyticAt ℂ g a := analyticAt_id.sub analyticAt_const
  have h₀ : f 0 = a := add_zero a
  have h₁ : g a = 0 := sub_self a
  have ht : Tendsto f (𝓝 0) (𝓝 a) := by simpa only [h₀] using hf.continuousAt.tendsto
  have hu : Tendsto g (𝓝 a) (𝓝 0) := by simpa only [h₁] using hg.continuousAt.tendsto
  obtain ⟨χ,hχ,hχ₀,hv⟩ := HS.joint_line (Z:=Z ∘ f)
    (fun j => (ha j).comp_of_eq hf h₀) (ht.eventually hc) hw hx
    (by rw [Function.comp_apply,h₀]; exact hd) i
  refine ⟨χ ∘ g,hχ.comp_of_eq hg h₁,by rw [Function.comp_apply,h₁,hχ₀],?_⟩
  filter_upwards [hu.eventually hv] with t h
  have he : f (g t) = t := by simp [f,g]
  simpa only [Function.comp_apply,he] using h

end XXZ.Paper93B.HR
