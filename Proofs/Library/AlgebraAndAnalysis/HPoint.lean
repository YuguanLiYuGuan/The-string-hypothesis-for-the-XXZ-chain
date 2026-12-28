import XXZ.Paper93BHCoordinate
import XXZ.Paper93BHRDiagonal

/-! A.3 at a regular imaginary parameter. Apply the inverse column
estimate to the joint eigenvalue after moving the sites. -/
noncomputable section
open Complex Matrix Filter
open scoped Topology
namespace XXZ.Paper93B.H
open Step33 Step34 Step37 Step37.FcWronskian Step61.Site Step61.Chart Step61.Orbit Step65.Det
  Step65.Station
variable {n : ℕ} {P : Formula n} {α c : ℂ}
set_option maxHeartbeats 1400000

def Estimate (Z : FcSite n → Index n → FcMat n) (w : Index n → ℂ) (r : ℝ) :=
  ∀ k : Index n, ∃ y : Index n → ℂ, Realizes Z k w y ∧
    ∀ (j : Index n) (K : ℝ), (∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) →
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (Z θ j)‖ ≤ K) →
      ‖y j‖ ≤ K / r^(fcDirectionDegree k)

theorem estimate_mono {r r' : ℝ} {Z : FcSite n → Index n → FcMat n}
    {w : Index n → ℂ} (h : Estimate Z w r) (hr : 0 < r') (hle : r' ≤ r) :
    Estimate Z w r' := by
  intro k
  obtain ⟨y,hy,hb⟩ := h k
  refine ⟨y,hy,fun j K hK => (hb j K hK).trans ?_⟩
  exact div_le_div_of_nonneg_left ((norm_nonneg _).trans (hK 0 (by simp))) (by positivity)
    (pow_le_pow_left₀ hr.le hle _)

theorem ordinary (hr : UnscaledRead P) (hel : Defined P) (hp : Pivots n α)
    (hi : α.re = 0) {R : ℝ} (hR : 0 < R) (hc : Step61.Site.Station.Curves P α R)
    {χ : FcSite n → Index n → ℂ} (hχ : ContinuousAt χ 0)
    (hl : ∀ᶠ θ in 𝓝 0, IsLine (recovered P (α,θ)) (χ θ)) :
    Estimate (fun θ => recovered P (α,θ)) (χ 0) (R/2) := by
  intro k
  obtain ⟨_,ζ,_,θ,ha,hz,ht,_⟩ := fcDirections k
  obtain ⟨v,hv,hh⟩ := hl.self_of_nhds
  have hu := hel _ hp
  obtain ⟨B,hB⟩ := finite_bound hr hu hp hi
  obtain ⟨y,hy⟩ := (component hr hu hp hi hR hc hv hh k k (fun θ hs => hB θ hs k)).1.2
    (Pi.single k 1)
  refine ⟨y,?_,fun j K hK => (component hr hu hp hi hR hc hv hh k j hK).2 _ hy⟩
  have hh' : Tendsto θ (𝓝 0) (𝓝 0) := by simpa only [hz] using ha.continuousAt.tendsto
  have hχ' : ContinuousAt (χ ∘ θ) 0 := hχ.comp_of_eq ha.continuousAt hz
  have hχ₀ : (χ ∘ θ) 0 = χ 0 := by simp only [Function.comp_apply,hz]
  exact realize ha.continuousAt hz ht hχ₀ (hh'.eventually hl)
    (along_curve hr hel hp hi hv hh k hy hχ' hχ₀ ht (hh'.eventually hl))

theorem IsLine.cancel {Z : Index n → FcMat n} {x : Index n → ℂ} (hc : c ≠ 0)
    (h : IsLine (scaleMatrix n c Z) x) :
    IsLine Z (unscaled n c⁻¹ x) := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨v,hv,fun j => ?_⟩
  have hh := he j
  rw [unscaled_apply]
  rcases j with j|j
  · simpa [scaleMatrix] using hh
  · simp only [scaleMatrix,Sum.elim_inr,smul_mulVec] at hh
    rw [Sum.elim_inr,mul_smul,←hh,inv_smul_smul₀ hc]

theorem unscaled_cont (c : ℂ) : Continuous (unscaled n c) := by
  exact (unscaled n c).continuous_of_finiteDimensional

end XXZ.Paper93B.H

