import XXZ.PhaseFourFusionReal
import XXZ.PhaseFourFusionReverse

/-! (5) suffices for the exceptional area estimate without separate
assumptions on a four-point comparison along a rotation. -/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Fusion
open Angles
attribute [local instance] period


def field (x a : ℝ) (θ : CircleAngle) (k : ℤ) :=
  log ((cosh x+cos (score a θ k))/2)

theorem rotation_bound {x : ℝ} (hx : 1 < cosh x) (a : ℝ) (θ : CircleAngle) :
    FourPoints (score a θ) (field x a θ) := by
  obtain ⟨z,hh,hs,ha⟩ := representatives a θ
  have he : field x a θ = height x z := by
    funext i
    rw [field,height,hh,show π*|z i| = |π*z i| by rw [abs_mul,abs_of_pos pi_pos],cos_abs]
  rw [he]
  have h₁ (i j) : Allowed (score a θ) i j → Allowed (size z) i j := by
    simp only [Allowed,size,hh,mul_lt_mul_iff_right₀ pi_pos,imp_self]
  have h₂ (i k j) : Pivot (score a θ) i k j → Pivot (size z) i k j := by
    simp only [Pivot,size,hh,mul_lt_mul_iff_right₀ pi_pos,imp_self]
  have h : Rotation z := ⟨hs,ha⟩
  intro i k j ht hk
  obtain ⟨hl,hr⟩ := h.four hx _ _ _ (h₁ _ _ ht) (h₂ _ _ _ hk)
  exact ⟨fun e he => hl e (h₂ _ _ _ he),fun e he => hr e (h₂ _ _ _ he)⟩

theorem negligible {a x : ℝ} {u : ℕ → ℝ} (hi : Irrational a) (hu : ∀ n, Irrational (u n))
    (hl : Tendsto u atTop (𝓝 a)) (hx : 1 < cosh x) {d : ℤ} (hd : 0 < d)
    {F : ℕ → CircleAngle → Data}
    (hm : ∀ n b, MeasurableSet (failures F (score ∘ u) (fun _ => 1/64) d n b))
    (he : ∀ n b, volume (failures F (score ∘ u) (fun _ => 1/64) d n b) =
      volume (failures F (score ∘ u) (fun _ => 1/64) d n 0))
    (hr : ∀ᵐ θ ∂(volume : Measure CircleAngle), Rates (fun n => F n θ) (score a θ)
      (field x a θ)) :
    Tendsto (fun n => volume.real (failures F (score ∘ u) (fun _ => 1/64) d n 0))
      atTop (𝓝 0) :=
  moving_exceptions hi hu hl hd hm he (H:=field x a)
    (hr.mono fun θ h => ⟨h,rotation_bound hx a θ⟩)

end XXZ.Step70.Fusion
end
