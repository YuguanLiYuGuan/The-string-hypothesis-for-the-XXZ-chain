import XXZ.PhaseFourHardyMat
import XXZ.PhaseFourSiteCircle

/-! The cyclic cover provided by the actual site intertwiners. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)


local notation "⟪" x ", " y "⟫" => inner ℂ x y


open Step33 Step37 Step37.FcWronskian Step61.Site.Station
open scoped Matrix.Norms.Operator
open Matrix Metric
variable {n d : ℕ} {R : ℝ} {a : T}
local notation "ρ" => Matrix.toEuclideanCLM (n:=Word n) (𝕜:=ℂ)
local notation "F" => EuclideanSpace ℂ (Word n)
variable {M : ℂ → Index n → FcMat n} {V B : ℂ → FcMat n} {ζ : ℂ}

theorem power (ha : fourier 1 a = ζ) (hR : 0 < R)
    (hv : AnalyticOnNhd ℂ V (closedBall 0 R)) (x : Loop F) (k : ℕ) :
    ∀ᵐ t ∂μ, ((generator a (spin hR hv))^k) x (t+k • a) = ρ (step ζ V k (z R t)) (x t) := by
  induction k with
  | zero =>
    rw [pow_zero]
    filter_upwards with t
    rw [zero_smul,add_zero,Step61.Site.Station.step,map_one]
    rfl
  | succ k ih =>
    rw [pow_succ']
    let Q := generator a (spin hR hv)
    filter_upwards [ih,(measurePreserving_add_right μ (k • a)).quasiMeasurePreserving.ae
      (gen_step a (spin hR hv) ((Q^k) x))] with t h g
    rw [succ_nsmul,← add_assoc]
    refine g.trans ?_
    have hz : z R (t+k • a) = ζ^k*z R t := by
      rw [z_add,add_fourier,←pow_fourier,ha]
    change spin hR hv (t+k • a) (((generator a (spin hR hv))^k) x (t+k • a)) = _
    rw [h,spin_eq,hz,Step61.Site.Station.step,map_mul]
    rfl

theorem cyclic (ha : fourier 1 a = ζ) (hR : 0 < R)
    (hc : Step61.Site.Station.Circle d ζ R M V B) :
    (generator a (spin hR hc.analyticV))^d = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  have hp := period (a:=a) (d:=d) (by rw [ha]; exact hc.primitive)
  filter_upwards [power ha hR hc.analyticV x d] with t h
  rw [hp,add_zero,hc.period _ (z_mem hR t),map_one] at h
  exact h

theorem cover (hd : 0 < d) (ha : fourier 1 a = ζ) (hR : 0 < R)
    (hc : Step61.Site.Station.Circle d ζ R M V B) :
    Cycle d a (spin hR hc.analyticV) (spin hR hc.analyticB) := by
  have hb := spin_unit hR hc.analyticB hc.unitB
  refine ⟨hd,by rw [ha];exact hc.primitive,cyclic ha hR hc,
    move_preserves _ hR hc.analyticV hc.zeroV,spin_preserves hR hc.analyticB hc.zeroB,
    hb.1,hb.2,?_,?_⟩
  · intro t
    rw [spin_eq,spin_eq,z_neg,←map_star]
    exact congrArg ρ (by
      have h := hc.self _ (z_mem hR (-t))
      rw [z_neg,starRingEnd_self_apply] at h
      exact h)
  · intro t
    simp only [spin_eq,z_neg,z_add,ha,←map_star,←map_mul]
    exact congrArg ρ (hc.compatible _ (z_mem hR t))

end XXZ.Step65.Hardy
end
