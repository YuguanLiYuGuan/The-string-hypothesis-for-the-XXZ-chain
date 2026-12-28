import XXZ.PhaseFourFusionEstimates
import XXZ.PhaseFourFusionMovement

/-! Step 70 (5) ⇒ negligible exceptional sets, also for moving angle.
Every finite comparison is made in its actual orientation. -/
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace XXZ.Step70.Fusion
open Angles
local instance circlePositive : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

lemma Strip.transport {i j : ℤ} {F : Data} {x y : ℤ → ℝ} {δ : ℝ}
    (h : Strip F x δ i j) (hc : ∀ a ∈ Finset.Icc i j, ∀ b ∈ Finset.Icc i j,
      y a < y b → x a < x b) :
    Strip F y δ i j := by
  have ha (a b) (hi : i ≤ a) (hj : b ≤ j) (hu : Allowed y a b) : Allowed x a b := by
    refine ⟨hu.1,?_⟩
    intro k hk hl
    obtain ⟨h₁,h₂⟩ := hu.2 k hk hl
    have hm := hk.trans hl
    exact ⟨hc a (Finset.mem_Icc.mpr ⟨hi,by omega⟩) k
      (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) h₁,
      hc b (Finset.mem_Icc.mpr ⟨by omega,hj⟩) k
      (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) h₂⟩
  have hp (a k b) (hi : i ≤ a) (hj : b ≤ j) (ht : Pivot y a k b) : Pivot x a k b := by
    obtain ⟨h₁,h₂,hu⟩ := ht
    refine ⟨h₁,h₂,fun c h₃ h₄ hn => ?_⟩
    exact hc k (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) c
      (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (hu c h₃ h₄ hn)
  exact ⟨h.small,h.regular,fun a b hi hj hu => h.product a b hi hj (ha a b hi hj hu),
    fun a k b hi hj hu ht => h.left a k b hi hj (ha a b hi hj hu) (hp a k b hi hj ht),
    fun a k b hi hj hu ht => h.right a k b hi hj (ha a b hi hj hu) (hp a k b hi hj ht)⟩

lemma Rates.stable {F : ℕ → Data} {x H : ℤ → ℝ} {y : ℕ → ℤ → ℝ} (h : Rates F x H)
    (hg : FourPoints x H) (hy : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)))
    (i j : ℤ) : ∀ᶠ n in atTop, Strip (F n) (y n) (1/64) i j := by
  have hc : ∀ᶠ n in atTop, ∀ a ∈ Finset.Icc i j, ∀ b ∈ Finset.Icc i j,
      y n a < y n b → x a < x b := by
    rw [Filter.eventually_all_finset]
    intro a _
    rw [Filter.eventually_all_finset]
    intro b _
    rcases lt_trichotomy (x a) (x b) with hab|hab|hab
    · exact Eventually.of_forall fun _ _ => hab
    · rw [h.inj hab];simp
    · filter_upwards [Filter.Tendsto.eventually_lt (hy b) (hy a) hab]
        with n hn h' using (hn.not_ge h'.le).elim
  filter_upwards [h.fixed_strip hg i j (by norm_num : (0:ℝ)<1/64) le_rfl,hc]
    with n hn hcn using hn.transport hcn

lemma score_continuous (θ : CircleAngle) (k : ℤ) : Continuous (fun a => score a θ k) := by
  unfold score
  have h : Continuous turn :=
    (AddCircle.continuous_mk' _).comp (show Continuous fun r : ℝ => 2*π*r by fun_prop)
  exact (continuous_const.add (h.const_smul k)).norm

theorem moving_exceptions {a : ℝ} {u : ℕ → ℝ} (hi : Irrational a) (hu : ∀ n, Irrational (u n))
    (hl : Tendsto u atTop (𝓝 a)) {d : ℤ} (hd : 0 < d)
    {F : ℕ → CircleAngle → Data} {H : CircleAngle → ℤ → ℝ}
    (hm : ∀ n b, MeasurableSet (failures F (score ∘ u) (fun _ => 1/64) d n b))
    (he : ∀ n b, volume (failures F (score ∘ u) (fun _ => 1/64) d n b) =
      volume (failures F (score ∘ u) (fun _ => 1/64) d n 0))
    (hr : ∀ᵐ θ ∂(volume : Measure CircleAngle), Rates (fun n => F n θ) (score a θ) (H θ) ∧
      FourPoints (score a θ) (H θ)) :
    Tendsto (fun n => volume.real (failures F (score ∘ u) (fun _ => 1/64) d n 0))
      atTop (𝓝 0) := by
  have hc (θ : CircleAngle) (k : ℤ) := (score_continuous θ k).continuousAt.tendsto.comp hl
  have ha : ∀ᵐ θ ∂(volume : Measure CircleAngle), ∀ n, Geometry (score (u n) θ) :=
    ae_all_iff.mpr fun n => score_generic (hu n)
  apply moving_area hd hm he (score_generic hi) (Eventually.of_forall hc)
  · filter_upwards [ha] with θ h using Eventually.of_forall fun n => (h n).1
  filter_upwards [hr] with θ h using fun i j _ => h.1.stable h.2 (hc θ) i j

end XXZ.Step70.Fusion
end
