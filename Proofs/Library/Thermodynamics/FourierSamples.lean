import XXZ.PhaseFourFourierMoment
import XXZ.PhaseFourGAngleUnique
import XXZ.PhaseFourFusionInvariant

/-! Passing from relations on the rotating strip to individual angular
coefficients. The reference sequence may have a different degree. -/
noncomputable section
open MeasureTheory Filter Real Polynomial
open scoped Topology ENNReal
namespace XXZ.Step70.Harmonic
open Angles Fusion
attribute [local instance] period

def half (a : ℝ) := ((π*a : ℝ):CircleAngle)
def prefactor (m : ℕ) (a : ℝ) :=
  -(fourier (m:ℤ) (half a)-fourier (m:ℤ) (-half a))/(4*m)

lemma prefactor_cont (m : ℕ) : Continuous (prefactor m) := by
  unfold prefactor half
  fun_prop

lemma prefactor_ne {a : ℝ} (hi : Irrational a) {m : ℕ} (hm : 0 < m) :
    prefactor m a ≠ 0 := by
  refine div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr fun he => ?_)) (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hm.ne'))
  rw [fourier_apply,fourier_apply] at he
  have h₁ := AddCircle.injective_toCircle Real.two_pi_pos.ne' (Subtype.ext he)
  simp only [natCast_zsmul, smul_neg] at h₁
  have hs : stepRotation a = half a + half a := by
    unfold stepRotation half
    rw [← AddCircle.coe_add,show 2*π*a=π*a+π*a by ring]
  have hh : m • stepRotation a = (0:ℕ) • stepRotation a := by
    rw [hs,smul_add,zero_smul];exact eq_neg_iff_add_eq_zero.mp h₁
  exact hm.ne' (injective_orbit hi hh)

structure Samples where
  P : ℕ → ℂ[X]
  n : ℕ → ℕ
  u : ℕ → ℝ
  monic : ∀ i, (P i).Monic
  bound : ∀ i, (P i).natDegree ≤ n i

namespace Samples
variable (s : Samples)

def roots (i : ℕ) := empirical (s.n i) (lifts (s.P i))
def vals (x : ℝ) (θ : CircleAngle) (i : ℕ) :=
  let d := physical (s.n i) (s.P i) x (s.u i) θ
  rlog (s.n i) (d.r 0) - rlog (s.n i) (d.l 0)
def seriesSum (x : ℝ) (i : ℕ) := FourierSum (lifts (s.P i)) (s.n i) x (half (s.u i))

theorem off : ∀ᵐ x : ℝ, ∀ i, Off x (s.P i) := by
  rw [ae_all_iff]
  intro i
  classical
  unfold Off
  let q := (lifts (s.P i)).toFinset
  have ht : ∀ᵐ x : ℝ, ∀ w ∈ q, x ≠ w.1 :=
    (ae_ball_iff q.countable_toSet).mpr fun w _ => by rw [ae_iff];simp
  simpa only [q,Multiset.mem_toFinset] using ht

lemma vals_eq {x : ℝ} (h : ∀ i, Off x (s.P i)) (θ : CircleAngle) (i : ℕ) :
    (s.vals x θ i:ℂ) = s.seriesSum x i θ := by
  simpa only [half,seriesSum,vals,physical_l,physical_r,zero_smul,add_zero] using
    polynomial_log (s.monic i) (h i) θ (half (s.u i)) (s.n i)

lemma limits {x a : ℝ} {μ : FiniteMeasure Cylinder}
    (h : ∀ i, Off x (s.P i)) (hu : Tendsto s.u atTop (𝓝 a))
    (hw : Tendsto s.roots atTop (𝓝 μ)) (m : ℕ) :
    Tendsto (fun i => fourierCoeff (s.seriesSum x i) (m:ℤ)) atTop
      (𝓝 (prefactor m a * moment μ m x)) :=
  (((prefactor_cont m).continuousAt.tendsto.comp hu).mul (tendsto_moment hw m x)).congr'
    (Eventually.of_forall fun i => (FourierSum_coeff (h i) (s.n i) (half (s.u i)) m).symm)

end Samples
end XXZ.Step70.Harmonic
end
