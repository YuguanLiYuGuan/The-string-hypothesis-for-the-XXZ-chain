import AnnalsGibbs.NormValid
import AnnalsGibbs.ProductStrict
import Mathlib.Topology.Instances.Irrational

/-! The last quantum integer may vanish. The interior hypotheses
persist near the angle. The compact range of shifts permits a common
neighbourhood for all of them. We then choose an irrational multiple
of π there. For invertibility use the two actual endpoint shifts.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Complex Filter
open scoped Topology Real
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.MetricForm.Line Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 800000

structure Admissible (m : ℕ) (b : Bool) (a y : ℝ) : Prop where
  size : 0 < m
  positive : ∀ j : ℕ, j < m →
    0 < parity b * Real.sin ((j+1:ℝ)*a) * Real.sin ((m-j:ℕ)*a)
  shifted : ∀ k : ℕ, 0 < k → k ≤ m → ∀ z : ℝ, |z| ≤ |y| → Real.sin (z+k*a) ≠ 0

variable {m : ℕ} {b : Bool} {a y : ℝ}

theorem Admissible.near (h : Admissible m b a y) :
    ∀ᶠ u in 𝓝 a, Admissible m b u y := by
  have hp : ∀ᶠ u in 𝓝 a, ∀ j : Fin m,
      0 < parity b * Real.sin ((j.val+1:ℝ)*u) * Real.sin ((m-j.val:ℕ)*u) := by
    apply eventually_all.mpr
    intro j
    have hc : Continuous (fun u : ℝ =>
        parity b * Real.sin ((j.val+1:ℝ)*u) * Real.sin ((m-j.val:ℕ)*u)) := by fun_prop
    exact hc.continuousAt.eventually_const_lt (h.positive j.val j.isLt)
  have hs : ∀ᶠ u in 𝓝 a, ∀ j : Fin m, ∀ z ∈ Set.Icc (-|y|) |y|,
      Real.sin (z+((j.val+1:ℕ):ℝ)*u) ≠ 0 := by
    apply eventually_all.mpr
    intro j
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro z hz
    have hc : Continuous (fun p : ℝ × ℝ => Real.sin (p.2+((j.val+1:ℕ):ℝ)*p.1)) := by
      fun_prop
    exact (hc.continuousAt (x:=(a,z))).eventually_ne
      (h.shifted (j.val+1) (by omega) (by omega) z (abs_le.mpr hz))
  filter_upwards [hp,hs] with u hu hv
  refine ⟨h.size,fun j hj => hu ⟨j,hj⟩,?_⟩
  rintro (_|j) hj hm z hz
  · omega
  exact hv ⟨j,by omega⟩ z (abs_le.mp hz)

theorem Admissible.approx (h : Admissible m b a y) :
    Filter.Frequently (fun a' => Valid m b a' y) (𝓝 a) := by
  intro hn
  have ht : Tendsto (fun u : ℝ => u * π) (𝓝 (a/π)) (𝓝 a) := by
    have hc : Continuous (fun u : ℝ => u * π) := by fun_prop
    simpa only [div_mul_cancel₀ _ Real.pi_ne_zero] using hc.tendsto (a/π)
  obtain ⟨u,hu,hbad,hgood⟩ := dense_irrational.inter_nhds_nonempty (ht.eventually (hn.and h.near))
  refine hbad ⟨?_,hgood.positive,hgood.shifted⟩
  intro k hk _ he
  obtain ⟨l,hl⟩ := Real.sin_eq_zero_iff.mp he
  have hu' : Irrational u := hu
  apply (hu'.natCast_mul hk.ne').ne_int l
  exact mul_right_cancel₀ Real.pi_ne_zero (by rw [mul_assoc,hl])

theorem Admissible.rad_unit (h : Admissible m b a y) : IsUnit (rad m a y) := by
  have hs : sinh (anisotropy a) ≠ 0 := by
    simpa [p] using Recovery.interior_nonzero h.positive 1 one_pos h.size
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro X Y he
  rw [rad,matrix,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at he
  apply (exchange_bijective (M:=m) (N:=m) (r:=anisotropy y) hs _ _).1 he
  · intro j
    have hn := h.shifted (m-j.val) (by omega) (by omega) y le_rfl
    rw [show anisotropy y + m*anisotropy a - j.val*anisotropy a =
        (((y+(m-j.val:ℕ)*a:ℝ):ℂ))*I by
          rw [Nat.cast_sub j.isLt.le]; unfold anisotropy; push_cast; ring,
        sinh_mul_I,←ofReal_sin]
    exact mul_ne_zero (ofReal_ne_zero.mpr hn) I_ne_zero
  · intro j
    have hn := h.shifted (j.val+1) (by omega) (by omega) (-y) (abs_neg _).le
    rw [show anisotropy y - (j.val+1:ℂ)*anisotropy a =
        -((((-y+(j.val+1:ℕ)*a:ℝ):ℂ))*I) by unfold anisotropy; push_cast; ring,
        sinh_neg,sinh_mul_I,←ofReal_sin]
    exact neg_ne_zero.mpr (mul_ne_zero (ofReal_ne_zero.mpr hn) I_ne_zero)

#print axioms Admissible.near
#print axioms Admissible.approx
#print axioms Admissible.rad_unit
end XXZ.AnnalsGibbs.Product.PassNorm
end
