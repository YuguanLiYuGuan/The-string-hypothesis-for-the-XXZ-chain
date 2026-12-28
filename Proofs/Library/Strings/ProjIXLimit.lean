import StringsIX.ProjIXPower
import Mathlib.Tactic.Abel

/-! The logarithmic factor from projecting onto the extra site.
Only the residual power at zero needs a spectral estimate. -/
noncomputable section
namespace XXZ.StringsIX.Projected
open Filter
open scoped Topology
set_option maxHeartbeats 430000
variable {R α : Type} [NormedRing R] {l : Filter α} {a b : R}

theorem split_identity (h : a*(a-b) = a-b) (n : ℕ) :
    a^n * (1-b) = a-b + (1-a)*b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' a,mul_assoc,ih,mul_add,h,pow_succ' b]
    have hh : a*(1-a) = (1-a)*b := by
      rw [mul_sub] at h
      rw [mul_sub,mul_one,sub_mul,one_mul,sub_eq_iff_eq_add.mp h]
      abel
    rw [← mul_assoc a,hh,mul_assoc]

variable [CompleteSpace R]
theorem projected_limit {A B : α → R}
    (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b))
    (he : ∀ᶠ p in l, A p * (A p - B p) = A p - B p)
    (h0 : Tendsto (fun n : ℕ => b^n) atTop (𝓝 0))
    {N : α → ℕ} (hn : Tendsto N l atTop) :
    Tendsto (fun p => A p ^ N p) l (𝓝 ((a-b)*Ring.inverse (1-b))) := by
  have hu := invert_one h0
  have hsub : Tendsto (fun p => 1-B p) l (𝓝 (1-b)) := tendsto_const_nhds.sub hb
  have ho : ∀ᶠ p in l, IsUnit (1 - B p) :=
    hsub.eventually (Units.isOpen.eventually_mem hu)
  have hi : ContinuousAt Ring.inverse (1-b) := by
    obtain ⟨u,hu⟩ := hu
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  have ht := ((ha.sub hb).add ((tendsto_const_nhds (x:=(1:R)) |>.sub ha).mul
    (joint_power hb h0 hn))).mul (hi.tendsto.comp hsub)
  rw [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [he,ho] with p hp hp'
  change (A p - B p + (1-A p)*B p^N p)*Ring.inverse (1-B p) = _
  rw [← split_identity hp,mul_assoc,Ring.mul_inverse_cancel _ hp',mul_one]

#print axioms split_identity
#print axioms projected_limit
end XXZ.StringsIX.Projected
end
