import StringsIX.OppIXOpenWeight
import StringsIX.OppPeriod

/-! Opposite displacements for any fusion dimension D = M+1.
The two fused transfer matrices have arguments u+z/4 and u-z/4.
Their common normalization h₀ h_D is held at u. In the periodic case
b is the twist. In the open case b and g are the two end fields. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Matrix Finset Complex Filter
open scoped Topology
set_option maxHeartbeats 600000

def mult (per : Bool) : ℂ := if per then 1 else 2

def den (per : Bool) (M L : ℕ) (t b g : ℝ) (u : ℂ) : ℂ :=
  if per then Twisted.edge t b L u 0 * Twisted.edge t b L u (M+1)
  else (Ends.mk t b g).edge L u 0 * (Ends.mk t b g).edge L u (M+1)

def fusion (per : Bool) (M L : ℕ) (t b g : ℝ) (v : ℂ) (i : ℕ) : Product.Physical L :=
  if per then Twisted.fused t b L v i M else (Ends.mk t b g).fused L v i M

def spin (per : Bool) (M L : ℕ) (t b g : ℝ) (u z : ℂ) : Product.Physical L :=
  (den per M L t b g u)⁻¹ •
    (fusion per M L t b g (u+z/4) 1 * fusion per M L t b g (u-z/4) 0)

def residual (per : Bool) (M L : ℕ) (t b g : ℝ) (u d : ℂ) : Product.Physical L :=
  derivM (spin per M L t b g u) - (mult per * (L:ℂ) * d) • spin per M L t b g u 0

def spec (per : Bool) (M L : ℕ) (t b g : ℝ) (τ : ℂ → ℂ) (v : ℂ) (i : ℕ) : ℂ :=
  if per then Twisted.spec t b L τ v i (M+1) else (Ends.mk t b g).spec L τ v i (M+1)

def product (per : Bool) (M L : ℕ) (t b g : ℝ) (u : ℂ) (τ : ℂ → ℂ) : ℂ :=
  if per then Twisted.P t b L (M+1) τ u else (Ends.mk t b g).P L (M+1) τ u

def value (per : Bool) (M L : ℕ) (t b g : ℝ) (u : ℂ) (τ : ℂ → ℂ) (z : ℂ) : ℂ :=
  spec per M L t b g τ (u+z/4) 1 * spec per M L t b g τ (u-z/4) 0 / den per M L t b g u

variable {t : ℝ} {u : ℂ}

theorem rn_ne (per : Bool) {L : ℕ} (hL : 0 < L) : mult per * (L:ℂ) ≠ 0 := by
  have hl : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  cases per <;> simp [mult,hl]

theorem scalar_ne (hu : u.re ≠ 0) (M : ℕ) (t : ℝ) :
    Spin.scalar M (anisotropy t) u ≠ 0 := by
  rw [←Twisted.coordinates]
  exact mul_ne_zero ((Twisted.grid t).bulk_ne hu (M+1)) (Step61.Site.Fusion.sinh_off hu)

theorem den_ne (hu : u.re ≠ 0) (per : Bool) (M L : ℕ) (t b g : ℝ) :
    den per M L t b g u ≠ 0 := by
  cases per
  · exact mul_ne_zero ((Ends.mk t b g).edge_ne hu L 0) ((Ends.mk t b g).edge_ne hu L (M+1))
  exact mul_ne_zero (Twisted.edge_ne t b hu L 0) (Twisted.edge_ne t b hu L (M+1))

theorem product_formula (per : Bool) (M L : ℕ) (t b g : ℝ) (u : ℂ) (τ : ℂ → ℂ) :
    product per M L t b g u τ =
      spec per M L t b g τ u 0 * spec per M L t b g τ u 1 / den per M L t b g u := by
  cases per <;> rfl

theorem value_zero (per : Bool) (M L : ℕ) (t b g : ℝ) (u : ℂ) (τ : ℂ → ℂ) :
    General.value per M L t b g u τ 0 = product per M L t b g u τ := by
  rw [General.value,zero_div,add_zero,sub_zero,mul_comm]
  cases per <;> rfl

theorem periodic_spin (M L : ℕ) (t b g : ℝ) (u z : ℂ) :
    spin true M L t b g u z =
      twistPass M L (anisotropy t) u (Spin.scalar M (anisotropy t) u) z b :=
  (periodic_normalized M L t b u z).symm

theorem periodic_error (M L : ℕ) (t b g : ℝ) (u d : ℂ) :
    residual true M L t b g u d =
      ∑ i, twistW M b i •
        Opp.error M L (anisotropy t) u (Spin.scalar M (anisotropy t) u) d 1 i i := by
  rw [residual,mult,ite_eq_left rfl,one_mul,funext (periodic_spin M L t b g u)]
  exact twist_diff_sum ..

theorem open_spin (hn : sinh (I*t) ≠ 0) (hu : u.re ≠ 0) (M L : ℕ) (b g : ℝ) :
    spin false M L t b g u =ᶠ[𝓝 0] series L (anisotropy t) u
      (Spin.scalar M (anisotropy t) u) (edgeWeight (Ends.mk t b g) M u) := by
  rw [anisotropy,mul_comm (t:ℂ) I]
  exact open_reorder (Ends.mk t b g) hn hu M L

theorem spin_diff (hn : sinh (I*t) ≠ 0) (hu : u.re ≠ 0) (per : Bool) (M L : ℕ)
    (b g : ℝ) (x y : Bits L) :
    DifferentiableAt ℂ (fun z => spin per M L t b g u z x y) 0 := by
  cases per
  · apply (series_diff L (anisotropy t) u (Spin.scalar M (anisotropy t) u)
      (edgeWeight_diff (Ends.mk t b g) hu (M:=M)) x y).congr_of_eventuallyEq
    exact (open_spin hn hu M L b g).mono fun _ h => congrArg (fun T : Product.Physical L => T x y) h
  simp only [periodic_spin]
  exact twist_diff ..

theorem open_error (hn : sinh (I*t) ≠ 0) (hu : u.re ≠ 0) (M L : ℕ) (b g : ℝ) (d : ℂ) :
    residual false M L t b g u d =
      ∑ a, insertion L (anisotropy t) u (Spin.scalar M (anisotropy t) u) d
        (edgeWeight (Ends.mk t b g) M u) a := by
  have he := open_spin hn hu M L b g
  let W := series L (anisotropy t) u (Spin.scalar M (anisotropy t) u)
    (edgeWeight (Ends.mk t b g) M u)
  have hd : derivM (spin false M L t b g u) = derivM W := by
    ext x y
    have hx : (fun z => spin false M L t b g u z x y) =ᶠ[𝓝 0] (fun z => W z x y) :=
      he.mono fun _ h => congrArg (fun T : Product.Physical L => T x y) h
    exact hx.deriv_eq
  rw [residual,hd,he.eq_of_nhds]
  exact series_error L (anisotropy t) u (Spin.scalar M (anisotropy t) u) d
    (edgeWeight_diff (Ends.mk t b g) hu (M:=M))

#print axioms XXZ.StringsIX.Resonance.Opp.General.rn_ne
#print axioms XXZ.StringsIX.Resonance.Opp.General.scalar_ne
#print axioms XXZ.StringsIX.Resonance.Opp.General.den_ne
#print axioms XXZ.StringsIX.Resonance.Opp.General.product_formula
#print axioms XXZ.StringsIX.Resonance.Opp.General.value_zero
#print axioms XXZ.StringsIX.Resonance.Opp.General.periodic_spin
#print axioms XXZ.StringsIX.Resonance.Opp.General.periodic_error
#print axioms XXZ.StringsIX.Resonance.Opp.General.open_spin
#print axioms XXZ.StringsIX.Resonance.Opp.General.spin_diff
#print axioms XXZ.StringsIX.Resonance.Opp.General.open_error
end XXZ.StringsIX.Resonance.Opp.General
end
