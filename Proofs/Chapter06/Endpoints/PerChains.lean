import AFZOpMatrix
import AFZPeriodic
import Bridge.SixChainIso
import Bridge.SixChainAxis
import Bridge.SixChainPlane

/-! The three bounds use the prescribed frame and eigenvalues at each
length. They need no simplicity of the spectrum. The lifted vector is
a unit vector on the full spin space, so it has a nonzero component. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main LinesAxis Inversion.Reorder Inversion.Reorder.Fusion
open Inversion.Reorder.Fusion.Selection (Fixed)
open Gibbs.Bond (liftVector lift_unit)
open Q.Generic (spinBasis)
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ν Δ α : ℝ} {K : Lines.Rule (π*α)}

private theorem lift_ne {n m : ℕ} (V : Selection.Frame n m) (i : Sector n m) :
    liftVector (spinBasis V i) ≠ 0 := by
  exact norm_ne_zero_iff.mp ((lift_unit (spinBasis V) i).trans_ne one_ne_zero)

theorem cap_R (C : Chains (ruleZ model_rational) ν)
    (Y : EndChart id (fun _ => 1) {0}) (i j : ℕ) (hij : i < j) {a : ℂ} (ha : a.re = 0) :
    Cap Y (fun L => C.e.r*L) (fun L r => rowsR C L r i j) a := by
  have hF : ∀ L, JointZ C.d.per L (C.m L) 0 1 C.d.fst C.d.snd (C.V L) (C.f L) :=
    fun L => (C.ok L).joint
  unfold rowsR Chains.e
  cases hp : C.d.per with
  | false =>
    rw [hp] at hF
    refine Y.cap_op_id (τ := C.f) ?_ hij ha
    exact fun n _ r => ⟨_,lift_ne (C.V n) r,((JointZ.rat hF).1 n r).1⟩
  | true =>
    rw [hp] at hF
    simp only [ends,Lim.Ends.r,Nat.one_mul]
    refine Y.cap_per_id (τ := C.f) ?_ hij ha
    exact fun n _ r => ⟨_,lift_ne (C.V n) r,(JointZ.lin hF n r).1⟩

theorem cap_C (hΔ : 1 < Δ) (C : Chains (ruleZ (model_trigonometric hΔ)) ν)
    (Y : EndChart Complex.sin Complex.cos {x | Real.sin x = 0}) (i j : ℕ) (hij : i < j) {a : ℂ} (ha : a.re = 0) :
    Cap Y (fun L => C.e.r*L) (fun L r => rowsC hΔ C L r i j) a := by
  have hF : ∀ L, JointZ C.d.per L (C.m L) Complex.I (Real.arcosh Δ) C.d.fst C.d.snd (C.V L) (C.f L) :=
    fun L => (C.ok L).joint
  unfold rowsC Chains.e
  cases hp : C.d.per with
  | false =>
    rw [hp] at hF
    refine Y.cap_op_sin (τ := C.f) ?_ hij ha
    exact fun n _ r => ⟨_,lift_ne (C.V n) r,((JointZ.sine (Real.arcosh_pos hΔ) hF).1 n r).1⟩
  | true =>
    rw [hp] at hF
    simp only [ends,Lim.Ends.r,Nat.one_mul]
    refine Y.cap_per_sin (τ := C.f) ?_ hij ha
    exact fun n _ r => ⟨_,lift_ne (C.V n) r,((JointZ.trig (Real.arcosh_pos hΔ) hF).1 n r).1⟩

theorem cap_P (C : Chains (rulePlane K) ν)
    (Y : EndChart Complex.sinh Complex.cosh {0}) (i j : ℕ) (hij : i < j) {a : ℂ} (ha : a.re = 0) :
    Cap Y (fun L => C.e.r*L) (fun L r => rowsP C L r i j) a := by
  have hF : ∀ L, Fixed C.d.per L (C.m L) (π*α) C.d.fst C.d.snd (C.V L) (C.f L) (C.q L) := fun L => K.fixed (C.ok L)
  unfold rowsP Chains.e
  cases hp : C.d.per with
  | false =>
    rw [hp] at hF
    refine Y.cap_op_sinh (τ := C.f) ?_ hij ha
    exact fun n _ r => ⟨_,lift_ne (C.V n) r,(hF n).open_line r⟩
  | true =>
    rw [hp] at hF
    simp only [ends,Lim.Ends.r,Nat.one_mul]
    refine Y.cap_per_sinh (τ := C.f) ?_ hij ha
    exact fun n _ r => ⟨_,lift_ne (C.V n) r,(hF n).periodic_line r⟩

#print axioms cap_R
#print axioms cap_C
#print axioms cap_P
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
