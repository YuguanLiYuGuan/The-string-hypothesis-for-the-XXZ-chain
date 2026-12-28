import StringsIX.AxisTransfer
import StringsIX.AxisCycle

/-! In a fixed magnetization sector, form each F matrix by the
second order recurrence from the one-step transfer matrix. The
only divisors in this definition are the lower TQ coefficients.
In particular no inverse of A or of a Baxter operator is used. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 650000
namespace Model
variable (c : Model)

def fused (z : ℂ × ℂ) (i n : ℕ) : c.Mat :=
  (Nat.rec (motive:=fun _ => c.Mat × c.Mat)
    (0,c.h z i • (1:c.Mat))
    (fun j p => (p.2,(c.lower z (i+j))⁻¹ •
      (c.T z (i+j) * p.2 - c.upper z (i+j) • p.1))) n).1

theorem fused_zero (z : ℂ × ℂ) (i : ℕ) : c.fused z i 0 = 0 := rfl
theorem fused_one (z : ℂ × ℂ) (i : ℕ) : c.fused z i 1 = c.h z i • (1:c.Mat) := rfl
theorem fused_step (z : ℂ × ℂ) (i j : ℕ) :
    c.fused z i (j+2) = (c.lower z (i+j))⁻¹ •
      (c.T z (i+j) * c.fused z i (j+1) - c.upper z (i+j) • c.fused z i j) := rfl

theorem a_fused (i n : ℕ) (l m : c.Site) :
    AnalyticAt ℂ (fun z => c.fused z i n l m) 0 := by
  induction n using Nat.twoStepInduction generalizing l m with
  | zero => simp only [fused_zero,Matrix.zero_apply]; exact analyticAt_const
  | one =>
    simp only [fused_one]
    exact (c.a_h i).mul analyticAt_const
  | more j h0 h1 =>
    simp only [fused_step]
    exact ((c.a_lower (i+j)).inv (c.lower_ne (i+j))).mul
      ((Finset.analyticAt_fun_sum _ fun k _ => (c.a_T (i+j) l k).mul (h1 k m)).sub
        ((c.a_upper (i+j)).mul (h0 l m)))

theorem action {z : ℂ × ℂ} {x : c.Site → ℂ} {τ : ℕ → ℂ}
    (h : ∀ j, c.T z j *ᵥ x = τ j • x) (i n : ℕ) :
    c.fused z i n *ᵥ x =
      value (c.h z) τ (c.upper z) (c.lower z) i n • x := by
  induction n using Nat.twoStepInduction with
  | zero => rw [fused_zero,zero_mulVec,value_zero,zero_smul]
  | one => rw [fused_one,smul_mulVec,one_mulVec,value_one]
  | more j h0 h1 =>
    rw [fused_step,smul_mulVec,sub_mulVec,← mulVec_mulVec,h1,mulVec_smul,h,
      smul_mulVec,h0,value_step,smul_smul,smul_smul,← sub_smul,smul_smul]
    rw [div_eq_inv_mul,mul_comm (τ (i+j))]

def A (z : ℂ) := c.fused (0,z) 0 c.s
def Bstar := c.fused 0 1 c.s
def C (z : ℂ) := c.fused (0,z) 1 (c.s-1)
def D (z : ℂ × ℂ) := c.fused z 0 (c.s+1)
def leading (κ : ℂ) := c.omega * horizontal c.base κ * c.root κ
def M (κ : ℂ) := (c.leading κ)⁻¹ • (c.D (κ,-κ) - c.fused (κ,-κ) 1 (c.s-1))

def op := Resonance.N (c.A 0) c.Bstar (c.C 0) (derivM c.A) (derivM c.C) (derivM c.M)
  (c.h 0 0) (c.h 0 c.s) c.omega (logSlope c.base) c.lambda c.m

theorem a_A (l m : c.Site) : AnalyticAt ℂ (fun z => c.A z l m) 0 :=
  (c.a_fused 0 c.s l m).comp_of_eq (f:=fun z : ℂ => (0,z)) (by fun_prop) rfl

theorem a_C (l m : c.Site) : AnalyticAt ℂ (fun z => c.C z l m) 0 :=
  (c.a_fused 1 (c.s-1) l m).comp_of_eq (f:=fun z : ℂ => (0,z)) (by fun_prop) rfl

theorem a_leading : AnalyticAt ℂ c.leading 0 := (analyticAt_const.mul c.a_base).mul c.a_root

theorem leading_ne : c.leading 0 ≠ 0 :=
  mul_ne_zero (mul_ne_zero c.omega_ne (c.h_ne 0)) (by rw [c.root_zero]; exact one_ne_zero)

theorem a_M (l m : c.Site) : AnalyticAt ℂ (fun κ => c.M κ l m) 0 := by
  have hm (i n : ℕ) : AnalyticAt ℂ (fun κ : ℂ => c.fused (κ,-κ) i n l m) 0 :=
    (c.a_fused i n l m).comp_of_eq (f:=fun z : ℂ => (z,-z)) (by fun_prop) (by simp)
  simp only [M,D]
  exact (c.a_leading.inv c.leading_ne).mul ((hm 0 (c.s+1)).sub (hm 1 (c.s-1)))

#print axioms XXZ.StringsIX.Resonance.Model.a_fused
#print axioms XXZ.StringsIX.Resonance.Model.action
#print axioms XXZ.StringsIX.Resonance.Model.a_A
#print axioms XXZ.StringsIX.Resonance.Model.a_C
#print axioms XXZ.StringsIX.Resonance.Model.a_M
end Model
end XXZ.StringsIX.Resonance
end
