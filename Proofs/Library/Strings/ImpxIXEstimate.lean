import StringsIX.SpinImpCompact
import StringsIX.CompactIXCited
import AnnalsGibbs.GibbsLocality

/-! For a local perturbation X of K consider exp(-t K) V exp(t (K + X)).
The derivative replaces V by [V,K] + V X. This version of
AnnalsGibbs.GibbsLocality works on the space with the extra spin,
with distinct, possibly non-selfadjoint, left and right generators. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Filter Matrix
open Gibbs XXZ.StringsIX.Resonance.Model
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open NormedSpace Set
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {C : ℝ} {K H : Square I ℂ}

def act (K H V : Square I ℂ) (u : ℝ) :=
  NormedSpace.exp (u • (-K)) * V * NormedSpace.exp (u • H)

theorem act_deriv (K H V : Square I ℂ) (u : ℝ) :
    HasDerivAt (act K H V) (act K H (V * H - K * V) u) u := by
  let : NormedAlgebra ℚ (Square I ℂ) := .restrictScalars ℚ ℂ _
  have hd := ((hasDerivAt_exp_smul_const (-K) u).mul_const V).mul
    (hasDerivAt_exp_smul_const' H u)
  unfold act
  convert! hd using 1
  noncomm_ring

def Layer (K H : Square I ℂ) (C : ℝ) (S : ℕ → Set (Square I ℂ)) : Prop :=
  ∀ d, ∀ V ∈ S d, ∃ A ∈ S d, ∃ B ∈ S (d+1),
    V * H - K * V = A + B ∧ ‖A‖ ≤ C * d * ‖V‖ ∧ ‖B‖ ≤ C * ‖V‖

def Estimate (K H : Square I ℂ) (C : ℝ) (S : ℕ → Set (Square I ℂ)) (p : ℝ) : Prop :=
  ∀ d, ∀ V ∈ S d, ∀ u ∈ Icc (0:ℝ) (1:ℝ),
    ‖act K H V u‖ ≤ p * ‖V‖ * majorant C d u

variable {S : ℕ → Set (Square I ℂ)}

theorem improve {p : ℝ} (hp : 1 ≤ p)
    (hs : Layer K H C S) (he : Estimate K H C S (p+1)) :
    Estimate K H C S p := by
  intro d V hV u hu
  obtain ⟨A,hA,B,hB,hcmt,h1,h2⟩ := hs d V hV
  have hzero : ‖act K H V 0‖ ≤ p * ‖V‖ * majorant C d 0 := by
    simpa [act,majorant] using le_mul_of_one_le_left (norm_nonneg V) hp
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ => (act_deriv K H V x).continuousAt.continuousWithinAt)
    (fun x _ => (act_deriv K H V x).hasDerivWithinAt) hzero
    (majorant_deriv C (p * ‖V‖) d) ?_ hu
  intro w hw
  have ht := Ico_subset_Icc_self hw
  have ha := he d A hA w ht
  have hb := he (d+1) B hB w ht
  rw [majorant_succ] at hb
  rw [hcmt, show act K H (A+B) w = act K H A w + act K H B w by
    simp [act,mul_add,add_mul]]
  refine (norm_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  have hm : 0 ≤ majorant C d w := (Real.exp_pos _).le
  have hpp : 0 ≤ p := by linarith
  calc
    _ ≤ 2*p*(C*d*‖V‖)*majorant C d w +
          2*p*(C*‖V‖)*(majorant C d w * Real.exp (2*C*w)) := by
            have : p+1 ≤ 2*p := by linarith
            gcongr
    _ = _ := by ring

theorem uniform_act (hc : 0 ≤ C) (hs : Layer K H C S) :
    Estimate K H C S 1 := by
  let : NormedAlgebra ℚ (Square I ℂ) := .restrictScalars ℚ ℂ _
  have hcont : Continuous (fun u : ℝ => ‖NormedSpace.exp (u • (-K))‖ * ‖NormedSpace.exp (u • H)‖) :=
    (exp_continuous.comp (continuous_id.smul continuous_const)).norm.mul
      (exp_continuous.comp (continuous_id.smul continuous_const)).norm
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ (1:ℝ))) hcont.continuousOn
  obtain ⟨p,hp⟩ := exists_nat_gt (‖NormedSpace.exp (a • (-K))‖ * ‖NormedSpace.exp (a • H)‖)
  have start : Estimate K H C S (p+1) := by
    intro d V _ u hu
    have hm : 1 ≤ majorant C d u := by
      apply Real.one_le_exp_iff.mpr
      have hu0 := hu.1
      have hx : 1 ≤ Real.exp (2*C*u) := Real.one_le_exp_iff.mpr (by positivity)
      linarith [show 0 ≤ 2*C*d*u by positivity]
    have hpu : ‖NormedSpace.exp (u • (-K))‖ * ‖NormedSpace.exp (u • H)‖ ≤ (p:ℝ)+1 :=
      le_trans (ha hu) (by linarith)
    unfold act
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hpu (norm_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) hm)
  clear hp
  induction p with
  | zero => simpa using start
  | succ p ih =>
    apply ih
    rw [Nat.cast_succ] at start
    exact improve (by simp) hs start

theorem at_one (hc : 0 ≤ C) (hs : Layer K H C S) (h1 : (1:Square I ℂ) ∈ S 1) :
    ‖NormedSpace.exp (-K) * NormedSpace.exp H‖ ≤ majorant C 1 1 := by
  simpa only [act,one_smul,Matrix.mul_one,norm_one,one_mul] using
    uniform_act hc hs 1 1 h1 1 ⟨zero_le_one,le_rfl⟩

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.uniform_act
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.at_one
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
