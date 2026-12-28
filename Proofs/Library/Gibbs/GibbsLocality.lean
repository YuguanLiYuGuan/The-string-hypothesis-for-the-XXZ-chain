import AnnalsGibbs.GibbsDynamics

/-! A direct bound for imaginary-time evolution. The commutators inside
the support cost at most C times the length. Those extending the support
by one have total cost at most C. Compare all support lengths at once
using image_norm_le_of_norm_deriv_right_le_deriv_boundary in
Mathlib/Analysis/Calculus/MeanValue.lean (v4.36.0, Apache 2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Product NormedSpace Set
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

variable {n : ℕ} {C : ℝ} {K : Physical n}

def conjugate (K V : Physical n) (u : ℝ) :=
  exp (u • (-K)) * V * exp (u • K)

theorem conjugate_deriv (K V : Physical n) (u : ℝ) :
    HasDerivAt (conjugate K V) (conjugate K (V * K - K * V) u) u := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  have hd := ((hasDerivAt_exp_smul_const (-K) u).mul_const V).mul
    (hasDerivAt_exp_smul_const' K u)
  unfold conjugate
  convert! hd using 1
  noncomm_ring

def majorant (C : ℝ) (d : ℕ) (u : ℝ) :=
  Real.exp (2*C*d*u + Real.exp (2*C*u) - 1)

theorem majorant_succ (C : ℝ) (d : ℕ) (u : ℝ) :
    majorant C (d+1) u = majorant C d u * Real.exp (2*C*u) := by
  unfold majorant
  rw [← Real.exp_add,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

theorem majorant_deriv (C a : ℝ) (d : ℕ) (u : ℝ) :
    HasDerivAt (fun w => a * majorant C d w)
      (a * (majorant C d u * (2*C*d + Real.exp (2*C*u)*(2*C)))) u := by
  have hx := (hasDerivAt_id' u).const_mul (2*C*d)
  have hy := ((hasDerivAt_id' u).const_mul (2*C)).exp
  simpa only [majorant,mul_one,Pi.add_apply] using! (((hx.add hy).sub_const 1).exp.const_mul a)

/-- The test spaces may use more than one interval. The number of
endpoints is included in C. The index d counts support layers. -/
def LocalCommutator (K : Physical n) (C : ℝ) (S : ℕ → Set (Physical n)) : Prop :=
  ∀ d, ∀ V ∈ S d, ∃ A ∈ S d, ∃ B ∈ S (d+1),
    V * K - K * V = A + B ∧ ‖A‖ ≤ C * d * ‖V‖ ∧ ‖B‖ ≤ C * ‖V‖

def Estimate (K : Physical n) (C : ℝ) (S : ℕ → Set (Physical n)) (p : ℝ) : Prop :=
  ∀ d, ∀ V ∈ S d, ∀ u ∈ Icc (0:ℝ) (2:ℝ)⁻¹,
    ‖conjugate K V u‖ ≤ p * ‖V‖ * majorant C d u

variable {S : ℕ → Set (Physical n)}

theorem improve {p : ℝ} (hp : 1 ≤ p)
    (hs : LocalCommutator K C S) (he : Estimate K C S (p+1)) :
    Estimate K C S p := by
  intro d V hV u hu
  obtain ⟨A,hA,B,hB,hcmt,h1,h2⟩ := hs d V hV
  have hzero : ‖conjugate K V 0‖ ≤ p * ‖V‖ * majorant C d 0 := by
    simpa [conjugate,majorant] using le_mul_of_one_le_left (norm_nonneg V) hp
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ => (conjugate_deriv K V x).continuousAt.continuousWithinAt)
    (fun x _ => (conjugate_deriv K V x).hasDerivWithinAt) hzero
    (majorant_deriv C (p * ‖V‖) d) ?_ hu
  intro w hw
  have ht := Ico_subset_Icc_self hw
  have ha := he d A hA w ht
  have hb := he (d+1) B hB w ht
  rw [majorant_succ] at hb
  rw [hcmt, show conjugate K (A+B) w = conjugate K A w + conjugate K B w by
    simp [conjugate,mul_add,add_mul]]
  refine (norm_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  have hm : 0 ≤ majorant C d w := (Real.exp_pos _).le
  have hpp : 0 ≤ p := by linarith
  calc
    _ ≤ 2*p*(C*d*‖V‖)*majorant C d w +
          2*p*(C*‖V‖)*(majorant C d w * Real.exp (2*C*w)) := by
            have : p+1 ≤ 2*p := by linarith
            gcongr
    _ = _ := by ring

theorem uniform_conjugate (hc : 0 ≤ C) (hs : LocalCommutator K C S) :
    Estimate K C S 1 := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  have hcont : Continuous (fun u : ℝ => ‖exp (u • (-K))‖ * ‖exp (u • K)‖) :=
    (exp_continuous.comp (continuous_id.smul continuous_const)).norm.mul
      (exp_continuous.comp (continuous_id.smul continuous_const)).norm
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹)) hcont.continuousOn
  obtain ⟨p,hp⟩ := exists_nat_gt (‖exp (a • (-K))‖ * ‖exp (a • K)‖)
  have start : Estimate K C S (p+1) := by
    intro d V _ u hu
    have hm : 1 ≤ majorant C d u := by
      apply Real.one_le_exp_iff.mpr
      have hu0 := hu.1
      have hx : 1 ≤ Real.exp (2*C*u) := Real.one_le_exp_iff.mpr (by positivity)
      linarith [show 0 ≤ 2*C*d*u by positivity]
    have hpu : ‖exp (u • (-K))‖ * ‖exp (u • K)‖ ≤ (p:ℝ)+1 :=
      le_trans (ha hu) (by linarith)
    unfold conjugate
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

def LocalPerturbation (K H : Physical n) (C : ℝ) (d : ℕ) : Prop :=
  ‖H - K‖ ≤ C ∧ ∃ S, LocalCommutator K C S ∧ H - K ∈ S d

theorem interaction_bound {H : Physical n} {d : ℕ}
    (h : LocalPerturbation K H C d) (u : ℝ) (hu : u ∈ Ico (0:ℝ) (2:ℝ)⁻¹) :
    ‖interaction K H u‖ ≤ C * majorant C d (2:ℝ)⁻¹ := by
  obtain ⟨hV,S,hS,hmem⟩ := h
  have hc := (norm_nonneg _).trans hV
  have he := uniform_conjugate hc hS d _ hmem u (Ico_subset_Icc_self hu)
  rw [one_mul] at he
  refine he.trans (mul_le_mul hV ?_ (Real.exp_pos _).le hc)
  unfold majorant
  have hu' := hu.2.le
  gcongr

#print axioms uniform_conjugate
#print axioms interaction_bound
#print axioms conjugate_deriv
#print axioms majorant_succ
#print axioms majorant_deriv
#print axioms improve
end XXZ.AnnalsGibbs.Gibbs
end
