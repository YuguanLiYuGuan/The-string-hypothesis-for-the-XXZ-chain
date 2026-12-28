import XXZ.PhaseFourGAngleLimit
import XXZ.PhaseFourFourierLog

/-! Finite positive lift measures. We normalize by the polynomial degree,
not twice that degree. Zero order occurs only in a finite prefix. -/
noncomputable section
open MeasureTheory Filter Real Set
open scoped ENNReal Topology
namespace XXZ.Step70.Harmonic
open Angles
attribute [local instance] period

def atoms (s : Multiset Cylinder) := (s.map Measure.dirac).sum

theorem atoms_cons (w : Cylinder) (s : Multiset Cylinder) :
    atoms (w ::ₘ s) = Measure.dirac w + atoms s := by simp [atoms]

theorem atoms_univ (s : Multiset Cylinder) : atoms s univ = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [atoms]
  | cons w s ih => simp [atoms_cons,ih,add_comm]

instance (s : Multiset Cylinder) : IsFiniteMeasure (atoms s) :=
  ⟨by rw [atoms_univ]; finiteness⟩

def empirical (n : ℕ) (s : Multiset Cylinder) : FiniteMeasure Cylinder :=
  ⟨ENNReal.ofReal ((n:ℝ)⁻¹) • atoms s,⟨by
    rw [smul_apply,smul_eq_mul,atoms_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by finiteness)⟩⟩

section Test
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma atom_integrable (s : Multiset Cylinder) (f : Cylinder → E) : Integrable f (atoms s) := by
  induction s using Multiset.induction_on with
  | empty => simp [atoms]
  | cons w s ih => rw [atoms_cons];exact (integrable_dirac (by finiteness)).add_measure ih

lemma atoms_eval (s : Multiset Cylinder) (f : Cylinder → E) :
    ∫ z, f z ∂atoms s = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [atoms]
  | cons w s ih =>
    rw [atoms_cons,integral_add_measure (integrable_dirac (by finiteness)) (atom_integrable _ _),
      integral_dirac,ih,Multiset.map_cons,Multiset.sum_cons]

lemma empirical_eval (n : ℕ) (s : Multiset Cylinder) (f : Cylinder → E) :
    ∫ z, f z ∂(empirical n s : Measure Cylinder) = (n:ℝ)⁻¹ • (s.map f).sum := by
  simp [empirical,integral_smul_measure,atoms_eval,ENNReal.toReal_ofReal (by positivity : 0 ≤ (n:ℝ)⁻¹)]
end Test

lemma empirical_eval_complex (n : ℕ) (s : Multiset Cylinder) (f : Cylinder → ℂ) :
    ∫ z, f z ∂(empirical n s : Measure Cylinder) = (s.map f).sum / n := by
  rw [empirical_eval,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]

def profile (m : ℕ) (x : ℝ) (w : Cylinder) : ℂ :=
  (Real.exp (-(m:ℝ)*|x-w.1|):ℂ) * fourier (-(m:ℤ)) w.2

theorem profile_bound (m : ℕ) (x : ℝ) (w : Cylinder) : ‖profile m x w‖ ≤ 1 := by
  rw [profile,norm_mul,unitary,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by simp) (abs_nonneg _)

theorem continuous_profile (m : ℕ) (x : ℝ) : Continuous (profile m x) := by
  unfold profile; fun_prop

def moment (μ : FiniteMeasure Cylinder) (m : ℕ) (x : ℝ) :=
  ∫ w, profile m x w ∂(μ : Measure Cylinder)

lemma tendsto_moment {μ : ℕ → FiniteMeasure Cylinder} {ν : FiniteMeasure Cylinder}
    (h : Tendsto μ atTop (𝓝 ν)) (m : ℕ) (x : ℝ) :
    Tendsto (fun n => moment (μ n) m x) atTop (𝓝 (moment ν m x)) :=
  (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h
    (BoundedContinuousFunction.ofNormedAddCommGroup (profile m x) (continuous_profile m x)
      1 (profile_bound m x))

end XXZ.Step70.Harmonic
end
