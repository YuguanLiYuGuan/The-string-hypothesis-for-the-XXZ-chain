import XXZ.PhaseFourFourierLog
import XXZ.PhaseFourParseval

/-! Integrability and the 1/|m| estimate after taking a difference. -/
noncomputable section
open Real MeasureTheory AddCircle
open scoped ComplexConjugate
namespace XXZ.Step70.Harmonic
open Angles
attribute [local instance] period

lemma kernel_bdd {c : ℂ} (hc : ‖c‖ < 1) : Bdd 1 (kernel c) := by
  refine ⟨kernel_continuous hc,fun j => ?_⟩
  rw [kernel_coeff hc,←Int.cast_abs,←Nat.cast_natAbs]
  have hm : ‖c‖ ^ j.natAbs ≤ 1 := pow_le_one₀ (norm_nonneg _) hc.le
  have hs : ‖c‖ ^ j.natAbs/(2*(j.natAbs:ℝ)) ≤ 1/(j.natAbs:ℝ) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold coeff
  split <;> simp only [norm_div,norm_neg,Complex.norm_conj,norm_pow,norm_mul,Complex.norm_natCast,
    show ‖(2:ℂ)‖=2 by norm_num] <;> exact hs

lemma integrable {f : CircleAngle → ℂ} {b : ℝ} (h : Bdd b f) :
    Integrable f haarAddCircle :=
  h.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma sub_coeff {f g : CircleAngle → ℂ} {a b : ℝ} (h : Bdd a f) (h' : Bdd b g) (m : ℤ) :
    fourierCoeff (f-g) m = fourierCoeff f m - fourierCoeff g m := by
  simp only [fourierCoeff,Pi.sub_apply,smul_sub]
  exact integral_sub ((integrable h).fourier_smul _) ((integrable h').fourier_smul _)

lemma div_coeff (f : CircleAngle → ℂ) (a : ℝ) (m : ℤ) :
    fourierCoeff (fun t => f t / a) m = fourierCoeff f m / a := by
  simp only [fourierCoeff,smul_eq_mul,← mul_div_assoc]
  rw [integral_div]

lemma sum_bounds {s : Multiset Cylinder} {f : Cylinder → CircleAngle → ℂ}
    (h : ∀ w ∈ s, Bdd 2 (f w)) :
    Bdd (2*s.card) (fun θ => (s.map (fun w => f w θ)).sum) ∧
    ∀ j, fourierCoeff (fun θ => (s.map (fun w => f w θ)).sum) j =
      (s.map (fun w => fourierCoeff (f w) j)).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.card_zero,Nat.cast_zero,mul_zero,Multiset.map_zero, Multiset.sum_zero]
    constructor
    · refine ⟨continuous_const,fun i => ?_⟩;simp [fourierCoeff]
    · simp [fourierCoeff]
  | cons w s ih =>
    obtain ⟨hg,he⟩ := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    have hw := h w (Multiset.mem_cons_self _ _)
    let g := fun θ => (s.map (fun w => f w θ)).sum
    have ha (j) : fourierCoeff (fun θ => f w θ + g θ) j =
        fourierCoeff (f w) j + fourierCoeff g j :=
      congrFun (fourierCoeff.add (integrable hw) (integrable hg)) j
    simp only [Multiset.card_cons,Nat.cast_add,Nat.cast_one,Multiset.map_cons,Multiset.sum_cons]
    constructor
    · refine ⟨hw.1.add hg.1,fun i => ?_⟩
      change ‖fourierCoeff (fun θ => f w θ+g θ) i‖ ≤ _
      rw [ha,show (2:ℝ)*(s.card+1)=2+2*s.card by ring,add_div]
      exact (norm_add_le _ _).trans (add_le_add (hw.2 i) (hg.2 i))
    · intro i
      exact (ha i).trans (congrArg (_+·) (he i))

end XXZ.Step70.Harmonic
end
