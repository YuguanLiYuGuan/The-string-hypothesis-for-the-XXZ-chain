import XXZ.PhaseFourFourierLift
import XXZ.PhaseFourFusionRelations
import XXZ.ArithmeticResultant

/-! Cancellation of the angularly constant part of (10), including the
division by 2n. No first moment or choice of a limiting lift is used. -/
noncomputable section
open Polynomial
open scoped Real
namespace XXZ.Step70.Harmonic
open Angles Fusion

def Off (x : ℝ) (P : ℂ[X]) : Prop := ∀ w ∈ lifts P, x ≠ w.1

def packet (x : ℝ) (b : CircleAngle) (w : Cylinder) :=
  kernel (slope x w b) - kernel (slope x w (-b))

def FourierSum (s : Multiset Cylinder) (n : ℕ) (x : ℝ) (b θ : CircleAngle) : ℂ :=
  (s.map (fun w => packet x b w θ)).sum / (2*n)

lemma root_log {x : ℝ} {z : ℂ} (h : x ≠ (pointOf z).1) (h' : x ≠ -(pointOf z).1)
    (θ : CircleAngle) :
    cylinder x θ - z ≠ 0 ∧
    Real.log ‖cylinder x θ - z‖ =
      Real.log ‖wave x θ-wave (pointOf z).1 (pointOf z).2‖ +
      Real.log ‖wave x θ-wave (-(pointOf z).1) (-(pointOf z).2)‖ - Real.log 4 - x := by
  rw [show cylinder x θ-z=cylinder x θ-cylinder (pointOf z).1 (pointOf z).2 by
    rw [point_spec],factors]
  have hu := separate h θ (pointOf z).2
  have hv := separate h' θ (-(pointOf z).2)
  have hw := mul_ne_zero (show (4:ℂ) ≠ 0 by norm_num) (wave_ne x θ)
  refine ⟨div_ne_zero (mul_ne_zero hu hv) hw,?_⟩
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (mul_ne_zero hu hv))
    (norm_ne_zero_iff.mpr hw),norm_mul,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv),
    show ‖(4:ℂ)‖=4 by norm_num,wave_norm,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
  ring

lemma pair_log {x : ℝ} {z : ℂ} (h : x ≠ (pointOf z).1) (h' : x ≠ -(pointOf z).1)
    (θ b : CircleAngle) :
    (Real.log ‖cylinder x (θ+b)-z‖:ℂ) - (Real.log ‖cylinder x (θ-b)-z‖:ℂ) =
      packet x b (pointOf z) θ + packet x b (-pointOf z) θ := by
  rw [sub_eq_add_neg θ b, (root_log h h' _).2,(root_log h h' _).2]
  simp only [Complex.ofReal_sub,Complex.ofReal_add]
  simp only [←Prod.fst_neg,←Prod.snd_neg]
  rw [wave_log x _ h, wave_log x _ h, wave_log x (-pointOf z) h',wave_log x (-pointOf z) h']
  simp only [packet,Pi.sub_apply]
  ring

theorem polynomial_log {P : ℂ[X]} (h : P.Monic) {x : ℝ} (hx : Off x P)
    (θ b : CircleAngle) (n : ℕ) :
    ((rlog n (single P x (θ+b)) - rlog n (single P x (θ-b)) : ℝ) : ℂ) =
      FourierSum (lifts P) n x b θ := by
  have hh (z : ℂ) (hz : z ∈ P.roots) :
      x ≠ (pointOf z).1 ∧ x ≠ -(pointOf z).1 :=
    ⟨hx _ (Multiset.mem_bind.mpr ⟨z,hz,by simp⟩),
      hx (-pointOf z) (Multiset.mem_bind.mpr ⟨z,hz,by simp⟩)⟩
  have hu (θ : CircleAngle) : Real.log ‖single P x θ‖ =
      (P.roots.map fun z => Real.log ‖cylinder x θ-z‖).sum := by
    rw [single,(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic h,
      Arithmetic.log_norm_multiset_prod]
    · simp [Function.comp_def]
    intro hz
    obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp hz
    exact (root_log (hh z hz).1 (hh z hz).2 θ).1 he
  rw [rlog,rlog,hu,hu,←sub_div,Complex.ofReal_div,FourierSum]
  push_cast
  congr 1
  unfold lifts
  generalize P.roots = q at hh ⊢
  induction q using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    obtain ⟨hl,hr⟩ := hh z (Multiset.mem_cons_self _ _)
    have hh' := ih (fun w hw => hh w (Multiset.mem_cons_of_mem hw))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.cons_bind,Multiset.map_add,
      Multiset.sum_add, Multiset.insert_eq_cons,Multiset.map_singleton,Multiset.sum_singleton,Complex.ofReal_add]
    simp only [Multiset.insert_eq_cons] at hh'
    linear_combination (norm:=ring) (pair_log hl hr θ b) + hh'

end XXZ.Step70.Harmonic
end
