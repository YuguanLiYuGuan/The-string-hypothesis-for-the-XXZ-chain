import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Step 65 orbit §2 (6). Instead of integrating the logarithmic
loss of each root in [32,40], apply the Chebyshev extremal property
to the monic polynomial with those root moduli. -/
noncomputable section
open Polynomial
namespace XXZ.Step65.Orbits.Annulus

theorem real_peak {A : ℝ[X]} (hA : A.Monic) :
    ∃ t ∈ Set.Icc (32:ℝ) 40, 1 ≤ |A.eval t| := by
  by_cases h0 : A.natDegree = 0
  · have ha : A.coeff 0 = 1 := by simpa [leadingCoeff,h0] using hA.leadingCoeff
    refine ⟨36,⟨by norm_num,by norm_num⟩,?_⟩
    rw [eq_C_of_natDegree_eq_zero h0,ha,eval_C,abs_one]
  let L : ℝ[X] := C 4*X+C 36
  have hl : L.natDegree = 1 := natDegree_linear (by norm_num)
  have hc : L.leadingCoeff = 4 := leadingCoeff_linear (by norm_num)
  have hd : (A.comp L).degree ≤ A.natDegree :=
    degree_le_of_natDegree_le (by rw [natDegree_comp,hl,mul_one])
  by_contra! hn
  have hb : ∀ x ∈ Set.Icc (-1:ℝ) 1, |(A.comp L).eval x| ≤ 1 := by
    intro x hx
    rw [eval_comp,show L.eval x = 4*x+36 by simp [L]]
    exact (hn _ ⟨by linarith [hx.1],by linarith [hx.2]⟩).le
  have hh := Chebyshev.leadingCoeff_le_of_forall_abs_le_one hd hb
  rw [leadingCoeff_comp (by omega),hA.leadingCoeff,hc,one_mul] at hh
  have ht : (2:ℝ)^(A.natDegree-1) ≤ 2^A.natDegree :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  exact (pow_lt_pow_left₀ (by norm_num : (2:ℝ) < 4) (by norm_num) h0).not_ge (hh.trans ht)

def radial (u : Multiset ℂ) : ℝ[X] := (u.map fun w => X-C ‖w‖).prod

theorem radial_le (u : Multiset ℂ) (w : ℂ) :
    |(radial u).eval ‖w‖| ≤ ‖(u.map (w-·)).prod‖ := by
  induction u using Multiset.induction_on with
  | empty => simp [radial]
  | cons a u ih =>
    rw [show radial (a ::ₘ u) = (X-C ‖a‖)*radial u by simp [radial],
      eval_mul,eval_sub,eval_X,eval_C,abs_mul,Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact mul_le_mul (abs_norm_sub_norm_le w a) ih (abs_nonneg _) (norm_nonneg _)

theorem monic_circle {P : ℂ[X]} (hp : P.Monic) :
    ∃ t ∈ Set.Icc (32:ℝ) 40, ∀ w : ℂ, ‖w‖ = t → 1 ≤ ‖P.eval w‖ := by
  have h : (radial P.roots).Monic :=
    monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  obtain ⟨t,ht,he⟩ := real_peak h
  refine ⟨t,ht,fun w hw => ?_⟩
  rw [←hw] at he
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hp]
  exact he.trans (radial_le _ _)

end XXZ.Step65.Orbits.Annulus
