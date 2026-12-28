import XXZ.PhaseThreeFreeTable
import XXZ.PhaseThreeMain
import Mathlib.NumberTheory.NumberField.House
import Mathlib.Analysis.Polynomial.Order

/-! Step 60, free point §§5–6. Once (9) and the divisibility statement
hold, the largest complex conjugate of the nonzero integral quotient
has norm at least one. Using a bound at *every* embedding removes the
extension degree from the estimate. -/
noncomputable section
open Finset Polynomial Filter NumberField
namespace XXZ.Step60.Free
open Arithmetic Step22 Step33 Step37

variable {n C : ℕ}

def Tables (n C : ℕ) (z : ℂ) : Prop :=
  ∃ (r : ℕ) (G : Fin r → Block n C),
    (∑ i, (G i).count) = (2*n).choose n ∧ z = ∏ i, (G i).value

theorem Tables.bound {z : ℂ} (h : Tables n C z) (hn : 1 ≤ n) :
    ‖z‖ ≤ height n ^ (((5*C+7)*(2*n))*((2*n).choose n)) := by
  obtain ⟨r,G,hs,rfl⟩ := h
  rw [norm_prod,←hs,pow_mul,←prod_pow_eq_pow_sum]
  simp only [←pow_mul]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (G i).value_le hn)

/-- The two inputs from the construction of the test matrices (8).
First the quotient of the first nonzero coefficient in (9) by P(0)
is a nonzero algebraic integer. Second the product (9), with (5)
and the local factor bounds of §6, holds at all embeddings. -/
def ProductAt (n C : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (u : 𝓞 K),
    u ≠ 0 ∧ ∀ σ : K →+* ℂ, Tables n C (σ (((xxzPoly n).eval 0 : ℤ) * (u : K)))

def ProductBound : Prop := ∃ C : ℕ, ∀ᶠ n in atTop, ProductAt n C

theorem leading_pos (n : ℕ) : 0 < (xxzPoly n).leadingCoeff := by
  obtain ⟨_,_,_,h,_,_⟩ := paperPoly_spec n (coeffCommute_all n)
  exact h

theorem eval_pos (n : ℕ) (x : ℤ) : 0 < (xxzPoly n).eval x := by
  let P := (xxzPoly n).map (Int.castRingHom ℝ)
  have hP : 0 ≤ P.leadingCoeff := by
    unfold P
    rw [leadingCoeff_map_of_injective
      (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective),
      Int.coe_castRingHom]
    change (0 : ℝ) ≤ ((xxzPoly n).leadingCoeff : ℝ)
    exact_mod_cast (leading_pos n).le
  have hroot (y : ℝ) (hy : P.IsRoot y) : y < (x : ℝ) := by
    exfalso
    have hne : xxzPoly n ≠ 0 := leadingCoeff_ne_zero.mp (leading_pos n).ne'
    apply xxzPoly_noReal n y _ (by simp)
    apply (mem_roots (polyC_ne_zero hne)).mpr
    change P.eval y = 0 at hy
    have he := congrArg Complex.ofRealHom hy
    rw [← eval₂_at_apply, ← eval_map] at he
    unfold P at he
    rw [Polynomial.map_map, show Complex.ofRealHom.comp (Int.castRingHom ℝ) =
      Int.castRingHom ℂ from Subsingleton.elim _ _, map_zero] at he
    exact he
  have hp := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hroot hP
  unfold P at hp
  rw [eval_map,eval₂_at_intCast,Int.coe_castRingHom] at hp
  change 0 < (((xxzPoly n).eval x : ℤ) : ℝ) at hp
  exact_mod_cast hp

theorem ProductAt.bound (h : ProductAt n C) (hn : 1 ≤ n) :
    (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤ height n ^ (((5*C+7)*(2*n))*((2*n).choose n)) := by
  obtain ⟨K,_,_,u,hu,h⟩ := h
  obtain ⟨σ,hσ⟩ := NumberField.exists_conjugate_one_le_norm hu
  have hb := (h σ).bound hn
  rw [map_mul,map_intCast,norm_mul,Complex.norm_intCast] at hb
  exact (le_abs_self _).trans ((le_mul_of_one_le_right (abs_nonneg _) hσ).trans hb)

theorem ProductAt.log_le (h : ProductAt n C) (hn : 1 ≤ n) :
    Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤
      (5*(C:ℝ)+7) * dimR n * lengthR n * Real.log (2 * lengthR n) := by
  have hp : 0 < (((xxzPoly n).eval 0 : ℤ) : ℝ) := by exact_mod_cast eval_pos n 0
  have hL : height n ≤ 2 * lengthR n := by
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    unfold height lengthR
    linarith
  refine (Real.log_le_log hp (h.bound hn)).trans ?_
  rw [Real.log_pow]
  refine (mul_le_mul_of_nonneg_left (Real.log_le_log (by unfold height; positivity) hL)
    (by positivity)).trans ?_
  unfold dimR lengthR
  push_cast
  exact le_of_eq (by ring)

theorem log_bound (h : ProductBound) :
    ∃ c : ℝ, ∀ᶠ n in atTop, 0 ≤ Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ∧
      Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤
        c * dimR n * lengthR n * Real.log (2 * lengthR n) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨5*C+7, ?_⟩
  filter_upwards [hC,eventually_ge_atTop 1] with n h hn
  exact ⟨Real.log_nonneg (by exact_mod_cast (show (1:ℤ) ≤ (xxzPoly n).eval 0 by
    have := eval_pos n 0; omega)), h.log_le hn⟩

end XXZ.Step60.Free
