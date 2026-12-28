import XXZ.PhaseThreePrimitive
import XXZ.PhaseThreePrimitiveGram
import XXZ.PhaseThreeLeading

/-! Step 60, values §1. The leading coefficient of the trace determinant
for the primitive integral exterior coordinates is bounded by the first
nonzero coefficient of the comparison determinant of step 26. -/

noncomputable section
open Polynomial Matrix Filter
namespace XXZ.Step61.Fixed
open Step22 Step33 Step37 Arithmetic

namespace Comparison

variable {n : ℕ}

abbrev Family (n : ℕ) := Word n → Matrix (Word n) (Word n) ℤ[X]

def matrices (a : OrderBasis n) (i : Word n) := (a i).val

def Proportional (a : OrderBasis n) (B : Family n) : Prop :=
  ∃ (m : ℕ) (F : ℚ[X]), F ≠ 0 ∧
    (∀ f g, (minor (matrices a) f g).natDegree ≤ m) ∧
    ∀ f g, (minor B f g).map (Int.castRingHom ℚ) = F * lift m (minor (matrices a) f g)

theorem trailing_eq {a : OrderBasis n} {B : Family n} (ha : PrimitiveCoordinates a)
    (h : Proportional a B) : ∃ t : ℤ, t ≠ 0 ∧
    ((traceGram B).trailingCoeff : ℚ) = (t : ℚ)^2 * (orderGram a).leadingCoeff := by
  obtain ⟨m,F,hF,hdeg,he⟩ := h
  have hq : ∃ G : ℤ[X], F = G.map (Int.castRingHom ℚ) := by
    apply lift_factor_integral hF (m := m)
    intro p hp
    obtain ⟨f,g,Q,hQ,hpQ⟩ := ha p hp
    change minor (matrices a) f g = _ at hQ
    refine ⟨Q, minor B f g, hpQ, ?_, by rw [he, hQ]⟩
    have hd := hdeg f g
    rw [hQ, natDegree_map_eq_of_injective (by exact Int.cast_injective)] at hd
    exact hd
  obtain ⟨G,rfl⟩ := hq
  have hG : G ≠ 0 := (Polynomial.map_ne_zero_iff
    (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)).mp hF
  refine ⟨G.trailingCoeff, trailingCoeff_ne_zero.mpr hG, ?_⟩
  have ht := trailingCoeff_traceGram (matrices a) B hdeg he
  rw [trailingCoeff_map (Int.castRingHom ℚ) (by exact Int.cast_injective)] at ht
  exact ht

theorem leading_le {a : OrderBasis n} {B : Family n} (ha : PrimitiveCoordinates a)
    (h : Proportional a B) :
    |((orderGram a).leadingCoeff : ℝ)| ≤ |((traceGram B).trailingCoeff : ℝ)| := by
  obtain ⟨t,ht,he⟩ := trailing_eq ha h
  have ht' : (1 : ℝ) ≤ (t : ℝ)^2 :=
    mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs ht)
  have hr := congrArg (fun x : ℚ => (x : ℝ)) he
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] at hr
  rw [hr, abs_mul, abs_of_nonneg (sq_nonneg (t : ℝ))]
  exact le_mul_of_one_le_left (abs_nonneg _) ht'

end Comparison

def ComparisonBound : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ a : OrderBasis n, IntegralCoordinates a → PrimitiveCoordinates a →
    ∃ B : Comparison.Family n, Comparison.Proportional a B ∧
      Real.log |((traceGram B).trailingCoeff : ℝ)| ≤
        C * dimR n * lengthR n * Real.log (2 * lengthR n)

theorem ComparisonBound.orderLeading (h : ComparisonBound) : OrderLeadingBound := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨a,ha,hp⟩ := exists_primitive_orderBasis n
  obtain ⟨B,hB,hlog⟩ := hn a ha hp
  obtain ⟨_,_,_,hl,_,_⟩ := paperPoly_spec n (coeffCommute_all n)
  have hpos : 0 < ((xxzPoly n).leadingCoeff : ℝ) := by exact_mod_cast hl
  refine ⟨a,ha,?_⟩
  exact (Real.log_le_log (hpos.trans_le ha.leading_le) (Comparison.leading_le hp hB)).trans hlog

end XXZ.Step61.Fixed
