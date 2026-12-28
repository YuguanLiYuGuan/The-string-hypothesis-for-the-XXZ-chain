import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Prime.Defs

/-! Step 60, values §1. Normalize a nonzero finite family of polynomials
by one rational scalar. After clearing all denominators at once, divide
by the gcd of the contents of the integral polynomials. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Fixed

variable {ι : Type*} [Fintype ι]

private theorem integer_family (P : ι → ℚ[X]) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ Q : ι → ℤ[X],
      ∀ i, (Q i).map (Int.castRingHom ℚ) = C (d : ℚ) * P i := by
  classical
  let R (i : ι) := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (P i)
  have h (i : ι) : ∃ d : ℤ, d ≠ 0 ∧ (R i).map (Int.castRingHom ℚ) = C (d:ℚ) * P i := by
    obtain ⟨d,hd,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (P i)
    refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
    unfold R
    rw [← algebraMap_int_eq, he]
    ext k
    simp
  choose d hd he using h
  let D := ∏ i, d i
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hd i
  have hm (i : ι) : d i ∣ D := dvd_prod_of_mem d (mem_univ i)
  choose m hm using hm
  refine ⟨D,hD,fun i => C (m i) * R i,fun i => ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, he, hm i, Int.cast_mul, ← mul_assoc,
    ← C_mul, Int.coe_castRingHom, mul_comm (m i : ℚ)]

private theorem no_prime_divisor (Q R : ι → ℤ[X]) (d : ℤ) (hd : d ≠ 0)
    (hg : d = univ.gcd (fun i => (Q i).content)) (h : ∀ i, Q i = C d * R i)
    (p : ℕ) (hp : p.Prime) : ∃ i, (R i).map (Int.castRingHom (ZMod p)) ≠ 0 := by
  by_contra! he
  have hr (i : ι) : C (p : ℤ) ∣ R i := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have e := congrArg (fun f : (ZMod p)[X] => f.coeff j) (he i)
    simpa only [coeff_map, Int.coe_castRingHom, coeff_zero] using e
  have hh : d * (p : ℤ) ∣ d := by
    conv_rhs => rw [hg]
    apply Finset.dvd_gcd
    intro i _
    rw [dvd_content_iff_C_dvd, C_mul, h]
    exact mul_dvd_mul_left _ (hr i)
  have hp1 : (p : ℤ) ∣ 1 := (mul_dvd_mul_iff_left hd).mp (by rw [mul_one]; exact hh)
  exact hp.not_dvd_one (by exact_mod_cast hp1)

theorem primitive_family (P : ι → ℚ[X]) (hne : ∃ i, P i ≠ 0) :
    ∃ r : ℚ, r ≠ 0 ∧ ∃ R : ι → ℤ[X],
      (∀ i, C r * P i = (R i).map (Int.castRingHom ℚ)) ∧
      ∀ p : ℕ, p.Prime → ∃ i, (R i).map (Int.castRingHom (ZMod p)) ≠ 0 := by
  classical
  obtain ⟨d,hd,Q,hQ⟩ := integer_family P
  let g := univ.gcd (fun i => (Q i).content)
  have hg : g ≠ 0 := by
    obtain ⟨i,hi⟩ := hne
    intro h0
    have hqi : Q i = 0 := content_eq_zero_iff.mp (gcd_eq_zero_iff.mp h0 i (mem_univ i))
    have e := hQ i
    rw [hqi, Polynomial.map_zero] at e
    exact mul_ne_zero (C_ne_zero.mpr (Int.cast_ne_zero.mpr hd)) hi e.symm
  have hdv (i : ι) : C g ∣ Q i :=
    dvd_content_iff_C_dvd.mp (Finset.gcd_dvd (mem_univ i))
  choose R hR using hdv
  have hg' : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hg
  refine ⟨(d:ℚ)/g, div_ne_zero (Int.cast_ne_zero.mpr hd) hg', R, ?_,
    no_prime_divisor Q R g hg rfl hR⟩
  intro i
  have e := hQ i
  rw [hR, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom] at e
  apply mul_left_cancel₀ (C_ne_zero.mpr hg')
  rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hg', e]

end XXZ.Step61.Fixed
