import Mathlib.Algebra.Field.ZMod
import XXZ.PhaseThreePrimitiveFamily
import XXZ.PhaseThreePrimitiveLift

/-! Step 60, values §1. A rational polynomial factor multiplying the
cleared exterior coordinates must be integral. It suffices that for
each prime, some coordinate survives reduction modulo that prime. -/

noncomputable section
open Polynomial
namespace XXZ.Step61.Fixed.Comparison

private theorem den_eq_one (q : ℚ)
    (h : ∀ p : ℕ, p.Prime → ∃ A B : ℤ[X], A.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      B.map (Int.castRingHom ℚ) = C q * A.map (Int.castRingHom ℚ)) : q.den = 1 := by
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,B,ha,hb⟩ := h p hp
  have he : C (q.den : ℤ) * B = C q.num * A := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (by exact Int.cast_injective)
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      hb, ← mul_assoc, ← C_mul]
    simp only [Int.coe_castRingHom, Int.cast_natCast, Rat.den_mul_eq_num]
  have hz := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) he
  have hz' : ((q.den : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd_natCast.mpr hd)
  simp only [Polynomial.map_mul, Polynomial.map_C,
    Int.coe_castRingHom, hz', C_0, zero_mul] at hz
  have hn' : (p : ℤ) ∣ q.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (C_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right ha))
  apply hp.not_dvd_one
  have ha' : p ∣ q.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hn')
  exact q.reduced.gcd_eq_one ▸ Nat.dvd_gcd ha' hd

theorem factor_integral {F : ℚ[X]} (hF : F ≠ 0)
    (h : ∀ p : ℕ, p.Prime → ∃ A B : ℤ[X], A.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      B.map (Int.castRingHom ℚ) = F * A.map (Int.castRingHom ℚ)) :
    ∃ G : ℤ[X], F = G.map (Int.castRingHom ℚ) := by
  obtain ⟨r,hr,Q,hQ,hp⟩ := primitive_family (fun _ : Unit => F) ⟨(), hF⟩
  have he : F = C r⁻¹ * (Q ()).map (Int.castRingHom ℚ) := by
    rw [← hQ, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hr, C_1, one_mul]
  have hd : (r⁻¹).den = 1 := by
    apply den_eq_one
    intro p hpr
    let : Fact p.Prime := ⟨hpr⟩
    obtain ⟨⟨⟩,hq⟩ := hp p hpr
    obtain ⟨A,B,ha,hb⟩ := h p hpr
    refine ⟨Q () * A, B, ?_, ?_⟩
    · rw [Polynomial.map_mul]
      exact mul_ne_zero hq ha
    · rw [Polynomial.map_mul, hb, he, mul_assoc]
  refine ⟨C (r⁻¹).num * Q (), ?_⟩
  simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
    Rat.intCast_num_of_den_eq_one hd, he]

theorem lift_factor_integral {F : ℚ[X]} (hF : F ≠ 0) {m : ℕ}
    (h : ∀ p : ℕ, p.Prime → ∃ A B : ℤ[X], A.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      A.natDegree ≤ m ∧ B.map (Int.castRingHom ℚ) = F * lift m (A.map (Int.castRingHom ℚ))) :
    ∃ G : ℤ[X], F = G.map (Int.castRingHom ℚ) := by
  apply factor_integral hF
  intro p hp
  obtain ⟨A,B,ha,hdeg,hb⟩ := h p hp
  refine ⟨lift m A, B, ?_, by rw [map_lift, hb]⟩
  rw [map_lift]
  exact lift_ne_zero (natDegree_map_le.trans hdeg) ha

end XXZ.Step61.Fixed.Comparison
