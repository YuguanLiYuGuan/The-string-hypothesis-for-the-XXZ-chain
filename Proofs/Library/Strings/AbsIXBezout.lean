import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-! Bézout with the coefficient of p reduced modulo s. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {p s : ℕ}

theorem bezout_index (hs : 0 < s) (h : p.Coprime s) (r : ℤ) :
    ∃ j < s, ∃ n : ℤ, (p:ℤ)*j + (s:ℤ)*n = r := by
  have he := Nat.gcd_eq_gcd_ab p s
  rw [show Nat.gcd p s = 1 from h,show ((1:ℕ):ℤ) = 1 from rfl] at he
  have hs' : (s:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hs.ne'
  let k := r * Nat.gcdA p s
  refine ⟨(k % s).toNat,?_,r*Nat.gcdB p s+p*(k/s),?_⟩
  · rw [Int.toNat_lt (Int.emod_nonneg _ hs')]
    exact Int.emod_lt _ hs'
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hs')]
  calc
    _ = (p:ℤ) * (k % s + s*(k/s)) + s*(r*Nat.gcdB p s) := by ring
    _ = r * (p*Nat.gcdA p s+s*Nat.gcdB p s) := by rw [Int.emod_add_mul_ediv]; unfold k; ring
    _ = r := by rw [← he,mul_one]


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.bezout_index
end XXZ.StringsIX.Resonance.Opp.Absolute
end
