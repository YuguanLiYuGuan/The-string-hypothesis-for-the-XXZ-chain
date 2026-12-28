import XXZ.PhaseThreeCountInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp

/-! Step 61, count §7. Average the finite cosine expansion over s equally
spaced arguments. The only surviving frequencies are the multiples of s. -/

noncomputable section
open Finset Real Polynomial.Chebyshev
namespace XXZ.PhaseThreeCount

theorem Rows.cosine {n s : ℕ} {t : ℕ → ℕ} (h : Rows n s t) (θ : ℝ) :
    ∑ k ∈ range (n/s+1), (t k : ℝ) * (2 + 2*cos θ)^k =
      ((2*n).choose n : ℝ) + 2 * ∑ i ∈ range (n/s),
        ((2*n).choose (n-(i+1)*s) : ℝ) * cos (((i+1 : ℕ) : ℝ) * θ) := by
  simpa only [T_real_cos,Int.cast_natCast] using h.inversion (cos θ)

theorem cosine_power (n : ℕ) (θ : ℝ) :
    (2 + 2*cos θ)^n = ((2*n).choose n : ℝ) + 2 * ∑ i ∈ range n,
        ((2*n).choose (n-(i+1)) : ℝ) * cos (((i+1 : ℕ) : ℝ) * θ) := by
  have h : Rows n 1 (fun k => if k = n then 1 else 0) := by
    intro r hr
    simp only [Nat.div_one] at hr
    simp [hr]
  simpa [ite_mul] using h.cosine θ

def angle (s : ℕ) (θ : ℝ) (j : ℕ) : ℝ := (θ + j * (2*π)) / s

theorem cosine_zero {s k : ℕ} (hs : 0 < s) (h : ¬s ∣ k) (θ : ℝ) :
    ∑ j ∈ range s, cos (k * angle s θ j) = 0 := by
  let a := (k : ℝ) * (2*π) / s
  have ha : ∀ r : ℤ, a ≠ r * (2*π) := by
    intro r e
    apply h
    apply Int.ofNat_dvd.mp
    refine ⟨r,?_⟩
    have hp : (k : ℝ) = s * (r : ℝ) := by
      apply mul_right_cancel₀ (show 2*π ≠ 0 by positivity)
      exact ((div_eq_iff (show (s : ℝ) ≠ 0 by positivity)).mp e).trans (by ring)
    exact_mod_cast hp
  have he (j : ℕ) : k * angle s θ j = a * j + k * θ / s := by
    unfold a angle
    ring
  simp_rw [he]
  rw [Real.sum_cos s ha,show s*a/2 = (k : ℝ)*π by unfold a; field_simp,
    sin_nat_mul_pi,zero_mul,zero_div]

theorem cosine_multiple {s : ℕ} (hs : 0 < s) (r : ℕ) (θ : ℝ) :
    ∑ j ∈ range s, cos (((r*s : ℕ) : ℝ) * angle s θ j) = s * cos (r * θ) := by
  have he (j : ℕ) : ((r*s : ℕ) : ℝ) * angle s θ j =
      r * θ + ((r*j : ℕ) : ℝ) * (2*π) := by
    unfold angle
    push_cast
    field_simp
  simp_rw [he,cos_add_nat_mul_two_pi]
  simp

theorem frequency_sum (n s : ℕ) (hs : 0 < s) (θ : ℝ) (f : ℕ → ℝ) :
    ∑ i ∈ range n, f (i+1) * ∑ j ∈ range s, cos (((i+1 : ℕ) : ℝ) * angle s θ j) =
      ∑ r ∈ range (n/s), f ((r+1)*s) * (s * cos (((r+1 : ℕ) : ℝ)*θ)) := by
  let e (r : ℕ) := (r+1)*s-1
  have he (r : ℕ) : e r + 1 = (r+1)*s := Nat.sub_add_cancel (show 0 < (r+1)*s by positivity)
  have hi : Function.Injective e := by
    intro i k hik
    have hx := congrArg (· + 1) hik
    rw [he,he] at hx
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hs hx)
  have sub : (range (n/s)).image e ⊆ range n := by
    intro i h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact mem_range.mpr ((he r).le.trans ((Nat.le_div_iff_mul_le hs).mp (mem_range.mp hr)))
  symm
  refine Eq.trans ?_ (sum_subset sub ?_)
  · rw [sum_image hi.injOn]
    simp_rw [he,cosine_multiple hs]
  · intro i hi' hn
    have hn' : ¬s ∣ i+1 := by
      rintro ⟨m,hm⟩
      cases m with
      | zero => simp at hm
      | succ r =>
        rw [mul_comm] at hm
        exact hn (mem_image.mpr ⟨r,mem_range.mpr ((Nat.le_div_iff_mul_le hs).mpr
          (hm.ge.trans (mem_range.mp hi'))),Nat.succ.inj ((he r).trans hm.symm)⟩)
    rw [cosine_zero hs hn',mul_zero]

end XXZ.PhaseThreeCount
