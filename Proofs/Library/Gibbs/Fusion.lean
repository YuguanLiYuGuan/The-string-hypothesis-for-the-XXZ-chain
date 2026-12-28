import AnnalsGibbs.Compact
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! §2 finite sums and the last level of Proposition 3.2.
The scalar calculation is on regular evaluations of the shifted Q's.
We do not assume that the samples are independently distributed. -/
noncomputable section
open Filter Real Finset
open scoped Topology Classical
namespace XXZ.AnnalsGibbs.Inversion
set_option maxHeartbeats 850000

def F (q h : ℕ → ℂ) (i j : ℕ) : ℂ :=
  q i * q j * ∑ l ∈ Ico i j, h l / (q l * q (l+1))

def normalized (q h : ℕ → ℂ) (s : ℕ) :=
  F q h 0 s * F q h 1 (s+1) / (h 0 * h s)

variable {q h : ℕ → ℂ} {s : ℕ}

theorem edges (hs : 0 < s) (q h : ℕ → ℂ) :
    let T := ∑ l ∈ Ico 1 s, h l / (q l * q (l+1))
    F q h 0 s = q 0 * q s * (T + h 0 / (q 0*q 1)) ∧
    F q h 1 (s+1) = q 1 * q (s+1) * (T + h s / (q s*q (s+1))) ∧
    F q h 0 (s+1) = q 0 * q (s+1) *
      (T + h 0 / (q 0*q 1) + h s / (q s*q (s+1))) := by
  dsimp only [F]
  rw [sum_Ico_succ_top (show 1 ≤ s from hs), sum_Ico_succ_top (Nat.zero_le s),
      sum_eq_sum_Ico_succ_bot hs]
  simp only [Nat.zero_add, add_comm, and_self]

theorem finite_fusion (hs : 0 < s)
    (hq : q 0 ≠ 0) (hb : q 1 ≠ 0) (hc : q s ≠ 0) (hd : q (s+1) ≠ 0) :
    F q h 0 s * F q h 1 (s+1) = h 0 * h s + F q h 1 s * F q h 0 (s+1) := by
  obtain ⟨hA,hB,hD⟩ := edges hs q h
  rw [hA,hB,hD]
  unfold F
  field_simp
  ring

theorem ordinary (hs : 0 < s)
    (hq : q 0 ≠ 0) (hb : q 1 ≠ 0) (hc : q s ≠ 0) (hd : q (s+1) ≠ 0)
    (hh : h 0 * h s ≠ 0) :
    normalized q h s - 1 = F q h 1 s * F q h 0 (s+1) / (h 0 * h s) := by
  rw [normalized,finite_fusion hs hq hb hc hd,add_div,div_self hh,add_sub_cancel_left]

theorem cycle {ω : ℂ} (hs : 0 < s) (ho : ω^2 = 1)
    (h₀ : h 0 ≠ 0) (h₁ : h s ≠ 0) (hQ : q 0 ≠ 0) (hQ' : q 1 ≠ 0)
    (ha : q s = ω * q 0) (hb : q (s+1) = ω * q 1) :
    normalized q h s =
      (1 + ω * (F q h 1 s / h 0)) * (1 + ω * (F q h 1 s / h s)) := by
  have hw : ω ≠ 0 := by intro he; simp [he] at ho
  obtain ⟨hA,hB,-⟩ := edges hs q h
  rw [normalized,hA,hB]
  unfold F
  rw [ha,hb]
  generalize (∑ l ∈ Ico 1 s, h l / (q l * q (l+1))) = T
  field_simp
  rcases sq_eq_one_iff.mp ho with e|e <;> rw [e] <;> ring

/-- A uniform bound for p is sufficient even when C*/h₀ is not small
on every sample. -/
theorem cycle_estimate {P ω X r : ℂ} {A H : ℝ}
    (hp : P = (1 + ω * X) * (1 + r * (ω * X))) (hw : ‖ω‖ = 1)
    (ha : ‖P‖ ≤ A) (hr : ‖r‖ ≤ H) :
    ‖P-1‖ ≤ (2+A+3*H) * ‖X‖ := by
  have hn : ‖ω * X‖ = ‖X‖ := by rw [norm_mul,hw,one_mul]
  have ha' := (norm_nonneg P).trans ha
  have hr' := (norm_nonneg r).trans hr
  by_cases hx : ‖X‖ ≤ 1
  · have he : P-1 = ((1 + ω * X) * r + 1) * (ω * X) := by rw [hp]; ring
    rw [he,norm_mul,hn]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_one,norm_mul]
    have hl := norm_add_le (1:ℂ) (ω * X)
    rw [norm_one,hn] at hl
    nlinarith [mul_le_mul (show ‖1+ω*X‖ ≤ 2 by linarith) hr (norm_nonneg _) (by norm_num)]
  · have hl := norm_sub_le P 1
    rw [norm_one] at hl
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx) (show 0 ≤ 2+A+3*H by positivity)]
end XXZ.AnnalsGibbs.Inversion
end
