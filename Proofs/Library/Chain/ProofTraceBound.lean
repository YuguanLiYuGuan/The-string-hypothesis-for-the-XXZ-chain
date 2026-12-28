import ProofTraceCuts

/-! Two exponential errors, with constants independent of both lengths. -/
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass.Periodic
open AnnalsGibbs
open Matrix Finset Product StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits)
open StringsIX.Resonance.Opp (Both transport)
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Letter → ℂ → Matrix ι ι ℂ}
  {e f : ι → ℂ} {b z Δ B K δ : ℝ}

variable [Nonempty ι]

def coeffLong (ι : Type) [Fintype ι] (B K : ℝ) :=
  card ι * (card ι * (card ι * (Real.sqrt K * (Real.sqrt K * B * B) * B)))

def coeffShort (ι : Type) [Fintype ι] (B K : ℝ) :=
  card ι * (card ι * (Real.sqrt K * (Real.sqrt K * B * B) * B))

theorem long_bound (h : CapsR H e f b z Δ B K δ) (l n : ℕ) :
    Both (rootAt b z Δ) (longError H e f l n) (coeffLong ι B K * Real.exp (-δ*n)) := by
  have hd (j i : ι) : ‖derR H 1 false j i‖ ≤ B := by
    simpa only [derC_zero,norm_zero,add_zero,mul_one,Nat.cast_one] using h.der 1 0 j i
  unfold longError
  refine (Both.sum fun j => Both.sum fun a => Both.sum fun i => Both.attach
    (Both.attach (Both.of_norm (hd j i)) (Both.of_norm (h.norm l a j)) h.kg.le h.cut)
    (h.res n i a) h.kg.le h.cut).le ?_
  unfold coeffLong card
  exact le_of_eq (by ring)

theorem short_bound (h : CapsR H e f b z Δ B K δ) (l n : ℕ) :
    Both (rootAt b z Δ) (shortError H e f l n) (coeffShort ι B K * Real.exp (-δ*l)) := by
  unfold shortError
  refine (Both.sum fun j => Both.sum fun a => Both.attach
    (Both.attach (Both.of_norm (h.firstCol j)) (h.res l a j) h.kg.le h.cut)
    (Both.of_norm (h.row n a)) h.kg.le h.cut).le ?_
  unfold coeffShort card
  exact le_of_eq (by ring)

theorem bound (hl : Laws H e f) (h : CapsR H e f b z Δ B K δ) (l n : ℕ) :
    Both (rootAt b z Δ) (term H l n - retained H e f l n)
      (max (coeffLong ι B K) (coeffShort ι B K) * (Real.exp (-δ*n) + Real.exp (-δ*l))) := by
  rw [two_cuts hl, mul_add]
  exact ((long_bound h l n).plus (short_bound h l n)).le
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

#print axioms long_bound
#print axioms short_bound
#print axioms bound
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass.Periodic
end
