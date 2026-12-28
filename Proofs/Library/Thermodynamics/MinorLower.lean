import XXZ.PhaseFourMinorBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Product of the poor conditioning factors is taken over the small rank r
only. The b directions outside the interpolation space have a separate bound. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step70.Volume
variable {m b r : Type} {𝕜 : Type} [NormedField 𝕜]

def Entry (A : Matrix m b 𝕜) (R : ℝ) : Prop := ∀ i j, ‖A i j‖ ≤ R

theorem Entry.prod [Fintype b] {A : Matrix m b 𝕜} {B : Matrix b r 𝕜} {s t : ℝ}
    (ha : Entry A s) (hb : Entry B t) :
    Entry (A*B) (Fintype.card b * (s*t)) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have h (k : b) : ‖A i k * B k j‖ ≤ s*t := by
    rw [norm_mul]
    exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) ((norm_nonneg _).trans (ha i k))
  simpa using Finset.sum_le_sum (s:=univ) (fun k _ => h k)

variable [Fintype m] [DecidableEq m] [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
def adjCost (m : Type) [Fintype m] (z t : ℝ) := 1 + (Fintype.card m:ℝ)*z*t

theorem lower (A : Matrix m m 𝕜) (B : Matrix m b 𝕜) (C : Matrix b m 𝕜)
    (D : Matrix b b 𝕜) (W : Matrix m r 𝕜) (Z : Matrix r m 𝕜)
    (H : Matrix m m 𝕜) (K : Matrix m b 𝕜) (L : Matrix b m 𝕜) (M : Matrix b b 𝕜)
    (hi : fromBlocks A B C D * fromBlocks H K L M = 1)
    {z s t : ℝ} (hz : 0 ≤ z) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hw : Entry W z) (hx : Entry Z z) (hh : Entry H (t*t)) (hk : Entry K (t*s))
    (hl : Entry L (s*t)) (hm : Entry M (s*s)) :
    ‖(A-W*Z).det‖ ≤ ‖(fromBlocks A B C D).det‖ *
      (((Fintype.card r + Fintype.card b).factorial : ℝ) *
       (adjCost m z t ^ Fintype.card r * s ^ Fintype.card b)^2) := by
  rw [correction A B C D W Z H K L M hi,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h₁ : Entry ((1 : Matrix r r 𝕜) - Z*H*W) (adjCost m z t * adjCost m z t) := by
    intro i j
    rw [Matrix.sub_apply]
    have h0 : ‖(1 : Matrix r r 𝕜) i j‖ ≤ 1 := by
      rw [Matrix.one_apply]
      split <;> simp
    refine (norm_sub_le _ _).trans ((add_le_add h0 (((hx.prod hh).prod hw) i j)).trans ?_)
    unfold adjCost
    have ht' : 0 ≤ (Fintype.card m:ℝ) * z * t := by positivity
    linarith only [ht']
  have h₂ : Entry (-(Z*K)) (adjCost m z t*s) := by
    intro i j
    rw [Matrix.neg_apply,norm_neg]
    apply ((hx.prod hk) i j).trans
    unfold adjCost
    linarith only [hs]
  have h₃ : Entry (L*W) (s*adjCost m z t) := by
    intro i j
    apply ((hl.prod hw) i j).trans
    unfold adjCost
    linarith only [hs]
  simpa only [prod_const,card_univ,sq] using
    two_weights _ _ _ _ (fun _ => adjCost m z t) (fun _ => adjCost m z t)
      s s h₁ h₂ h₃ hm

end XXZ.Step70.Volume
end

