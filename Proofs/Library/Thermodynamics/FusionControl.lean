import XXZ.PhaseFourFusionSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The product estimate starts the induction, even if one of its two
factors is extremely small. The constants below are independent of the two
values of Q at the ends of the parent segment. -/
noncomputable section
namespace XXZ.Step70.Fusion
open Data

lemma upper {z : ℂ} : ‖z‖ ≤ 1 + ‖z-1‖ := by
  simpa [add_comm] using norm_add_le (z-1) (1:ℂ)

lemma lower {z : ℂ} : 1 ≤ ‖z‖ + ‖z-1‖ := by
  simpa using norm_sub_le z (z-1)

lemma control {z w p q a b u : ℂ} {δ : ℝ}
    (hs : δ ≤ 1/64)
    (hp : ‖z*w-1‖ ≤ δ) (hq : ‖p*q-1‖ ≤ δ)
    (ha : ‖a‖ ≤ δ) (hb : ‖b‖ ≤ δ)
    (hc : ‖w‖ ≤ 2) (hl : z*(q-1) = a * u) (hr : w*(u-1) = b*q) :
    ‖p-1‖+‖q-1‖ ≤ 32*δ := by
  have hδ := (norm_nonneg _).trans ha
  have hm : z*w*(q-1) = a*(w+b*q) := by
    rw [←hr, mul_right_comm z,hl]
    ring
  have hp' := lower (z:=z*w)
  have h₁ : ‖z*w‖ * ‖q-1‖ ≤ δ * (2 + δ * (1+‖q-1‖)) := by
    rw [←norm_mul,hm,norm_mul]
    refine mul_le_mul ha ?_ (norm_nonneg _) hδ
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add hc (mul_le_mul hb upper (norm_nonneg _) hδ)
  have h₂ : ‖q-1‖ ≤ 6*δ := by
    have hq0 := norm_nonneg (q-1)
    have h3 : 2 + δ * (1+‖q-1‖) ≤ 3 + ‖q-1‖ := by
      nlinarith
    have hh := h₁.trans (mul_le_mul_of_nonneg_left h3 hδ)
    nlinarith
  have h₃ : ‖(p-1)*q‖ ≤ 7*δ := by
    rw [show (p-1)*q = (p*q-1)-(q-1) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [norm_mul] at h₃
  have h₄ : 1/2 ≤ ‖q‖ := by linarith [lower (z:=q)]
  nlinarith [norm_nonneg (p-1)]


namespace Data
variable (f : Data) {δ : ℝ} {i k j : ℤ}

def Good (δ : ℝ) (i j : ℤ) := ‖f.Z i j-1‖+‖f.W i j-1‖ ≤ 32*δ
def ProductBound (δ : ℝ) (i j : ℤ) := ‖f.p i j-1‖ ≤ δ

lemma nonzero (hs : δ ≤ 1/64) (hp : f.ProductBound δ i j) :
    f.A i j ≠ 0 ∧ f.B i j ≠ 0 := by
  unfold ProductBound p at hp
  constructor <;> intro he <;> simp [he] at hp <;> linarith

theorem propagate (hs : δ ≤ 1/64)
    (ri : f.Regular i) (rk : f.Regular k) (rj : f.Regular j)
    (hp : f.ProductBound δ i j)
    (hx : f.ProductBound δ i k) (hy : f.ProductBound δ k j)
    (hl : ‖f.cL i k j‖ ≤ δ) (hr : ‖f.cR i k j‖ ≤ δ) :
    (f.Good δ i k ∨ f.Good δ k j) ∧
      (f.Good δ i j → f.Good δ i k ∧ f.Good δ k j) := by
  obtain ⟨hL,hR⟩ := f.balances ri rk rj (f.nonzero hs hy).1 (f.nonzero hs hx).2
  have h0 : ‖f.Z i j * f.W i j - 1‖ ≤ δ := by rw [f.product ri rj];exact hp
  have lt : ‖f.W i j‖ ≤ 2 → f.Good δ i k := by
    intro h
    exact control hs h0 (by rw [f.product ri rk];exact hx) hl hr h hL hR
  have rt : ‖f.Z i j‖ ≤ 2 → f.Good δ k j := by
    intro h
    rw [Good,add_comm]
    exact control hs (by rw [mul_comm];exact h0)
      (by rw [mul_comm,f.product rk rj];exact hy) hr hl h hR hL
  constructor
  · by_cases h : ‖f.W i j‖ ≤ 2
    · exact Or.inl (lt h)
    apply Or.inr
    apply rt
    have h' := (upper (z:=f.Z i j*f.W i j)).trans (add_le_add_right h0 1)
    rw [norm_mul] at h'
    by_contra! hu
    nlinarith
  intro h
  unfold Good at h
  exact ⟨lt (by linarith [upper (z:=f.W i j),norm_nonneg (f.Z i j-1)]),
    rt (by linarith [upper (z:=f.Z i j),norm_nonneg (f.W i j-1)])⟩

end Data
end XXZ.Step70.Fusion
