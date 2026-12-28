import StringsIX.WronskianResult

/-! §2, lines 240–242. Fixing a complementary polynomial P, evaluation
of the Wronskian at u = 1 is a linear functional with trivial kernel
on the solution space. No root regularity or maximal degree is required. -/

namespace XXZ.Annals55.RegularLimit

open AnnalsGibbs StringsIX.Wronskian Complex
open StringsIX.Terminal (angle)
set_option maxHeartbeats 700000

private theorem proportional {J : Type} [Fintype J] (D : Q.Equation J)
    (P A B : ℂ → ℂ) (η : ℂ)
    (hn : ∀ q, q ≠ 0 → D.TQ (D.eval q) → W P (D.eval q) A B η 1 ≠ 0)
    {b c : J → ℂ} (hb : b ≠ 0)
    (h₁ : D.TQ (D.eval b)) (h₂ : D.TQ (D.eval c)) :
    ∃ t : ℂ, c = t • b := by
  let t := W P (D.eval c) A B η 1 / W P (D.eval b) A B η 1
  have ht : t * W P (D.eval b) A B η 1 = W P (D.eval c) A B η 1 :=
    div_mul_cancel₀ _ (hn b hb h₁)
  have hev (w : ℂ) : D.eval (c - t • b) w = D.eval c w - t * D.eval b w := by
    simp only [Q.Equation.eval, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  use t
  apply sub_eq_zero.mp
  by_contra h
  have hs : D.TQ (D.eval (c - t • b)) := by
    intro u
    simp only [hev]
    linear_combination h₂ u - t * h₁ u
  apply hn _ h hs
  simp only [W, hev] at ht ⊢
  linear_combination -ht

variable {p s L N M : ℕ} {z : ℂ} {g h : ℝ} {τ : ℂ → ℂ}
  {a : Fin (N+1) → ℂ} {b c : Fin (M+1) → ℂ}

theorem periodic_unique (hs : 1 < s) (hp : p.Coprime s) (hsum : N+M=L)
    (hz : z ≠ 0) (hno : z^s ≠ (-1:ℂ)^(p*L))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hP : (Q.periodic L N sinh cosh (fun u => τ u / z) (angle p s) z⁻¹).TQ (per a))
    (h₁ : (Q.periodic L M sinh cosh τ (angle p s) z).TQ (per b))
    (h₂ : (Q.periodic L M sinh cosh τ (angle p s) z).TQ (per c)) :
    ∃ t : ℂ, c = t • b := by
  refine proportional (Q.periodic L M sinh cosh τ (angle p s) z)
    (per a) (fun _ => 1) (fun _ => z) (angle p s) ?_ hb h₁ h₂
  intro q hq h
  obtain ⟨d,hd,he,_⟩ := periodic_result hs hp hsum hz hno ha hq hP h
  rw [per_eval,he]
  exact mul_ne_zero hd (pow_ne_zero _ (sh (by simp)))

theorem open_unique (hs : 1 < s) (hp : p.Coprime s) (hsum : N+M=L)
    (hno : ∃ v, orbit (B (angle p s) g h) (angle p s) s v ≠
      orbit (fun x => B (angle p s) g h (-x)) (angle p s) s v)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hP : (Q.openEnds L N sinh cosh τ (angle p s) (-g) (-h)).TQ (ends a))
    (h₁ : (Q.openEnds L M sinh cosh τ (angle p s) g h).TQ (ends b))
    (h₂ : (Q.openEnds L M sinh cosh τ (angle p s) g h).TQ (ends c)) :
    ∃ t : ℂ, c = t • b := by
  refine proportional (Q.openEnds L M sinh cosh τ (angle p s) g h)
    (ends a) (B (angle p s) g h) (fun x => B (angle p s) g h (-x)) (angle p s) ?_ hb h₁ h₂
  intro q hq hq'
  obtain ⟨d,hd,he,_⟩ := open_result hs hp hsum hno ha hq hP hq'
  rw [ends_eval,he]
  exact mul_ne_zero hd (mul_ne_zero (twice (by simp)) (pow_ne_zero _ (sh (by simp))))

#print axioms periodic_unique
#print axioms open_unique
end XXZ.Annals55.RegularLimit

