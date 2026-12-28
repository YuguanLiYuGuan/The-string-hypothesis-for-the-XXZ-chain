import XXZ.Paper93BJCLower
import XXZ.Paper93BJCPerturb

/-! Proposition 3.7, last paragraph of Appendix A.  Coprimality on the
closed coefficient ball follows from (PS-lower) over the whole plane. -/

noncomputable section
open Polynomial Real
namespace XXZ.Paper93B.JC
open Step33 Step34 Step37 FcWronskian Step61.Auxiliary Step61.Site

theorem actual_coprime (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ} {O : Mat n} {H : ℂ → FcMat n}
      {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ},
    1 ≤ n → d.Coprime m → 0 < d → d < m → Homogeneous n m d O H A B τ →
    ∀ {R f P : Word n → ℂ[X]}, CT.Realized A τ m d R f P → CT.Attached A B m d R f P →
    ∀ (i : Word n) {k : ℕ} (x : Values k 0), centerPolynomial x = f i →
    ∀ y : Values k 0, ‖y-x‖ ≤ exp (-C*n*log (2*n)) →
      IsCoprime (first y) (second ordinary y) := by
  obtain ⟨c,hc,h⟩ := actual_lower
  refine ⟨2*(2+c),by positivity,?_⟩
  intro n d O H A B τ hn hd h₀ h₁ hh R f P hr ha i k x hx y hy
  obtain ⟨hk,hl⟩ := h hm hd h₀ h₁ hh hr ha i x hx
  exact coprime_of_change hl
    (radius hn ((Nat.le_mul_of_pos_right k (by omega : 0 < m)).trans hk) hc hy)

end XXZ.Paper93B.JC
