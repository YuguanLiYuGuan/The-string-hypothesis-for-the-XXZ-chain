import XXZ.PhaseFourMinorSpacing
/-! A direct telescoping estimate for (17)-(18). This cancels all
log spacings before the error is bounded. Each displaced tail term is
charged at most twice, except for the first two, once per member. -/
noncomputable section
open Polynomial Finset Real
namespace XXZ.Step70.Volume
open Step68.Shift
variable {n q b p a : ℕ}
namespace Window
variable (w : Window n q b p a)


structure Chain (w : Window n q b p a) where
  rank : Fin q → ℕ
  head : Fin q → Fin q
  zero : ∀ i, rank i = 0 → head i = i ∧ ∃ j, w.order (.inr j) = (i,false)
  link : ∀ i, 0 < rank i → ∃ k j, rank k+1 = rank i ∧ head k = head i ∧
    w.order (.inl (.inl j)) = (k,true) ∧ w.order (.inl (.inr j)) = (i,false)

namespace Chain
variable {w} (c : w.Chain)

/-- B at the unshifted ideal coordinates, B₀ at the left endpoint.
First coordinate is indexed by one in (17) and by rank zero here. -/
structure Control (c : w.Chain) (A B B₀ : Fin q → ℝ) (ε : ℝ) : Prop where
  head : ∀ i, c.rank i = 0 →
    |w.phaseLog w.cost i false-A i| ≤ ε ∧ |w.tailLog i false-B₀ i| ≤ ε
  link : ∀ i k j, c.rank k+1 = c.rank i →
    w.order (.inl (.inl j)) = (k,true) → w.order (.inl (.inr j)) = (i,false) →
    |w.phaseLog w.cost i false-w.phaseLog w.cost k true| ≤ 2*ε ∧
    |w.tailLog k true-B i| ≤ ε ∧ |w.tailLog i false-B k| ≤ ε

def residual (A B B₀ : Fin q → ℝ) (i : Fin q) :=
  w.transferLog i - B i + (B (c.head i) + B₀ (c.head i) - A (c.head i))

variable {c} {A B B₀ : Fin q → ℝ} {ε : ℝ}

theorem Control.charge (h : c.Control A B B₀ ε) (he : w.Equations)
    (hc : center w.η w.v ≠ 0) (i : Fin q) :
    |c.residual A B B₀ i| ≤ (4*(c.rank i:ℝ)+2)*ε := by
  suffices hs : ∀ l : ℕ, ∀ i, c.rank i = l →
       |c.residual A B B₀ i| ≤ (4*(l:ℝ)+2)*ε from hs _ i rfl
  intro l
  induction l with
  | zero =>
    intro i hi
    obtain ⟨h₀,j,hj⟩ := c.zero i hi
    obtain ⟨ha,hb⟩ := h.head i hi
    rw [residual,h₀,w.pointwise_log he hc w.cost i false,w.cost_endpoint j hj]
    push_cast
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  | succ l ih =>
    intro i hi
    obtain ⟨k,j,hr,hx,hk,hj⟩ := c.link i (by omega)
    obtain ⟨ha,hb,hd⟩ := h.link i k j hr hk hj
    have H := ih k (by omega)
    rw [residual,w.pointwise_log he hc w.cost i false,← w.cost_pair j hk hj,← hx]
    rw [residual,w.pointwise_log he hc w.cost k true] at H
    push_cast
    rw [abs_le] at ha hb hd H ⊢
    constructor <;> linarith

end Chain

end Window
end XXZ.Step70.Volume
end
