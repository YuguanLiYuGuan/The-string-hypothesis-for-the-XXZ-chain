import XXZ.PhaseFourMinorRowChain

/-! Endpoint contributions in (15) from rowwise estimates in (16).
Unselected roots can be multiple. Their size enters by a single sum. -/
noncomputable section
open Polynomial Finset Real
namespace XXZ.Step70.Volume
open Step68.Shift
variable {n q b p a : ℕ}
namespace Window
variable (w : Window n q b p a)

namespace Chain
variable {w} (c : w.Chain)

def value (A : Fin q → ℝ) (S : Fin q → Bool → ℝ) :=
  ∑ i, (A (c.head i) + (S i true + S i false)/2)

def tails (B B₀ : Fin q → ℝ) (i : Fin q) :=
  |B i| + |B (c.head i)| + |B₀ (c.head i)| +
  |w.tailLog i true| + |w.tailLog i false|

variable {c} {A B B₀ : Fin q → ℝ} {ε : ℝ} {k : ℕ} {S : Fin q → Bool → ℝ}

theorem Control.local_error (h : c.Control A B B₀ ε) (he : w.Equations)
    (hc : center w.η w.v ≠ 0) (i : Fin q)
    (hs : ∀ e, |w.shiftLog w.cost i e-S i e| ≤ ε) :
    |w.localSum w.cost i - (A (c.head i)+(S i true+S i false)/2)| ≤
      (4*(c.rank i:ℝ)+3)*ε+c.tails B B₀ i := by
  have hx := h.charge he hc i
  have hu := hs true
  have hv := hs false
  rw [residual] at hx
  rw [abs_le] at hx hu hv
  rw [localSum,tails,abs_le]
  have hh := abs_le.mp (le_refl |B (c.head i)|)
  have hg := abs_le.mp (le_refl |B₀ (c.head i)|)
  have hi := abs_le.mp (le_refl |B i|)
  have hp := abs_le.mp (le_refl |w.tailLog i true|)
  have hm := abs_le.mp (le_refl |w.tailLog i false|)
  constructor <;> linarith only [hx,hu,hv,hh,hg,hi,hp,hm]

theorem Control.comparison (h : c.Control A B B₀ ε) (he : w.Equations)
    (hc : center w.η w.v ≠ 0) (hr : Function.Injective w.root)
    (hg : ∀ j, w.γ j ≠ 0) (hε : 0 ≤ ε)
    (hk : ∀ i, c.rank i ≤ k)
    (hs : ∀ i e, |w.shiftLog w.cost i e-S i e| ≤ ε) :
    |w.mainTerm - c.value A S| ≤
      q*((4*(k:ℝ)+3)*ε) + ∑ i, c.tails B B₀ i := by
  rw [w.measured he hc hr hg,value,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hr' : ∑ _ : Fin q, (4*(k:ℝ)+3)*ε = q*((4*(k:ℝ)+3)*ε) := by simp
  rw [←hr',←sum_add_distrib]
  refine sum_le_sum fun i _ => (h.local_error he hc i (hs i)).trans ?_
  have hd : (c.rank i:ℝ) ≤ k := by exact_mod_cast hk i
  gcongr

end Chain

end Window
end XXZ.Step70.Volume
end
