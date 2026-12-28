import XXZ.PhaseThreeAuxHom
import Mathlib.RingTheory.Polynomial.Wronskian

/-! The actual centre equation (10) in coefficient coordinates. We take
the sign in -X(S'P-SP') literally, so its bilinear coefficient is j-i. -/
noncomputable section
open Finset MvPolynomial
namespace XXZ.Step61.Auxiliary
open Step37.WeightedMap
variable {p b : ℕ}

def eqIndex (i : Idx p b) : ℕ := (finSumFinEquiv i).val
def main (a c : ℕ → ℕ → ℂ) (i : Idx p b) := top a c p b (eqIndex i)

theorem general_low (hpb : p ≤ b) (a c : ℕ → ℕ → ℂ)
    (ha : ∀ i,a i i = 1) (hc : Skew c)
    (f : Idx p b → MvPolynomial (Idx p b) ℂ)
    (h : ∀ i k, out i ≤ k →
      weightedHomogeneousComponent wt k (f i) =
      weightedHomogeneousComponent wt k (main a c i)) :
    Module.Finite (ring f) (MvPolynomial (Idx p b) ℂ) ∧ General f ((p+b).choose p) := by
  refine rank_general f ?_ ?_
  · intro i k hk
    rw [h i k hk.le]
    apply MvPolynomial.funext
    intro x
    rw [main,top_component _ _ hpb, if_neg (show p+b-eqIndex i ≠ k from hk.ne),map_zero]
  · intro x hx
    apply top_only a c hpb ha hc x
    intro l hl
    let i : Idx p b := finSumFinEquiv.symm ⟨l,hl⟩
    have he : eqIndex i = l := by simp [eqIndex,i]
    have hh := hx i
    rw [h _ _ le_rfl,main,top_component _ _ hpb,if_pos (show p+b-eqIndex i = out i from rfl),he] at hh
    exact hh

def ordinary (i j : ℕ) : ℂ := j - (i:ℂ)

theorem ordinary_skew : Skew ordinary where
  flip := fun i j => by unfold ordinary; ring
  zero := fun i j => by simp [ordinary,sub_eq_zero,eq_comm]

def center (i : Idx p b) := main (fun _ _ => 1) ordinary i

theorem center_general (hpb : p ≤ b) :
    Module.Finite (ring (@center p b)) (MvPolynomial (Idx p b) ℂ) ∧
      General (@center p b) ((p+b).choose p) :=
  general_low hpb _ ordinary (fun _ => rfl) ordinary_skew _ (fun _ _ _ => rfl)

theorem center_count {k r : ℕ} (hr : r ≤ k) :
    General (@center (k-r) (k+r)) ((2*k).choose (k-r)) := by
  convert (center_general (show k-r ≤ k+r by omega)).2 using 2
  omega

theorem center_equation (x : Idx p b → ℂ) (i : Idx p b) :
    eval x (center i) =
      eval x (A p b) * ∑ l ∈ range (eqIndex i + 1),
        eval x (P p b l) * eval x (P p b (eqIndex i-l)) +
      ∑ l ∈ range (eqIndex i + 1),
        (((eqIndex i-l : ℕ) : ℂ) - l) * eval x (S p b (leadS ordinary p b) l) *
          eval x (P p b (eqIndex i-l)) := by
  simp only [center, main, top_eval, mixed, ordinary, one_mul]

end XXZ.Step61.Auxiliary

