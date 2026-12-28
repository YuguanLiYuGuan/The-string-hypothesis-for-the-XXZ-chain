import StringsIX.SpinEigen
import StringsIX.WronskianResult
import StringsIX.BoundaryPhysical

/-! Physical version of (wrons) on any prescribed joint eigenline.
The companion Baxter solution comes from complementing the words. -/
noncomputable section
namespace XXZ.StringsIX.Wronskian
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open Complex Matrix
open Terminal (angle)
open scoped Real
variable {L M p s : ℕ} {t g d φ : ℝ} {l : List (Fin L)}
    {τ : ℂ → ℂ} {w : Sector L M → ℂ} {q : Fin (M+1) → ℂ}
set_option maxHeartbeats 1200000

theorem coeff_ne {E : Q.Equation (Fin (M+1))} (h : E.RealSolution q) : q ≠ 0 := by
  intro e
  exact h.1 (by funext z; simp [Q.Equation.eval,e])

theorem periodic_adjacent (hl : l.Nodup) (hall : ∀ j, j ∈ l) (hs : 1 < s) (hp : p.Coprime s)
    (ht : I * (t:ℂ) = angle p s)
    (hn : Q.twist φ ^ s ≠ (-1 : ℂ)^(p*L)) (hw : w ≠ 0)
    (he : ∀ u, transfer M l (I*t) 0 (Q.twist φ) u *ᵥ w = τ u • w)
    (hq : (Q.periodic L M sinh cosh τ (I*t) (Q.twist φ)).RealSolution q) :
    ∀ u : ℂ, u.re ≠ 0 → per q (2*u-I*t) ≠ 0 ∨ per q (2*u+I*t) ≠ 0 := by
  obtain ⟨i,-⟩ := Function.ne_iff.mp hw
  have hM : M ≤ L := by
    rw [← i.2]
    simpa using Finset.card_le_univ i.val
  have hsum : L-M+M=L := Nat.sub_add_cancel hM
  obtain ⟨b,hb⟩ := Reversal.dual_periodic hl hall hsum t φ hw he
  rw [ht] at hq hb ⊢
  obtain ⟨_,_,_,h⟩ := periodic_result hs hp hsum (z:=Q.twist φ)
    (τ:=τ) (exp_ne_zero _) hn (coeff_ne hb) (coeff_ne hq) hb.2.1 hq.2.1
  exact h

theorem open_adjacent (hl : l.Nodup) (hall : ∀ j, j ∈ l) (hs : 1 < s) (hp : p.Coprime s)
    (ht : I * (t:ℂ) = angle p s)
    (hn : ∃ v, orbit (B (angle p s) g d) (angle p s) s v ≠
      orbit (fun u => B (angle p s) g d (-u)) (angle p s) s v)
    (hw : w ≠ 0)
    (he : ∀ u, Open.transfer M l (I*t) 0 (Open.ratio t g) (Open.ratio t d) u *ᵥ w = τ u • w)
    (hq : (Q.openEnds L M sinh cosh τ (I*t) g d).RealSolution q) :
    ∀ u : ℂ, u.re ≠ 0 → ends q (2*u-I*t) ≠ 0 ∨ ends q (2*u+I*t) ≠ 0 := by
  obtain ⟨i,-⟩ := Function.ne_iff.mp hw
  have hM : M ≤ L := by
    rw [← i.2]
    simpa using Finset.card_le_univ i.val
  have hsum : L-M+M=L := Nat.sub_add_cancel hM
  obtain ⟨b,hb⟩ := Reversal.dual_ends hl hall hsum t g d hw he
  rw [ht] at hq hb ⊢
  obtain ⟨_,_,_,h⟩ := open_result hs hp hsum (τ:=τ) hn (coeff_ne hb) (coeff_ne hq) hb.2.1 hq.2.1
  exact h

#print axioms periodic_adjacent
#print axioms open_adjacent
end XXZ.StringsIX.Wronskian
end
