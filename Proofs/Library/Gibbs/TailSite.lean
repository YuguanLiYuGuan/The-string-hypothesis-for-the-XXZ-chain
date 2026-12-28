import AnnalsGibbs.BondPair
import AnnalsGibbs.TailMatrix

/-! The middle interval starts at l or k depending on tensor order. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000
variable {n l d k : ℕ}

def offset (r : Bool) (l k : ℕ) := if r then k else l

theorem unitBlock_away (r : Bool) (l d k : ℕ) (i j : Bits d) {p : ℕ}
    (hp : p < offset r l k ∨ offset r l k + d ≤ p) : Away (unitBlock r l d k i j) p := by
  intro a b
  have first : ∀ h : ℕ, h < l →
      Commute (unitBlock r l d k i j) (E (l+d+k) (leftStart r k+(leftStart r d+h)) a b) := by
    intro h hh
    rw [← left_E r k (n:=l+d) (i:=leftStart r d+h) (by unfold leftStart; split <;> omega),
      ← left_E r d hh]
    change Commute _ (join r (join r _ (1 : Physical d)) (1 : Physical k))
    simp only [Commute, SemiconjBy,unitBlock,join_mul,one_mul,mul_one]
  have last : ∀ h : ℕ, h < k →
      Commute (unitBlock r l d k i j) (E (l+d+k) (rightStart r (l+d)+h) a b) := by
    intro h hh
    rw [← right_E r (l+d) hh]
    change Commute _ (join r (1 : Physical (l+d)) _)
    simp only [Commute,SemiconjBy,unitBlock,join_mul,one_mul,mul_one]
  by_cases hn : p < l+d+k
  · have choice : (∃ h < l, p = leftStart r k+(leftStart r d+h)) ∨
        (∃ h < k, p = rightStart r (l+d)+h) := by
      cases r <;> simp only [offset,leftStart,rightStart,ite_true,ite_false,Bool.false_eq_true] at hp ⊢
      · rcases hp with h|h
        · exact Or.inl ⟨p,h,by omega⟩
        · exact Or.inr ⟨p-(l+d),by omega,by omega⟩
      · rcases hp with h|h
        · exact Or.inr ⟨p,h,by omega⟩
        · exact Or.inl ⟨p-(k+d),by omega,by omega⟩
    rcases choice with ⟨h,hh,rfl⟩|⟨h,hh,rfl⟩
    · exact first h hh
    · exact last h hh
  · have eq : E (l+d+k) p a b = 1 := by
      unfold E
      rw [← tensor_one (l+d+k)]
      congr 1
      funext j
      exact ite_eq_right (by omega)
    rw [eq]
    exact Commute.one_right _

#print axioms unitBlock_away
end XXZ.AnnalsGibbs.Gibbs.Bond
end
