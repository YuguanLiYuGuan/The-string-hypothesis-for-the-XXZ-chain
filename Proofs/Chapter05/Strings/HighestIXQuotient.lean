import StringsIX.HighestIXGate

/-! Endpoint part of the extra-site closure in Proposition 5.6.
For output x, j counts inputs different from x. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

def fused (e v : ℂ) (x : Bool) (m j : ℕ) :=
  column (levels c x) (c.eta 0) (origin c e x) m (v+e/2) j

theorem fused_next (e v : ℂ) (x : Bool) (m j : ℕ) :
    fused c e v x (m+1) j = step c e v x x * fused c e (v+c.eta 0) x m j +
      if j=0 then 0 else step c e v x (!x) * fused c e (v+c.eta 0) x m (j-1) := by
  have hp : v+c.eta 0+e/2=v+e/2+c.eta 0 := by ring
  unfold fused step
  rw [hp]
  cases x <;> rfl

def vacuum (e v : ℂ) (x : Bool) :=
  seg (c.eta 0) (if x then v else v+e/2) c.s

theorem diag (e v : ℂ) (x : Bool) (k : Fin c.s) :
    paths (c.eta 0) (position c e x k) c.s (v+e/2) 0 =
      c.phase^k.val * vacuum c e v x := by
  rw [diagonal,vacuum]
  cases x
  · rw [up]; exact back c _ _
  rw [down,show v+e/2-(e/2-k.val*c.eta 0) = v+k.val*c.eta 0 by ring]
  exact move c _ _

theorem extreme (hp : c.p.Coprime c.s) (e v : ℂ) (x : Bool) (j : ℕ) :
    fused c e v x c.s j =
      if j = 0 then Matrix.diagonal (fun i : Fin c.s => c.phase^i.val * vacuum c e v x)
      else 0 := by
  ext i k
  rw [fused,evaluate,onLevel,Matrix.of_apply]
  by_cases hj : j = 0
  · subst j
    rw [ite_eq_left rfl,Nat.add_zero, Matrix.diagonal_apply]
    have he : (levels c x i).val = (levels c x k).val ↔ i=k :=
      Fin.ext_iff.symm.trans (levels c x).injective.eq_iff
    simp only [he]
    by_cases h : i=k
    · subst i
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact diag c e v x k
    rw [ite_eq_right h,ite_eq_right h]
  rw [ite_eq_right hj,Matrix.zero_apply]
  split
  · rename_i h
    exact interior_zero c hp (by omega) (by omega) _ _
  rfl

open Filter
open scoped Topology

theorem Branch_sign {n : ℕ} {z : ℝ} (a : Branch c z n) :
    ∀ᶠ p in 𝓝 0, ∀ i : Space c n,
      c.phase^i.1.val * c.phase^(Bethe.numberDown i.2) * a.line p i =
      (-1:ℂ)^(c.p*n) * a.line p i := by
  filter_upwards [a.sector] with p hp i
  by_cases h : number c i = n
  · rw [← pow_add,← show number c i = i.1.val + Bethe.numberDown i.2 from rfl,h,pow_mul]
    rfl
  rw [hp i h,mul_zero,mul_zero]

#print axioms fused_next
#print axioms extreme
#print axioms Branch_sign
end XXZ.StringsIX.Highest.Ends
end
