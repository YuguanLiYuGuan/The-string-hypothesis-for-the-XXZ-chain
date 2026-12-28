import StringsIX.OppIXConserveRows
import StringsIX.OppIXCutIncrements

/-! Extending by an identity and then subtracting the shorter response
preserves the same physical spin sectors. This includes the one-site
increment. Neither statement depends on a large-length limit. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Product Product.ScalarQuotient Gibbs.Bond Gibbs.Centered.Cluster
open Matrix Finset Bethe
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 380000

variable {M n m : ℕ} {η : ℂ}

theorem join_one_preserves {X : Physical n} (h : Preserves X) (m : ℕ) :
    Preserves (Product.join false X (1 : Physical m)) :=
  h.tensor (Preserves.identity m)

theorem sub_preserves {X Y : Physical n} (hX : Preserves X) (hY : Preserves Y) :
    Preserves (X-Y) := by
  intro x y h
  by_cases hx : X x y = 0
  · exact hY x y (fun hy => h (by rw [Matrix.sub_apply,hx,hy,sub_zero]))
  exact hX x y hx

theorem diffF_preserves (F : (k : ℕ) → Physical (k+1)) (h : ∀ k, Preserves (F k))
    (k : ℕ) : Preserves (diffF F k) := by
  cases k with
  | zero => rw [diffF_zero]; exact h 0
  | succ n =>
    rw [diffF_succ]
    exact sub_preserves (h (n+1)) (join_one_preserves (h n) 1)

theorem response_diffF_preserves (hp : Interior M η) (u : ℂ) (k : ℕ) :
    Preserves (diffF (response hp u) k) :=
  diffF_preserves (response hp u) (response_preserves hp u) k

theorem response_diffF_adjoint_preserves (hp : Interior M η) (u : ℂ) (k : ℕ) :
    Preserves (diffF (response hp u) k)ᴴ :=
  (response_diffF_preserves hp u k).adjoint

#print axioms XXZ.StringsIX.Resonance.Opp.join_one_preserves
#print axioms XXZ.StringsIX.Resonance.Opp.sub_preserves
#print axioms XXZ.StringsIX.Resonance.Opp.diffF_preserves
#print axioms XXZ.StringsIX.Resonance.Opp.response_diffF_preserves
#print axioms XXZ.StringsIX.Resonance.Opp.response_diffF_adjoint_preserves
end XXZ.StringsIX.Resonance.Opp
end
