import AFOBondMargins
import StringsIX.MuIXMiddle

/-! Tensor placement for the exact interval used in TraceLimit.middle. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Matrix
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000
variable {N R k d l : ℕ}
open Bethe XXZ.AnnalsGibbs.Distinct.ColumnTrace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid

open Gibbs XXZ.StringsIX.TraceLimit

theorem prefix_identity (p : ℕ) (X : Product.Physical d) :
    translateSites (p+d) p (embed (show d ≤ p+d by omega) X) =
      Product.join false (1 : Product.Physical p) X := by
  ext x y
  have he : Product.first false p d x = Product.first false p d y ↔
      ∀ i : Fin (p+d), (i.val < p ∨ p+d ≤ i.val) → x i = y i := by
    constructor
    · intro hu i hi
      let j : Fin p := ⟨i.val,by omega⟩
      have eq : j.castAdd d = i := Fin.ext rfl
      rw [← eq]
      exact congrFun hu j
    intro hu
    funext j
    exact hu (j.castAdd d) (Or.inl j.isLt)
  have hx (v : Bits (p+d)) :
      Product.last false p d v = (fun j : Fin d => v ⟨j.val+p, by omega⟩) := by
    funext j
    change v (j.natAdd p) = _
    exact congrArg v (Fin.ext (Nat.add_comm p j.val))
  rw [translate_entry _ le_rfl]
  simp only [Product.join,Matrix.of_apply,Matrix.one_apply,he,hx,ite_mul,one_mul,zero_mul]

theorem translated_insertAt (p q : ℕ) (X : Product.Physical d) :
    translateSites (p+d+q) p (embed (show d ≤ p+d+q by omega) X) =
      insertAt false p q X := by
  rw [← embed_translate (show d ≤ p+d by omega) le_rfl (show p+d ≤ p+d+q by omega),
    prefix_identity,embed_add]
  rfl

theorem middle_mean (z Δ t : ℝ) (p : ℕ) (X : (j : ℕ) → Product.Physical (j+1)) (j : ℕ) :
    Centered.mean (freeExponent t z Δ (p+(j+1)+p)) (middle X j (p+(j+1)+p)) =
      Centered.mean (freeExponent t z Δ (p+(j+1)+p)) (insertAt false p p (X j)) := by
  rw [(middle_place (U:=X) (show j < p+(j+1)+p by omega) (freeExponent t z Δ)).1,
    show (p+(j+1)+p-j-1)/2 = p by omega,show p+(j+1)+p-(p+j+1) = p by omega]
  rfl

#print axioms translated_insertAt
#print axioms middle_mean
end XXZ.StringsIX.FiniteDifference.Bonds
end
