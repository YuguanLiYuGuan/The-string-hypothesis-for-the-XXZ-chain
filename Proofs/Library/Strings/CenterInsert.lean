import StringsIX.ReturnIXTranslate
import StringsIX.VarIXTranslate
/-! Give the segment sum in either pass exactly the site ordering of
the local operators used with the physical Gibbs covariance estimates.
Reversing the pass reverses the spins in the inserted matrix as well. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 970000
variable (c : Model) {n i d l : ℕ}

def orient (r : Bool) (X : Physical d) :=
  X.submatrix (words (order r d)) (words (order r d))

private theorem outside (r : Bool) (x : Bits (l+d+i)) :
    segment (order r _) x 0 i (by omega) =
      words (order r i) (Product.last r (l+d) i x) := by
  rw [Product.last,Equiv.apply_symm_apply]
  funext j
  simp only [segment,words,Equiv.coe_fn_mk,Function.comp_apply]
  congr 2
  apply Fin.ext
  simp

private theorem inside (r : Bool) (x : Bits (l+d+i)) :
    segment (order r _) x i d (by omega) =
      words (order r d) (Product.last r l d (Product.first r (l+d) i x)) := by
  rw [Product.last,Equiv.apply_symm_apply,Product.first,Equiv.apply_symm_apply]
  funext j
  simp only [segment,words,Equiv.coe_fn_mk,Function.comp_apply]
  congr 2
  apply Fin.ext
  simp
  omega

private theorem initial (r : Bool) (x : Bits (l+d+i)) :
    segment (order r _) x (i+d) l (by omega) =
      words (order r l) (Product.first r l d (Product.first r (l+d) i x)) := by
  rw [Product.first,Equiv.apply_symm_apply,Product.first,Equiv.apply_symm_apply]
  funext j
  simp only [segment,words,Equiv.coe_fn_mk,Function.comp_apply]
  congr 2
  apply Fin.ext
  simp
  omega

theorem atSites_orient (r : Bool) (l i : ℕ) (X : Physical d) :
    atSites (order r (l+d+i)) i X = insertAt r l i (orient r X) := by
  ext x y
  rw [atSites,dite_eq_left (by omega)]
  have h (m : ℕ) (hm : m = l) :
      (1 : Physical m) (segment (order r _) x (i+d) m (by omega))
          (segment (order r _) y (i+d) m (by omega)) =
      (1 : Physical l) (Product.first r l d (Product.first r (l+d) i x))
        (Product.first r l d (Product.first r (l+d) i y)) := by
    subst m
    rw [initial,initial]
    simp only [Matrix.one_apply,Equiv.apply_eq_iff_eq]
  rw [Matrix.of_apply,h _ (by omega),inside r x,inside r y,outside r x,outside r y]
  simp only [insertAt,Product.join,orient,Matrix.of_apply,Matrix.submatrix_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]
  ring

#print axioms atSites_orient
end XXZ.StringsIX.Resonance.Model
end
