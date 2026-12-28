import StringsIX.OppIXCutWord

/-! Every derivative term in (der) is an actual physical product.
The two auxiliary sums at that site contract in the original order.
Only the equality of the three segment lengths is used to transport
the operator to the full chain. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Product
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset
set_option maxHeartbeats 720000

theorem error_entry (M n : ℕ) (η u G d : ℂ) (r : Bool) (i j : DoubleIndex M M)
    (x y : Bits n) :
    Opp.error M n η u G d (Product.order r n) i j x y =
      chainError (localK M η u G) d (path r x y) i j := by
  have h (z : ℂ) : Opp.pair M n η u G z (Product.order r n) i j x y =
      chainK (localK M η u G) (path r x y) z i j := P_entry M n η u G z r i j x y
  simp only [Opp.error,chainError,derivM,Matrix.sub_apply,Matrix.smul_apply,path_length,h]

private theorem three_segments (M p q : ℕ) (η u G d : ℂ) (r : Bool)
    (i j : DoubleIndex M M) (x y : Bits (p+1+q)) :
    (∑ a, ∑ b, Product.join r
      (Product.join r (P M p η u G 0 r a j) (Opp.error M 1 η u G d (Product.order r 1) b a))
      (P M q η u G 0 r i b)) x y = wordSite (localK M η u G) d (path r x y) p i j := by
  let x₁ := Product.first r (p+1) q x
  let y₁ := Product.first r (p+1) q y
  let A := path r (Product.first r p 1 x₁) (Product.first r p 1 y₁)
  let B := path r (Product.last r p 1 x₁) (Product.last r p 1 y₁)
  let C := path r (Product.last r (p+1) q x) (Product.last r (p+1) q y)
  have ha : A.length = p := path_length _ _ _
  have hb : B.length = 1 := path_length _ _ _
  have he : path r x y = A++B++C := by
    rw [path_join (n:=p+1) (m:=q),path_join (n:=p) (m:=1)]
  have hw := wordSite_append (localK M η u G) d A B C hb
  rw [ha] at hw
  rw [he,hw]
  simp only [Matrix.sum_apply,Product.join,Matrix.of_apply,P_entry,error_entry]
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  dsimp only [A,B,C,x₁,y₁]
  ring

private theorem transport_segments (M p q n : ℕ) (η u G d : ℂ) (r : Bool)
    (i j : DoubleIndex M M) (h : p+1+q=n) (x y : Bits n) :
    (∑ a, ∑ b, transport h (Product.join r
      (Product.join r (P M p η u G 0 r a j) (Opp.error M 1 η u G d (Product.order r 1) b a))
      (P M q η u G 0 r i b))) x y = wordSite (localK M η u G) d (path r x y) p i j := by
  subst n
  exact three_segments M p q η u G d r i j x y

theorem site_entry (M n : ℕ) (η u G d : ℂ) (r : Bool) (i j : DoubleIndex M M)
    (k : Fin n) (x y : Bits n) :
    site M n η u G d r i j k x y = wordSite (localK M η u G) d (path r x y) k.val i j :=
  transport_segments M k.val (n-k.val-1) n η u G d r i j (by omega) x y

theorem site_center (M n : ℕ) (η u G d : ℂ) (r : Bool) (i j : DoubleIndex M M)
    (k : Fin n) :
    site M n η u G d r i j k = site M n η u G 0 r i j k - d • P M n η u G 0 r i j := by
  ext x y
  have hk : k.val < (path r x y).length := by rw [path_length]; exact k.isLt
  rw [Matrix.sub_apply,Matrix.smul_apply,site_entry,site_entry,P_entry,wordSite_center _ d _ hk]
  rfl

theorem error_sum (M n : ℕ) (η u G d : ℂ) (r : Bool) (i j : DoubleIndex M M) :
    Opp.error M n η u G d (Product.order r n) i j =
      ∑ k, site M n η u G d r i j k := by
  ext x y
  rw [error_entry,chainError_sum d (localK_smooth M η u G),path_length]
  simp only [Matrix.sum_apply,site_entry]
  exact (Fin.sum_univ_eq_sum_range
    (fun k => wordSite (localK M η u G) d (path r x y) k i j) n).symm

theorem derivative_sum (M n : ℕ) (η u G : ℂ) (r : Bool) (i j : DoubleIndex M M) :
    derivM (fun z => P M n η u G z r i j) = ∑ k, site M n η u G 0 r i j k := by
  simpa only [Opp.error,mul_zero,zero_smul,sub_zero,P] using error_sum M n η u G 0 r i j

#print axioms XXZ.StringsIX.Resonance.Opp.error_entry
#print axioms XXZ.StringsIX.Resonance.Opp.site_entry
#print axioms XXZ.StringsIX.Resonance.Opp.site_center
#print axioms XXZ.StringsIX.Resonance.Opp.error_sum
#print axioms XXZ.StringsIX.Resonance.Opp.derivative_sum
end XXZ.StringsIX.Resonance.Opp
end
