import StringsIX.EndIXAffine

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Pass
namespace Charge
open Matrix
def factorX (m : ℕ) (r : ℝ) := gFactor Q.rational (m+1) (r:ℂ)

theorem scale_change (m : ℕ) (j k : Fin (m+1)) (a : ℂ) (r : ℝ) :
    factorX m r • changeBlock Q.rational r j k a =
      ((1-(r:ℂ))*factorX m 0) • changeBlock Q.rational 0 j k a +
        ((r:ℂ)*factorX m 1) • changeBlock Q.rational 1 j k a := by
  ext x u
  obtain ⟨A,C,h⟩ := affine_B m j.val k.val x u a
  have ht : slot k.val (Pi.single u (1:ℂ)) j.val x = (delta j k • (1:Block)) x u := by
    simp [slot,delta,Fin.ext_iff,Pi.single_apply,Matrix.one_apply]
    split_ifs <;> rfl
  have hh (t : ℝ) : factorX m t * (changeBlock Q.rational t j k a x u) = A+(t:ℂ)*C := by
    rw [factorX,changeBlock,Matrix.sub_apply,← ht]
    exact h _ (good_real t m)
  have h0 := hh 0
  have h1 := hh 1
  rw [Complex.ofReal_zero] at h0
  rw [Complex.ofReal_one] at h1
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  rw [hh r,mul_assoc,mul_assoc (r:ℂ),h0,h1]
  ring

theorem scale_dot (m : ℕ) (j k : Fin (m+1)) (b c : Bool) (r : ℝ) :
    let D := fun y : ℂ => dot (fun a => changeBlock Q.rational y j k a * sectionK Q.rational a b c)
    factorX m r • D r =
      ((1-(r:ℂ))*factorX m 0) • D 0 + ((r:ℂ)*factorX m 1) • D 1 := by
  intro D
  ext x u
  let f := fun (y a : ℂ) => (changeBlock Q.rational y j k a * sectionK Q.rational a b c) x u
  have hh (y : ℂ) : HasDerivAt (f y) (D y x u) 0 :=
    ((regular_change _ _ j k).mul (regular_K _ b c)).has x u
  have he := (hh r).const_mul (factorX m r)
  have hf := ((hh 0).const_mul ((1-(r:ℂ))*factorX m 0)).add
    ((hh 1).const_mul ((r:ℂ)*factorX m 1))
  have hf' : (fun a => factorX m r * f r a) =
      (fun a => (1-(r:ℂ))*factorX m 0*f 0 a + (r:ℂ)*factorX m 1*f 1 a) := by
    funext a
    have hi := congrArg (fun Z : Block => (Z*sectionK Q.rational a b c) x u)
      (scale_change m j k a r)
    simp only [Matrix.smul_mul,add_mul,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply] at hi
    exact hi
  rw [hf'] at he
  exact he.unique hf

#print axioms scale_change
#print axioms scale_dot
end Charge
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
