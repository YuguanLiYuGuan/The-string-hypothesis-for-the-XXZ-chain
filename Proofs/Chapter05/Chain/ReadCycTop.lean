import ReadCyc

/-! Comparison on e₀ ⊗ e₀ by the last down spin. No spectral
factor is inverted, so the formula includes the exceptional values. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends.Reading.Cyc
open Complex Step61.Site.Fusion Matrix Filter
open scoped Topology

variable (c : Resonance.Model)

def invJ : Matrix c.Core c.Core (Mat c.s) :=
  Matrix.diagonal fun j => (c.midWeight j / Spin.p (c.eta 0) 1) • (1 : Mat c.s)

theorem inverse (hp : c.p.Coprime c.s) : J c * invJ c = 1 ∧ invJ c * J c = 1 := by
  have h : Spin.p (c.eta 0) 1 ≠ 0 := c.midWeight_ne hp 0
  constructor <;> rw [J,invJ,diagonal_mul_diagonal,Matrix.diagonal_eq_one] <;>
    funext j <;> rw [Pi.one_apply,smul_mul_assoc,one_mul,smul_smul]
  · rw [show Spin.p (c.eta 0) 1 / c.midWeight j * (c.midWeight j / Spin.p (c.eta 0) 1) =
      1 by have hj := c.midWeight_ne hp j; field_simp,one_smul]
  rw [show c.midWeight j / Spin.p (c.eta 0) 1 * (Spin.p (c.eta 0) 1 / c.midWeight j) =
    1 by have hj := c.midWeight_ne hp j; field_simp,one_smul]

def flatten (Z : Matrix c.Core c.Core (Mat c.s)) : Operator c :=
  Matrix.of fun a b => Z a.1 b.1 a.2 b.2

def X (e v : ℂ) := flatten c
  (J c * (R c e v c.s).submatrix c.enter c.enter * invJ c)

def Y (e v : ℂ) := flatten c (R c e (v+c.eta 0) (c.s-2))

def topX (e v : ℂ) :=
  sinh (v+((c.s:ℂ)-1)*c.eta 0) * seg (c.eta 0) (v+e/2) (c.s-1)

def topY (e v : ℂ) := seg (c.eta 0) (v+c.eta 0+e/2) (c.s-2)

theorem small_column (e v : ℂ) (j : c.Core) (i : Fin c.s) :
    R c e (v+c.eta 0) (c.s-2) j 0 i c.topHeight =
      if j=0 ∧ i=c.topHeight then topY c e v else 0 := by
  rw [R, Matrix.of_apply, entry,basis,strip]
  change (if j.val ≤ 0 then _ else _) = _
  by_cases h : j = 0
  · subst j
    simp only [show (0:c.Core).val=0 from rfl,le_refl,ite_true,Nat.sub_zero,
      initial,Ends.diagonal,sub_zero, true_and]
    simp [seg,topY,Fin.ext_iff,Resonance.Model.topHeight]
  rw [ite_eq_right (show ¬j.val ≤ 0 from fun h' =>
    h (Fin.ext (show j.val=0 by omega))),ite_eq_right (fun p => h p.1)]

theorem main_column (e v : ℂ) (j : c.Core) (i : Fin c.s) :
    R c e v c.s (c.enter j) (c.enter 0) i c.topHeight =
      if j=0 ∧ i=c.topHeight then topX c e v else 0 := by
  rw [R,Matrix.of_apply,entry,basis,strip]
  simp only [Resonance.Model.enter,show (0:c.Core).val=0 from rfl]
  by_cases h : j = 0
  · subst j
    simp only [show (0:c.Core).val=0 from rfl,le_refl,ite_true,Nat.sub_self,
      initial,Ends.diagonal,sub_zero, true_and]
    simp [seg,topX,Fin.ext_iff,Resonance.Model.topHeight,Nat.cast_sub c.hs]
  rw [ite_eq_right (show ¬j.val+1 ≤ 0+1 from fun h' =>
    h (Fin.ext (show j.val=0 by omega))),ite_eq_right (fun p => h p.1)]

theorem highest_X (hp : c.p.Coprime c.s) (e v : ℂ) :
    X c e v *ᵥ highest c = topX c e v • highest c := by
  rw [highest,ket,Matrix.mulVec_single_one]
  funext ⟨j,i⟩
  rw [Matrix.col_apply,X,flatten,Matrix.of_apply,invJ,J,mul_diagonal,diagonal_mul,
      smul_mul_assoc,one_mul,mul_smul_comm,mul_one,Matrix.submatrix_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,main_column,Pi.smul_apply,Pi.single_apply,
    Prod.mk.injEq]
  by_cases h : j=0 ∧ i=c.topHeight
  · have hn := c.midWeight_ne hp 0
    rw [h.1,h.2]
    simp [show Spin.p (c.eta 0) 1 = c.midWeight 0 from rfl,div_self hn]
  simp [h]

theorem highest_Y (e v : ℂ) :
    Y c e v *ᵥ highest c = topY c e v • highest c := by
  rw [highest,ket,Matrix.mulVec_single_one]
  funext ⟨j,i⟩
  rw [Matrix.col_apply,Y,flatten,Matrix.of_apply]
  simp [small_column,Pi.single_apply]

theorem coefficient (e v : ℂ) : topX c e v = factor c e v * topY c e v := by
  have hs := c.two_le
  rw [topX,topY,factor,show c.s-1=c.s-2+1 by omega,seg_first,
    show v+e/2+c.eta 0 = v+c.eta 0+e/2 by ring,mul_assoc]

theorem compare_highest (hp : c.p.Coprime c.s) (e v : ℂ) :
    X c e v *ᵥ highest c = (factor c e v • Y c e v) *ᵥ highest c := by
  rw [highest_X c hp,coefficient,smul_mulVec,highest_Y,smul_smul]

theorem compare_regular (hp : c.p.Coprime c.s) {e v : ℂ} (hv : Regular c e v)
    (hx : Exchanges c e v (X c e v)) (hy : Exchanges c e v (Y c e v)) :
    X c e v = factor c e v • Y c e v :=
  unique c hp hv hx (Exchanges.smul c hy _) (compare_highest c hp e v)

#print axioms inverse
#print axioms highest_X
#print axioms highest_Y
#print axioms compare_highest
#print axioms compare_regular
end XXZ.StringsIX.Highest.Ends.Reading.Cyc
end
