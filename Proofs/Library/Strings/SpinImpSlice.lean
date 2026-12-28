import StringsIX.ImpCharge
import StringsIX.ImpCommon

/-! Factor the physical matrix elements by the sites.
The spins at sites already acted on are final spins and the
remaining ones are initial spins. Hence each intermediate word
is uniquely determined. The auxiliary indices are still summed. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe
variable {R d : ℕ} {W : Q.Weights} {y : ℂ}
open Matrix
abbrev Pair := Bool → Bool
abbrev Block := Matrix Pair Pair ℂ
abbrev Spins (R : ℕ) := Fin R → Bool

def slice (A : Op R d) (x u : Basis R d) : Block :=
  Matrix.of fun b c => A (x,b) (u,c)

theorem slice_mul (A D : Op R d) (x u : Basis R d) :
    slice (A*D) x u = ∑ w, slice A x w * slice D w u := by
  ext b c
  simp only [slice,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]

def sectionK (W : Q.Weights) (a : ℂ) (x u : Bool) : Block :=
  Matrix.of fun b c => B W 1 0 x.toNat u.toNat b c a

def sectionB (W : Q.Weights) (y a : ℂ) (j k : Fin d) : Block :=
  Matrix.of fun b c => B W (d-1) y j.val k.val b c a

def line (W : Q.Weights) (a : ℂ) (x u : Spins R) (l : List (Fin R)) : Block :=
  (l.map fun i => sectionK W a (x i) (u i)).prod

def active (i : Fin R) (x w : Basis R d) :=
  x.2 = w.2 ∧ x.1 = Function.update w.1 i (x.1 i)

def fixed (l : List (Fin R)) (x u : Basis R d) :=
  x.2 = u.2 ∧ ∀ i, i ∉ l → x.1 i = u.1 i

def intermediate (i : Fin R) (x u : Basis R d) : Basis R d :=
  (Function.update x.1 i (u.1 i),x.2)

theorem unique_intermediate {i : Fin R} {l : List (Fin R)} (hi : i ∉ l)
    {x u w : Basis R d} (h : active i x w) (g : fixed l w u) :
    w = intermediate i x u := by
  refine Prod.ext ?_ (show w.2=(intermediate i x u).2 from h.1.symm)
  funext j
  by_cases he : j = i
  · subst j
    simpa [intermediate] using g.2 i hi
  change w.1 j = Function.update x.1 i (u.1 i) j
  rw [Function.update_of_ne he]
  exact ((congrFun h.2 j).trans (Function.update_of_ne he _ _)).symm

theorem active_mid (i : Fin R) (x u : Basis R d) : active i x (intermediate i x u) := by
  refine ⟨rfl,?_⟩
  simp [intermediate,Function.update_idem,Function.update_eq_self]

theorem fixed_mid (i : Fin R) (l : List (Fin R)) (x u : Basis R d) :
    fixed l (intermediate i x u) u ↔ fixed (i::l) x u := by
  simp only [fixed,intermediate]
  apply and_congr_right
  intro _
  constructor
  · intro h j hj
    have hs : j ≠ i ∧ j ∉ l := by simpa using hj
    simpa [Function.update_of_ne hs.1] using h j hs.2
  intro h j hj
  by_cases he : j=i
  · subst j;simp
  rw [Function.update_of_ne he]
  exact h j (by simp [he,hj])

open scoped Classical in
theorem slice_ordinary (W : Q.Weights) (a : ℂ) (i : Fin R) (x u : Basis R d) :
    slice (ordinary W a i) x u =
      if active i x u then sectionK W a (x.1 i) (u.1 i) else 0 := by
  ext b c
  by_cases h : active i x u
  · rw [ite_eq_left h]
    exact ite_eq_left h
  rw [ite_eq_right h]
  exact ite_eq_right h

open scoped Classical in
theorem slice_product (W : Q.Weights) (a : ℂ) (l : List (Fin R)) (hl : l.Nodup)
    (x u : Basis R d) :
    slice (l.map (ordinary W a)).prod x u =
      if fixed l x u then line W a x.1 u.1 l else 0 := by
  induction l generalizing x with
  | nil =>
    have h : fixed [] x u ↔ x = u := by
      change x.2 = u.2 ∧ (∀ i, i ∉ ([] : List (Fin R)) → x.1 i = u.1 i) ↔ _
      simp [Prod.ext_iff,funext_iff,and_comm]
    simp only [h]
    ext b c
    by_cases h' : x=u <;> simp [slice,line,h',Matrix.one_apply]
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,List.prod_cons,slice_mul,sum_eq_single (intermediate i x u)]
    · rw [ih ht,slice_ordinary,ite_eq_left (active_mid _ _ _),fixed_mid]
      have htail : line W a (intermediate i x u).1 u.1 l = line W a x.1 u.1 l := by
        unfold line
        congr 1
        exact List.map_congr_left fun j hj => by
          simp [intermediate,Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
      rw [htail,show (intermediate i x u).1 i = u.1 i by simp [intermediate]]
      split <;> simp [line]
    · intro w _ hn
      rw [ih ht,slice_ordinary]
      by_cases ha : active i x w
      · rw [ite_eq_right (show ¬ fixed l w u from fun h => hn (unique_intermediate hi ha h)),mul_zero]
      rw [ite_eq_right ha,zero_mul]
    simp

theorem slice_chain (W : Q.Weights) (a : ℂ) (x u : Basis R d) :
    slice (((List.finRange R).reverse.map (ordinary W a)).prod) x u =
      if x.2=u.2 then line W a x.1 u.1 (List.finRange R).reverse else 0 := by
  classical
  rw [slice_product W a (List.finRange R).reverse (List.nodup_reverse.mpr (List.nodup_finRange R))]
  simp [fixed]

theorem slice_full (W : Q.Weights) (y a : ℂ) (x u : Basis R d) :
    slice (full W y a) x u = sectionB W y a x.2 u.2 * line W a x.1 u.1 (List.finRange R).reverse := by
  have h (w : Basis R d) : slice (extra W y a) x w =
      if x.1=w.1 then sectionB W y a x.2 w.2 else 0 := by
    ext b c
    by_cases he : x.1=w.1 <;> simp [extra,slice,sectionB,he]
  rw [full,slice_mul,sum_eq_single (x.1,u.2)]
  · rw [h,slice_chain,ite_eq_left rfl,ite_eq_left rfl]
  · intro w _ hn
    rw [h,slice_chain]
    by_cases he : x.1=w.1
    · rw [ite_eq_right (show w.2 ≠ u.2 from fun hh => hn (Prod.ext he.symm hh)),mul_zero]
    rw [ite_eq_right he,zero_mul]
  simp

theorem transfer_eq (W : Q.Weights) (y a : ℂ) (x u : Basis R d) :
    transfer W y a x u =
      Matrix.trace (sectionB W y a x.2 u.2 * line W a x.1 u.1 (List.finRange R).reverse) := by
  rw [←slice_full]
  rfl

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.slice_mul
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.unique_intermediate
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.fixed_mid
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.slice_product
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.slice_chain
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.slice_full
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.transfer_eq
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
end
