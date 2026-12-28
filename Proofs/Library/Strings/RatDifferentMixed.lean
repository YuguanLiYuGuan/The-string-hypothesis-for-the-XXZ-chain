import StringsIX.RatDifferentTaylor
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! Coefficients for βᵢ² = 0. On adjoining a variable, split
coefficients according as the new variable is absent or present.
The second part is multiplied by the dual-number product rule. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
namespace Taylor
variable {n : ℕ} {A S : Finset (Fin n)} {p : Fin n}

def convolution (P Q : Coeff n) (S : Finset (Fin n)) :=
  ∑ T ∈ S.powerset, P T * Q (S \ T)

def combine (p : Fin n) (P Q : Coeff n) (S : Finset (Fin n)) :=
  if p ∈ S then Q (S.erase p) else P S

theorem combine_absent (P Q : Coeff n) (h : p ∉ S) : combine p P Q S = P S := ite_eq_right h

theorem combine_present (P Q : Coeff n) (h : p ∉ S) :
    combine p P Q (insert p S) = Q S := by
  rw [combine,ite_eq_left (mem_insert_self p S),erase_insert h]

theorem product_absent (P Q U V : Coeff n) (h : p ∉ S) :
    convolution (combine p P Q) (combine p U V) S = convolution P U S := by
  apply sum_congr rfl
  intro T hT
  rw [combine_absent P Q (notMem_of_mem_powerset_of_notMem hT h),
    combine_absent U V (show p ∉ S \ T from fun he => h (mem_sdiff.mp he).1)]

theorem product_present (P Q U V : Coeff n) (h : p ∉ S) :
    convolution (combine p P Q) (combine p U V) (insert p S) =
      convolution P V S + convolution Q U S := by
  have ha : Disjoint S.powerset (S.powerset.image (insert p)) := by
    rw [Finset.disjoint_left]
    intro T ht ht'
    obtain ⟨Y,_,rfl⟩ := mem_image.mp ht'
    exact notMem_of_mem_powerset_of_notMem ht h (mem_insert_self p Y)
  have hb : Set.InjOn (insert p) (S.powerset : Set (Finset (Fin n))) := by
    intro T ht Y hy
    exact (insert_right_inj (notMem_of_mem_powerset_of_notMem ht h)
      (notMem_of_mem_powerset_of_notMem hy h)).mp
  rw [convolution,powerset_insert,Finset.sum_union ha,Finset.sum_image hb]
  congr 1
  · apply sum_congr rfl
    intro T hT
    have hn := notMem_of_mem_powerset_of_notMem hT h
    rw [combine_absent P Q hn,insert_sdiff_of_notMem S hn,
      combine_present U V (show p ∉ S \ T from fun he => h (mem_sdiff.mp he).1)]
  apply sum_congr rfl
  intro T hT
  have hn := notMem_of_mem_powerset_of_notMem hT h
  have hm : p ∉ S \ T := fun he => h (mem_sdiff.mp he).1
  rw [combine_present P Q hn,insert_sdiff_insert,sdiff_insert,erase_eq_of_notMem hm,
    combine_absent U V hm]

structure Mixed (A : Finset (Fin n)) where
  R : Type
  [ring : CommRing R]
  read : R →+ Coeff n
  mul : ∀ x y S, S ⊆ A → read (x*y) S = convolution (read x) (read y) S
  unit : ∀ x, read x ∅ ≠ 0 → IsUnit x
  onto : ∀ P : Coeff n, ∃ x, ∀ S, S ⊆ A → read x S = P S
  separate : ∀ x y, (∀ S, S ⊆ A → read x S = read y S) → x = y

namespace Mixed
attribute [local instance] ring
open TrivSqZeroExt

def empty (n : ℕ) : Mixed (∅:Finset (Fin n)) where
  R := ℂ
  read := { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  mul := by
    intro x y S hs
    obtain rfl := Finset.subset_empty.mp hs
    simp [convolution]
  unit := fun x hx => isUnit_iff_ne_zero.mpr hx
  onto := by
    intro P
    refine ⟨P ∅,fun S hs => ?_⟩
    obtain rfl := Finset.subset_empty.mp hs
    rfl
  separate := fun x y h => h ∅ (by simp)

def nextRead (D : Mixed A) (p : Fin n) : TrivSqZeroExt D.R D.R →+ Coeff n where
  toFun x := combine p (D.read x.fst) (D.read x.snd)
  map_zero' := by ext1 S; simp [combine]
  map_add' := by
    intro x y
    funext S
    by_cases h : p ∈ S <;> simp [combine,h]

theorem next_mul (D : Mixed A) (_hp : p ∉ A)
    (x y : TrivSqZeroExt D.R D.R) (hs : S ⊆ insert p A) :
    D.nextRead p (x*y) S = convolution (D.nextRead p x) (D.nextRead p y) S := by
  change combine p (D.read (x*y).fst) (D.read (x*y).snd) S =
    convolution (combine p (D.read x.fst) (D.read x.snd)) (combine p (D.read y.fst) (D.read y.snd)) S
  by_cases h : p ∈ S
  · have he : S.erase p ⊆ A := subset_insert_iff.mp hs
    rw [← insert_erase h,combine_present _ _ (notMem_erase p S),
      product_present _ _ _ _ (notMem_erase p S)]
    change D.read (x.fst * y.snd + x.snd * y.fst) (S.erase p) = _
    rw [map_add,Pi.add_apply,D.mul _ _ _ he,D.mul _ _ _ he]
  rw [combine_absent _ _ h,product_absent _ _ _ _ h]
  exact D.mul _ _ _ (by simpa [erase_eq_of_notMem h] using subset_insert_iff.mp hs)

end Mixed
end Taylor

#print axioms XXZ.AnnalsGibbs.Distinct.Taylor.product_absent
#print axioms XXZ.AnnalsGibbs.Distinct.Taylor.product_present
#print axioms XXZ.AnnalsGibbs.Distinct.Taylor.Mixed.empty
#print axioms XXZ.AnnalsGibbs.Distinct.Taylor.Mixed.next_mul
end XXZ.AnnalsGibbs.Distinct
end
