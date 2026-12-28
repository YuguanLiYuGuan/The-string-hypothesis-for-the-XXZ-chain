import AnnalsGibbs.NormQuot
import Mathlib.LinearAlgebra.Isomorphisms

/-! Lemma 3.1. Coordinates on End(Vₘ) modulo the scalar matrices,
including the case [m+1]=0. The representative with zero (0,0) entry
is unique. Use mathlib4 v4.36.0, LinearMap.quotKerEquivOfSurjective
(Apache 2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix Finset
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic
set_option maxHeartbeats 800000

variable {m n : ℕ} {η v : ℂ}

abbrev Coord (m : ℕ) := {q : Fin (m+1) × Fin (m+1) // q ≠ (0,0)}

theorem card (m : ℕ) : Fintype.card (Coord m) = (m+1)^2 - 1 := by
  refine (Fintype.card_subtype_compl
    (fun q : Fin (m+1) × Fin (m+1) => q = (0,0))).trans ?_
  simp [sq]

def coords (m : ℕ) : EndSpace m →ₗ[ℂ] (Coord m → ℂ) where
  toFun G i := G i.val.1 i.val.2 - if i.val.1 = i.val.2 then G 0 0 else 0
  map_add' G F := by
    funext i
    simp only [Matrix.add_apply, Pi.add_apply]
    split <;> abel
  map_smul' c G := by
    funext i
    simp only [RingHom.id_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    split <;> ring

theorem coords_zero (G : EndSpace m) :
    coords m G = 0 ↔ ∃ c : ℂ, G = c • (1 : EndSpace m) := by
  constructor
  · intro h
    refine ⟨G 0 0, ?_⟩
    ext i j
    by_cases he : (i,j) = ((0,0) : Fin (m+1) × Fin (m+1))
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp
    have hq : G i j - (if i=j then G 0 0 else 0) = 0 := congrFun h ⟨(i,j),he⟩
    rw [sub_eq_zero.mp hq]
    simp [Matrix.one_apply]
  · rintro ⟨c,rfl⟩
    funext i
    simp [coords, Matrix.one_apply]

theorem coords_eq (G F : EndSpace m) :
    coords m G = coords m F ↔ ∃ c : ℂ, G-F = c • (1 : EndSpace m) := by
  rw [← sub_eq_zero, ← map_sub, coords_zero]

theorem coords_ker (m : ℕ) :
    LinearMap.ker (coords m) = Submodule.span ℂ {(1:EndSpace m)} := by
  ext G
  rw [LinearMap.mem_ker,coords_zero,Submodule.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

def unit (j : Coord m) : EndSpace m := Matrix.single j.val.1 j.val.2 1

theorem unit_zero (j : Coord m) : unit j 0 0 = 0 := by
  have h : ¬(j.val.1=0 ∧ j.val.2=0) := fun e => j.property (Prod.ext e.1 e.2)
  exact ite_eq_right h

theorem coords_unit (j : Coord m) : coords m (unit j) = Pi.single j 1 := by
  funext i
  change unit j i.val.1 i.val.2 - (if i.val.1 = i.val.2 then unit j 0 0 else 0) = _
  rw [unit_zero,ite_self,sub_zero]
  by_cases h : j = i
  · subst i
    simp [unit]
  have hn : ¬(j.val.1 = i.val.1 ∧ j.val.2 = i.val.2) :=
    fun e => h (Subtype.ext (Prod.ext e.1 e.2))
  exact (show unit j i.val.1 i.val.2 = 0 from ite_eq_right hn).trans (by simp [Ne.symm h])

def lift (f : Coord m → ℂ) : EndSpace m := ∑ j, f j • unit j

theorem coords_lift (f : Coord m → ℂ) : coords m (lift f) = f := by
  funext i
  simp [lift, map_sum, coords_unit, Finset.sum_apply, Pi.single_apply]

theorem lift_coords (G : EndSpace m) : lift (coords m G) = G - G 0 0 • (1 : EndSpace m) := by
  obtain ⟨c,hc⟩ := (coords_eq G (lift (coords m G))).mp (coords_lift _).symm
  have h0 : lift (coords m G) 0 0 = 0 := by
    simp [lift,Matrix.sum_apply,unit_zero]
  have he := congrArg (fun A : EndSpace m => A 0 0) hc
  simp only [Matrix.sub_apply,h0,sub_zero,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one] at he
  rw [he,←hc,sub_sub_cancel]

def equiv (m : ℕ) :
    (EndSpace m ⧸ LinearMap.ker (coords m)) ≃ₗ[ℂ] (Coord m → ℂ) :=
  (coords m).quotKerEquivOfSurjective (fun f => ⟨lift f,coords_lift f⟩)

theorem equiv_mk (G : EndSpace m) : equiv m (Submodule.Quotient.mk G) = coords m G :=
  LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

#print axioms card
#print axioms coords_zero
#print axioms coords_eq
#print axioms coords_ker
#print axioms unit_zero
#print axioms coords_unit
#print axioms coords_lift
#print axioms lift_coords
#print axioms equiv_mk
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end
