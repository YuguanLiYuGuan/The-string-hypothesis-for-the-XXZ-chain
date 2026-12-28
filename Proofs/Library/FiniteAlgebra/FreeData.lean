import XXZ.PhaseThreeFreeLayout
import XXZ.PhaseThreeFreeFactors

/-! Step 60, free point §§5–6. Construct the bounded tables directly
from a partition into single modes and free pairs, together with the
solutions of (7). A single set of monomials suffices whenever the
solutions in the input are pairwise distinct. -/
noncomputable section
open Finset
namespace XXZ.Step60.Free
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n}

structure PairData (p : Pairing n) where
  a : ℕ
  m : ℕ
  d : ℕ
  single : Fin a → Fin (2*n)
  pair : Fin m → Fin (2*n)
  partition : Function.Bijective (fun i => pairOf p (Sum.elim single pair i))
  z : Fin a → ℂ
  y : Fin m → ℂ
  hz : ∀ i, SpectralPoint p (single i) (z i)
  hy : ∀ j, SpectralPoint p (pair j) (y j)
  ell : Fin d → Fin m → ℂ
  eqn : ∀ i, SlopeEquations (fun j => signedNode p (pair j) ^ 2) (ell i)

namespace PairData
variable (D : PairData p)

theorem size : D.a + D.m = n := by
  have h := Fintype.card_congr (Equiv.ofBijective _ D.partition)
  simpa using h

def labelAt (s : Fin D.a → Bool) (i : Fin D.a) :=
  if s i then D.single i else partner p (D.single i)

def pointAt (s : Fin D.a → Bool) (i : Fin D.a) := signed (s i) (D.z i)

theorem pointAt_spec (s : Fin D.a → Bool) (i : Fin D.a) :
    SpectralPoint p (D.labelAt s i) (D.pointAt s i) := by
  unfold pointAt labelAt signed
  split
  · exact D.hz i
  · exact (D.hz i).neg

theorem labelAt_node (s : Fin D.a → Bool) (i : Fin D.a) :
    signedNode p (D.labelAt s i) = signed (s i) (signedNode p (D.single i)) := by
  unfold labelAt signed
  split
  · rfl
  · rw [signedNode,signedNode,node_partner,Complex.ofReal_neg,div_neg_eq_neg_div]

theorem labelAt_pair (s : Fin D.a → Bool) (i : Fin D.a) :
    pairOf p (D.labelAt s i) = pairOf p (D.single i) := by
  unfold labelAt
  split
  · rfl
  · exact pair_pairOf_partner _ _

theorem labelAt_inj (s : Fin D.a → Bool) : Function.Injective (D.labelAt s) := by
  intro i j e
  have h : (Sum.inl i : Fin D.a ⊕ Fin D.m) = Sum.inl j := by
    apply D.partition.injective
    change pairOf p (D.single i) = pairOf p (D.single j)
    rw [←D.labelAt_pair s,←D.labelAt_pair s,e]
  exact Sum.inl.inj h

theorem pair_ne (s : Fin D.a → Bool) (j : Fin D.m) (i : Fin D.a) :
    pairOf p (D.pair j) ≠ pairOf p (D.labelAt s i) := by
  rw [D.labelAt_pair]
  intro h
  have e : (Sum.inr j : Fin D.a ⊕ Fin D.m) = Sum.inl i := D.partition.injective h
  cases e

theorem pair_free (s : Fin D.a → Bool) (j : Fin D.m) :
    D.pair j ∉ univ.image (D.labelAt s) ∧ partner p (D.pair j) ∉ univ.image (D.labelAt s) := by
  constructor
  · intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    exact D.pair_ne s j i (by rw [he])
  · intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    exact D.pair_ne s j i (by rw [he,pair_pairOf_partner])

theorem cover (s : Fin D.a → Bool) (a : Fin (2*n)) :
    a ∈ univ.image (D.labelAt s) ∨ partner p a ∈ univ.image (D.labelAt s) ∨
      ∃ j, a = D.pair j ∨ a = partner p (D.pair j) := by
  obtain ⟨i,h⟩ := D.partition.surjective (pairOf p a)
  cases i with
  | inr j => exact Or.inr (Or.inr ⟨j,pair_eq_or_eq_partner p h⟩)
  | inl i =>
    have he : pairOf p (D.labelAt s i) = pairOf p a := (D.labelAt_pair s i).trans h
    rcases pair_eq_or_eq_partner p he with hh|hh
    · exact Or.inl (mem_image.mpr ⟨i,mem_univ _,hh.symm⟩)
    · exact Or.inr (Or.inl (mem_image.mpr ⟨i,mem_univ _,by rw [hh,partner_partner]⟩))

theorem nodes : Nodes (height n) (fun j => signedNode p (D.pair j)^2) := by
  simp only [signedNode_sq]
  apply secSq_nodes (fun j => pairOf p (D.pair j))
  intro i j e
  have h : (Sum.inr i : Fin D.a ⊕ Fin D.m) = Sum.inr j := D.partition.injective e
  exact Sum.inr.inj h

private def slots : ((Fin D.a ⊕ Fin D.m) ⊕ Fin n) ≃ Fin (2*n) :=
  Fintype.equivOfCardEq (by simp [D.size,two_mul])

def vacuumAt (s : Fin D.a → Bool) (i : Fin (2*n)) : ℂ :=
  Sum.elim (Sum.elim (fun j => singleValue n (D.pointAt s j))
    (fun j => vacuumSlope n (D.y j) * vacuumSlope n (-D.y j))) (fun _ => 1) (D.slots.symm i)

theorem vacuum_prod (s : Fin D.a → Bool) :
    (∏ j, D.vacuumAt s j) =
    (∏ j, singleValue n (D.pointAt s j)) * (∏ j, vacuumSlope n (D.y j) * vacuumSlope n (-D.y j)) := by
  rw [←Equiv.prod_comp D.slots,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp [vacuumAt]

theorem vacuum_le (s : Fin D.a → Bool) (j : Fin (2*n)) :
    ‖D.vacuumAt s j‖ ≤ height n ^ 9 := by
  obtain ⟨i,rfl⟩ := D.slots.surjective j
  rw [vacuumAt,Equiv.symm_apply_apply]
  rcases i with (i|i)|i
  · exact (D.pointAt_spec s i).singleValue_le
  · change ‖vacuumSlope n (D.y i) * vacuumSlope n (-D.y i)‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul (D.hy i).vacuumSlope_le (D.hy i).neg.vacuumSlope_le
      (norm_nonneg _) (by positivity)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ (height_ge_one n) (by decide)
  · change ‖(1:ℂ)‖ ≤ _
    rw [norm_one]
    exact one_le_pow₀ (height_ge_one n)

def block (I : Fin D.d → Finset (Fin D.m)) (hi : Function.Injective I) : Block n 9 where
  a := D.a
  m := D.m
  d := D.d
  size := D.size
  w i := signedNode p (D.single i)
  v i := signedNode p (D.pair i)
  nodes := D.nodes
  ell := D.ell
  eqn := D.eqn
  I := I
  distinct := hi
  vacuum := D.vacuumAt
  offset s j := slopeOffset p (D.labelAt s) (D.pair j) (D.y j)
  coeff j := slopeCoeff (D.y j)
  hVac := D.vacuum_le
  hOff s j := (D.hy j).slopeOffset_le _ (by have := D.size;omega) (D.pair_ne s j)
  hCoeff j := (D.hy j).slopeCoeff_le

def group (I : Fin D.d → Finset (Fin D.m)) (hi : Function.Injective I)
    (s : Fin D.a → Bool) : TestGroup p (D.block I hi) s where
  single := D.labelAt s
  pair := D.pair
  z := D.pointAt s
  y := D.y
  inj := D.labelAt_inj s
  free := D.pair_free s
  cover := D.cover s
  hz := D.pointAt_spec s
  hy := D.hy
  hw := D.labelAt_node s
  hv _ := rfl
  vacuum := D.vacuum_prod s

theorem independent (hs : Function.Injective D.ell) :
    ∃ (I : Fin D.d → Finset (Fin D.m)) (hi : Function.Injective I),
      IndependentRows (D.block I hi) := by
  have hl (j : Fin D.m) : signedNode p (D.pair j) ^ 2 ≠ 0 := by
    intro he
    have h := D.nodes.lower j
    rw [he,norm_zero] at h
    norm_num at h
  obtain ⟨I,hi,-,hI⟩ := common_monomials hl D.eqn hs
  exact ⟨I,hi,(fun j => (D.hy j).slopeCoeff_ne),hI⟩

end PairData
end XXZ.Step60.Free
