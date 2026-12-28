import Mathlib
import XXZ.PhysicalLocus
import XXZ.MatrixPencil

/-! The half-filled Hamiltonian and the physical count, one unit per
nontrivial Jordan block. Nonzero support is the original physical EP locus. -/

open Module LinearMap
noncomputable section
namespace XXZ.Step22

/-- Rows and columns are subsets of size n. -/
def H (n : ℕ) (z : ℂ) : Matrix (Sector (2*n) n) (Sector (2*n) n) ℂ :=
  LinearMap.toMatrix' (openLinear (2*n) n z)

theorem H_dimension (n : ℕ) : Fintype.card (Sector (2*n) n) = (2*n).choose n :=
  sector_card _ _

theorem H_apply (n : ℕ) (z : ℂ) (v : Sector (2*n) n → ℂ) :
    (H n z).mulVec v = openXXZ z v := by
  rw [H, ← matrixPencil_eval, matrixPencil_mulVec]

theorem H_entry (n : ℕ) (z : ℂ) (s t : Sector (2*n) n) :
    H n z s t = ∑ j : Fin (2*n-1),
      bondContribution z ((Pi.single t 1 : Sector (2*n) n → ℂ) s) ((hop s j).map (Pi.single t 1)) := rfl

section General
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def shift (T : Module.End ℂ V) (e : ℂ) : Module.End ℂ V :=
  T - e • (LinearMap.id : Module.End ℂ V)

@[simp] theorem shift_apply (T : Module.End ℂ V) (e : ℂ) (v : V) :
    shift T e v = T v - e • v := rfl

theorem chain_of_tangent {T : Module.End ℂ V} {e c : ℂ} {v w : V}
    (hv : v ≠ 0) (hc : c ≠ 0) (h₀ : shift T e v = 0) (h₁ : shift T e w = c • v) :
    HasJordanChain T e := by
  apply (hasJordanChain_iff_shift_squared T e).mpr
  change ∃ x, shift T e x ≠ 0 ∧ shift T e (shift T e x) = 0
  refine ⟨w, ?_, ?_⟩
  · rw [h₁]
    exact smul_ne_zero hc hv
  · rw [h₁, map_smul, h₀, smul_zero]

variable [FiniteDimensional ℂ V]

/-- On a Jordan block of size b the two nullities are min 2 b and 1. -/
def atEnergy (T : Module.End ℂ V) (e : ℂ) : ℕ :=
  finrank ℂ (ker (shift T e ^ 2)) - finrank ℂ (ker (shift T e))

omit [FiniteDimensional ℂ V] in
theorem ker_le_ker_square (f : Module.End ℂ V) : ker f ≤ ker (f ^ 2) := by
  intro v hv
  change f v = 0 at hv
  rw [mem_ker, pow_two, Module.End.mul_apply, hv, map_zero]

theorem atEnergy_pos_iff (T : Module.End ℂ V) (e : ℂ) :
    0 < atEnergy T e ↔ HasJordanChain T e := by
  let f := shift T e
  rw [hasJordanChain_iff_shift_squared]
  change 0 < finrank ℂ (ker (f ^ 2)) - finrank ℂ (ker f) ↔
    ∃ w, f w ≠ 0 ∧ f (f w) = 0
  have hs : ∀ a b : ℕ, 0 < a - b ↔ b < a := by omega
  rw [hs]
  constructor
  · intro h
    have hn : ¬ ker (f ^ 2) ≤ ker f := fun h' =>
      (not_le_of_gt h) (Submodule.finrank_mono h')
    obtain ⟨w, hw, hn⟩ := SetLike.not_le_iff_exists.mp hn
    refine ⟨w, hn, ?_⟩
    simpa only [mem_ker, pow_two, Module.End.mul_apply] using hw
  · rintro ⟨w, hw, hz⟩
    refine Submodule.finrank_lt_finrank_of_lt ⟨ker_le_ker_square f, fun h =>
      hw (h (show w ∈ ker (f ^ 2) by rw [mem_ker, pow_two, Module.End.mul_apply, hz]))⟩

theorem eigen_of_atEnergy_pos {T : Module.End ℂ V} {e : ℂ} (h : 0 < atEnergy T e) :
    T.HasEigenvalue e := by
  obtain ⟨v, _, hv, he, _⟩ := (atEnergy_pos_iff T e).mp h
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩

def energies (T : Module.End ℂ V) : Finset ℂ := T.finite_hasEigenvalue.toFinset

@[simp] theorem mem_energies (T : Module.End ℂ V) (e : ℂ) :
    e ∈ energies T ↔ T.HasEigenvalue e := Set.Finite.mem_toFinset _

theorem atEnergy_eq_zero_off (T : Module.End ℂ V) {e : ℂ} (h : e ∉ energies T) :
    atEnergy T e = 0 :=
  Nat.eq_zero_of_not_pos (fun hp => h ((mem_energies T e).mpr (eigen_of_atEnergy_pos hp)))

def total (T : Module.End ℂ V) : ℕ := ∑ e ∈ energies T, atEnergy T e

theorem total_pos_iff (T : Module.End ℂ V) :
    0 < total T ↔ ∃ e, HasJordanChain T e := by
  constructor
  · intro ht
    by_contra! h
    have hz : total T = 0 := Finset.sum_eq_zero (fun e _ =>
      Nat.eq_zero_of_not_pos (fun he => h e ((atEnergy_pos_iff T e).mp he)))
    omega
  · rintro ⟨e, he⟩
    have hp := (atEnergy_pos_iff T e).mpr he
    exact hp.trans_le (Finset.single_le_sum (f := atEnergy T) (fun _ _ => Nat.zero_le _)
      ((mem_energies T e).mpr (eigen_of_atEnergy_pos hp)))
end General

def blockCount (n : ℕ) (z : ℂ) : ℕ := total (openLinear (2*n) n z)

@[simp] theorem blockCount_pos_iff (n : ℕ) (z : ℂ) :
    0 < blockCount n z ↔ IsPhysicalEP (2*n) n z :=
  total_pos_iff (openLinear (2*n) n z)

theorem finite_blockCount_pos (n : ℕ) : {z : ℂ | 0 < blockCount n z}.Finite := by
  simpa only [blockCount_pos_iff] using finite_physicalEP (2*n) n

end XXZ.Step22

