import Mathlib
import XXZ.Step33Weight
import XXZ.Step34Physical
import XXZ.Step36TheoremA

/-! Step 36. Theorem A for the physical pencil.

The physical Hamiltonian `Step22.H n z` is the pencil `Kc n + z • Bc n`, where `Kc n` is the
hopping matrix and `Bc n` is the wall matrix minus the scalar `(2n-1)/2`. The defect of the
general theorem is the weighted count `weightedAt` of `Step33Weight`, so the slope count is
bounded by `weightedTotal n`. Slopes for this pencil are slopes for `hopping n + z • W n`
minus `(2n-1)/2`. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step36
open Step33 Step34 Step22 Pencil

section Generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The defect of the general theorem equals the weighted count of `Step33Weight`. -/
theorem defect_eq_sum_weight (T : Module.End ℂ (ι → ℂ)) :
    defect (LinearMap.toMatrix' T) = ∑ e ∈ energies T, weight T e := by
  have hchar : (LinearMap.toMatrix' T).charpoly = T.charpoly := by
    rw [← Matrix.charpoly_toLin', Matrix.toLin'_toMatrix']
  have hset : (LinearMap.toMatrix' T).charpoly.roots.toFinset = energies T := by
    ext e
    rw [Multiset.mem_toFinset, mem_roots (Matrix.charpoly_monic _).ne_zero, hchar, mem_energies,
      Module.End.hasEigenvalue_iff_isRoot_charpoly]
  have hgeom (e : ℂ) : geom (LinearMap.toMatrix' T) e =
      Module.finrank ℂ (LinearMap.ker (shift T e)) := by
    unfold geom shift
    rw [map_sub, Matrix.toLin'_toMatrix', map_smul, Matrix.toLin'_one]
  have hmax (e : ℂ) : Step33.multiplicity T e =
      Module.finrank ℂ (T.maxGenEigenspace e) := by
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat]
    rfl
  have hle (e : ℂ) : Module.finrank ℂ (LinearMap.ker (shift T e)) ≤
      Step33.multiplicity T e := by
    rw [hmax]
    have h1 : LinearMap.ker (shift T e) = T.genEigenspace e ((1:ℕ) : ℕ∞) := by
      rw [Module.End.genEigenspace_nat, pow_one]
      rfl
    rw [h1]
    exact Submodule.finrank_mono (T.genEigenspace_le_maximal e 1)
  have htotal : ∑ e ∈ energies T, Step33.multiplicity T e = Fintype.card ι := by
    rw [← hset]
    calc ∑ e ∈ (LinearMap.toMatrix' T).charpoly.roots.toFinset, Step33.multiplicity T e
        = ∑ e ∈ (LinearMap.toMatrix' T).charpoly.roots.toFinset,
            (LinearMap.toMatrix' T).charpoly.roots.count e := by
          refine sum_congr rfl fun e _ => ?_
          rw [count_roots, hmax, LinearMap.finrank_maxGenEigenspace_eq, hchar]
      _ = Multiset.card (LinearMap.toMatrix' T).charpoly.roots :=
          Multiset.toFinset_sum_count_eq _
      _ = (LinearMap.toMatrix' T).charpoly.natDegree :=
          (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
      _ = Fintype.card ι := Matrix.charpoly_natDegree_eq_dim _
  unfold defect
  rw [hset, sum_congr rfl fun e _ => hgeom e]
  have hw : ∑ e ∈ energies T, weight T e =
      ∑ e ∈ energies T, Step33.multiplicity T e -
        ∑ e ∈ energies T, Module.finrank ℂ (LinearMap.ker (shift T e)) :=
    Finset.sum_tsub_distrib _ fun e _ => hle e
  rw [hw, htotal]

end Generic

variable {n : ℕ}

/-- The hopping matrix over `ℂ`. -/
def Kc (n : ℕ) : Matrix (Word n) (Word n) ℂ := (hopping n).map (algebraMap ℝ ℂ)

/-- The wall matrix minus its scalar part, so that the pencil is the physical Hamiltonian. -/
def Bshift (n : ℕ) : Matrix (Word n) (Word n) ℝ :=
  Matrix.diagonal fun w => (domainWallCount w : ℝ) - ((2*n-1 : ℕ) : ℝ)/2

def Bc (n : ℕ) : Matrix (Word n) (Word n) ℂ := (Bshift n).map (algebraMap ℝ ℂ)

theorem pencil_eq (n : ℕ) (z : ℂ) : Kc n + z • Bc n = Step22.H n z := by
  ext i j
  rw [H_affine_entry z i j, ← hopping_entry]
  simp only [Kc, Bc, Bshift, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.diagonal_apply, smul_eq_mul, Complex.coe_algebraMap]
  split_ifs <;> push_cast <;> ring

theorem defect_H (n : ℕ) (a : ℂ) : defect (Step22.H n a) = weightedAt n a :=
  defect_eq_sum_weight (op n a)

/-- Analytic eigenvalue branches of the physical pencil at every real point (Rellich). -/
theorem axis_family (n : ℕ) (t₀ : ℝ) :
    ∃ μ : Word n → ℝ → ℝ, RealFamily (Kc n) (Bc n) t₀ μ :=
  exists_realFamily (hopping_hermitian n) (Matrix.isHermitian_diagonal _) t₀

/-- Theorem A for the open chain: over any finite set of real points, the number of branches
with a prescribed slope is at most the weighted count of exceptional points. There is no
hypothesis beyond the choice of the level `c` and of the analytic families. -/
theorem axis_slope_count (n : ℕ) (c : ℝ)
    (hc : ¬ (Bc n).charpoly.IsRoot (c:ℂ)) (S : Finset ℝ) (μ : ℝ → Word n → ℝ → ℝ)
    (hμ : ∀ t ∈ S, RealFamily (Kc n) (Bc n) t (μ t)) :
    ∑ t ∈ S, (univ.filter fun i => deriv (μ t i) t = c).card ≤ weightedTotal n := by
  have hin : SlopeInputs (Kc n) (Bc n) :=
    slopeInputs_of_real (hopping_hermitian n) (Matrix.isHermitian_diagonal _)
  obtain ⟨Z, _, hZ⟩ := slope_count hin c hc S μ hμ
  refine hZ.trans ?_
  have h : ∑ a ∈ Z, defect (Kc n + a • Bc n) = ∑ a ∈ Z, weightedAt n a :=
    sum_congr rfl fun a _ => by rw [pencil_eq, defect_H]
  rw [h]
  exact sum_le_total n Z

end XXZ.Step36
