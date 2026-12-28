import ProofBondStable
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Section 3.9. A cyclic shift sends a site matrix unit to the same
matrix unit at the shifted site, including at the bond crossing the cut.
The product measure and the periodic complex Gibbs insertion are invariant. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Matrix
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000
variable {N R k d l : ℕ}
open Bethe XXZ.AnnalsGibbs.Distinct.ColumnTrace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid

def cyclic (R k : ℕ) := (finRotate R)^k

def translateSites (R k : ℕ) : Product.Physical R ≃ₐ[ℝ] Product.Physical R :=
  Matrix.reindexAlgEquiv ℝ ℂ (words (cyclic R k)).symm

theorem cyclic_val (i : Fin R) (hi : i.val + k < R) :
    (cyclic R k i).val = i.val + k := by
  induction k with
  | zero => simp [cyclic]
  | succ k ih =>
    have he : cyclic R (k+1) i = finRotate R (cyclic R k i) := by
      unfold cyclic
      rw [pow_succ']
      rfl
    have hv := ih (by omega)
    rw [he, rotate_next _ (by omega), hv, Nat.add_assoc]

theorem cyclic_next (i : Fin R) :
    cyclic R k (finRotate R i) = finRotate R (cyclic R k i) := by
  exact congrArg (fun g : Equiv.Perm (Fin R) => g i)
    ((pow_succ (finRotate R) k).symm.trans (pow_succ' (finRotate R) k))

theorem translate_E (k : ℕ) (i : Fin R) (a b : Bool) :
    translateSites R k (E R i.val a b) = E R (cyclic R k i).val a b := by
  ext x y
  change (∏ j : Fin R, (if j.val = i.val then Matrix.single a b (1:ℂ) else 1)
      (x (cyclic R k j)) (y (cyclic R k j))) = _
  rw [E,Gibbs.Bond.tensor,Matrix.of_apply,← Equiv.prod_comp (cyclic R k)
    (fun j => (if j.val = (cyclic R k i).val then Matrix.single a b (1:ℂ) else 1) (x j) (y j))]
  refine prod_congr rfl fun j _ => ?_
  simp only [Fin.val_inj,(cyclic R k).injective.eq_iff]

theorem translate_unitTerm (k : ℕ) (Δ : ℝ) (i : Fin R) :
    translateSites R k (unitTerm Δ i) = unitTerm Δ (cyclic R k i) := by
  simp only [unitTerm,Grid.Cumulant.term,Gibbs.Bond.pair,Sz,phase,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,star_one,one_smul,map_smul,map_add,map_sub,map_mul,map_one,
    translate_E,cyclic_next]

theorem translate_H (k : ℕ) (Δ : ℝ) (b : ℂ) :
    translateSites R k (H Δ univ (fun _ => b)) = H Δ univ (fun _ => b) := by
  have sc (X : Product.Physical R) : translateSites R k (b • X) = b • translateSites R k X := rfl
  simp only [H,map_sum,sc,translate_unitTerm]
  exact Equiv.sum_comp (cyclic R k) (fun i => b • unitTerm Δ i)

theorem translate_expected (k : ℕ) (z : ℝ) (X : Product.Physical R) :
    expected z (translateSites R k X) = expected z X := by
  refine Fintype.sum_equiv (words (cyclic R k)) _ _ fun x => ?_
  have he : law R z (words (cyclic R k) x) = law R z x :=
    Equiv.prod_comp (cyclic R k) (fun i => probability z (x i))
  rw [he]
  rfl

theorem translate_mean (k : ℕ) (z Δ : ℝ) (b : ℂ) (X : Product.Physical R) :
    mean z Δ (translateSites R k X) univ (fun _ => b) = mean z Δ X univ (fun _ => b) := by
  let : NormedAlgebra ℚ (Product.Physical R) := .restrictScalars ℚ ℂ _
  have hc : Continuous (translateSites R k) :=
    (translateSites R k).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  unfold mean
  rw [← translate_expected k z (X * _),map_mul,NormedSpace.map_exp _ hc,translate_H]

theorem translate_inserted {W : Q.Weights} {Δ : ℝ} (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (k : ℕ) (z : ℝ) (X : Product.Physical R) (hr : 2 ≤ R) :
    inserted W z (translateSites R k X) = inserted W z X := by
  rw [physical_mean hW hw hΔ z _ hr,physical_mean hW hw hΔ z _ hr]
  exact funext fun _ => translate_mean _ _ _ _ _

#print axioms translate_inserted
end XXZ.StringsIX.FiniteDifference.Bonds
end
