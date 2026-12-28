import AnnalsGibbs.NormScalarPass
import AnnalsGibbs.NormPackPair

/-! Periodic transfer matrices with diagonal twists. The condition
a i * b i.rev = c makes their joint weight constant on the scalar line.
Subtracting c times the untwisted trace leaves only coordinates with
distinct row and column indices. Mathlib v4.36.0 (Apache 2.0),
Finset.sum_congr_set, restricts that sum to Coord m. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix Finset
open scoped Matrix.Norms.L2Operator
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic
set_option maxHeartbeats 850000

variable {m M n : ℕ} {η v c : ℂ} {H : ℝ} {a b : Fin (m+1) → ℂ}

def tauWeight (n m : ℕ) (η v : ℂ) (a : Fin (m+1) → ℂ) : Physical n :=
  ∑ i, a i • row m η v 1 i i

theorem tauWeight_one (n m : ℕ) (η v : ℂ) :
    tauWeight n m η v (fun _ => 1) = tau n m η v := by
  ext x y
  simp only [tauWeight, one_smul, Matrix.sum_apply, row_entry]
  rfl

def block (n m : ℕ) (η v : ℂ) (q : Fin (m+1) × Fin (m+1)) : Physical n :=
  row m η (v+η) 1 q.1 q.1 * row m η v 1 q.2.rev q.2.rev

theorem tauWeight_product (n : ℕ) (η v : ℂ) (a b : Fin (m+1) → ℂ) :
    tauWeight n m η (v+η) a * tauWeight n m η v b =
      ∑ q, (a q.1 * b q.2.rev) • block n m η v q := by
  rw [tauWeight, tauWeight, Fintype.sum_prod_type, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Equiv.sum_comp Fin.revPerm]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, block, mul_comm _ (a i)]
  rfl

theorem block_off (hp : Interior m η) (v : ℂ) (n : ℕ) (i : Coord m)
    (h : i.val.1 ≠ i.val.2) :
    ((scalar m η v)^n)⁻¹ • block n m η v i.val =
      entry m η v (1 : Equiv.Perm (Fin n)) i i := by
  have hn := wt_ne_interior hp (show i.val.2.val ≤ m by omega)
  ext x y
  rw [block, Matrix.smul_apply, paired, Inversion.Reorder.Interior.combined_unit hp]
  simp only [Fin.rev_rev, div_self hn, one_mul, entry, Matrix.of_apply, coords, unit,
    action, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right h, sub_zero, Matrix.smul_apply]

theorem twist_difference (hp : Interior m η) (v : ℂ) (n : ℕ)
    (hw : ∀ i, a i * b i.rev = c) :
    ((scalar m η v)^n)⁻¹ •
      (tauWeight n m η (v+η) a * tauWeight n m η v b - c •
        (tau n m η (v+η) * tau n m η v)) =
      ∑ i : Coord m, (a i.val.1 * b i.val.2.rev - c) •
        entry m η v (1 : Equiv.Perm (Fin n)) i i := by
  rw [← tauWeight_one, ← tauWeight_one, tauWeight_product, tauWeight_product]
  simp only [one_mul, one_smul, Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← sub_smul, smul_comm ((scalar m η v)^n)⁻¹]
  refine Finset.sum_congr_set {q : Fin (m+1) × Fin (m+1) | q ≠ (0,0)}
    _ _ (fun q hq => ?_) (fun q hq => ?_)
  · by_cases he : q.1 = q.2
    · simp only [he, hw, sub_self, zero_smul]
    exact congrArg ((a q.1 * b q.2.rev - c) • ·) (block_off hp v n ⟨q,hq⟩ he)
  · have he : q = (0,0) := by simpa using hq
    subst q
    simp only [hw, sub_self, zero_smul]

theorem twisted_error (hp : Interior m η) (v : ℂ) (n : ℕ)
    (hw : ∀ i, a i * b i.rev = c) :
    ((scalar m η v)^n)⁻¹ •
      (tauWeight n m η (v+η) a * tauWeight n m η v b -
        c • ((scalar m η v)^n • (1 : Physical n))) =
      ∑ i : Coord m, (a i.val.1 * b i.val.2.rev) •
        entry m η v (1 : Equiv.Perm (Fin n)) i i := by
  have he := twist_difference hp v n hw
  simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← periodic_error hp, smul_sub, error] at he
  rw [smul_sub, smul_comm _ c]
  rw [smul_comm _ c] at he
  rw [sub_eq_iff_eq_add.mp he]
  abel

#print axioms tauWeight_one
#print axioms tauWeight_product
#print axioms block_off
#print axioms twist_difference
#print axioms twisted_error
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end
