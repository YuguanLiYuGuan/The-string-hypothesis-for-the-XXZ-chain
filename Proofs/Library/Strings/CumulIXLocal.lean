import StringsIX.CumulIXBond
import StringsIX.CumulIXGraph

/-! Decompose the XXZ generator on a ring into uniformly bounded
self-adjoint terms. Commutation with the matrix units of each exterior
site expresses the support condition. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}
open Gibbs Gibbs.Bond Bethe Matrix
open scoped Matrix.Norms.L2Operator

def term (Δ : ℝ) (i : Fin R) : Product.Physical R :=
  Δ • (1 : Product.Physical R) + Gibbs.Bond.pair 1 Δ 0 R i.val (finRotate R i).val

def scale (Δ : ℝ) := 1 + (|Δ| + pairBound 1 Δ)

theorem scale_pos (Δ : ℝ) : 0 < scale Δ := by
  unfold scale pairBound
  positivity

theorem term_norm (Δ : ℝ) (i : Fin R) : ‖term Δ i‖ ≤ scale Δ := by
  unfold term scale
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (Gibbs.Bond.pair_norm 1 Δ 0 R i.val (finRotate R i).val)).trans ?_)
  rw [norm_smul,Real.norm_eq_abs,norm_one,mul_one]
  exact le_add_of_nonneg_left zero_le_one

theorem term_self (Δ : ℝ) (hR : 2 ≤ R) (i : Fin R) : IsSelfAdjoint (term Δ i) := by
  rw [IsSelfAdjoint,term,star_add,star_smul,star_trivial,star_one,Gibbs.Bond.pair_star _ _ _ (different hR i)]

theorem term_away (Δ : ℝ) (i k : Fin R) (hk : k ∉ sites i) :
    Gibbs.Bond.Away (term Δ i) k.val := by
  have hi : i.val ≠ k.val := fun e => hk (by simp [sites,Fin.ext e])
  have hj : (finRotate R i).val ≠ k.val := fun e => hk (by simp [sites,Fin.ext e])
  exact fun a b =>
    ((Commute.one_left _).smul_left _).add_left (Gibbs.Bond.pair_away hi hj 1 Δ 0 a b)

theorem cycle_sum (m : ℕ) (f : ℕ → ℕ → Product.Physical (m+1)) :
    (∑ i : Fin (m+1), f i.val (finRotate _ i).val) =
      (∑ k ∈ range m, f k (k+1)) + f m 0 := by
  rw [Fin.sum_univ_castSucc,finRotate_last,Fin.val_last,Fin.val_zero,
    ← Fin.sum_univ_eq_sum_range (fun k => f k (k+1))]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
  rfl

theorem pair_sum (Δ : ℝ) (hR : 2 ≤ R) :
    (∑ i : Fin R, Gibbs.Bond.pair 1 Δ 0 R i.val (finRotate _ i).val) =
      - dimensionless 1 0 0 0 Δ 0 true R := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show R ≠ 0 by omega)
  rw [cycle_sum m (Gibbs.Bond.pair 1 Δ 0 (m+1))]
  simp only [dimensionless,hamiltonian,endEnergy,hR,ite_true,div_one,zero_smul,
    sub_zero,add_zero,one_smul,Nat.succ_eq_add_one,Nat.add_sub_cancel,Gibbs.Bond.pair_eq,mul_one,
    ← Finset.smul_sum,smul_add,neg_smul,neg_add,neg_neg]

theorem term_sum {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0)
    {Δ : ℝ} (hΔ : W.c W.η = Δ) (hR : 2 ≤ R) :
    (∑ i : Fin R, term Δ i) = ordinaryJ W := by
  simp only [term,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    pair_sum Δ hR,generator_eq hW hw hΔ hR,sub_eq_add_neg]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  ext x y
  simp [Complex.real_smul]

def unitTerm (Δ : ℝ) (i : Fin R) := (scale Δ)⁻¹ • term Δ i

theorem unitTerm_norm (Δ : ℝ) (i : Fin R) : ‖unitTerm Δ i‖ ≤ 1 := by
  rw [unitTerm,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (scale_pos Δ),
    inv_mul_le_iff₀ (scale_pos Δ),mul_one]
  exact term_norm Δ i

theorem unitTerm_self (Δ : ℝ) (hR : 2 ≤ R) (i : Fin R) :
    IsSelfAdjoint (unitTerm Δ i) := by
  rw [IsSelfAdjoint,unitTerm,star_smul,star_trivial,(term_self Δ hR i).star_eq]

theorem unitTerm_away (Δ : ℝ) (i k : Fin R) (hk : k ∉ sites i) :
    Gibbs.Bond.Away (unitTerm Δ i) k.val := fun a b => (term_away Δ i k hk a b).smul_left _

theorem unitTerm_sum {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0)
    {Δ : ℝ} (hΔ : W.c W.η = Δ) (hR : 2 ≤ R) :
    (∑ i : Fin R, unitTerm Δ i) = (scale Δ)⁻¹ • ordinaryJ W := by
  simp only [unitTerm,← Finset.smul_sum,term_sum hW hw hΔ hR]

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.scale_pos
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.term_norm
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.term_self
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.term_away
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.cycle_sum
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.pair_sum
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.term_sum
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.unitTerm_norm
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.unitTerm_self
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.unitTerm_away
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.unitTerm_sum
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end
