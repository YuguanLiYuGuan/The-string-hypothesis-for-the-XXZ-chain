import StringsIX.SpinImpEnergy
import AnnalsGibbs.BondModel

/-! Identify the two-site energy appearing in the differentiated product
with the interaction used in the thermodynamic pressure. This fixes the
factor -2, the sign of exchange, and the scalar subtraction. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}
open Bethe Gibbs Gibbs.Bond Matrix Step61.Site.Fusion.Spin.Pass

theorem exterior (x u : Spins R) (i j : Fin R) :
    (∏ k ∈ (univ.erase i).erase j, (1:Two) (x k) (u k)) = outside x u i j := by
  unfold outside
  split_ifs with h
  · refine prod_eq_one fun k hk => ?_
    rw [h k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
    exact Matrix.one_apply_eq _
  push Not at h
  obtain ⟨k,hi,hj,hk⟩ := h
  exact prod_eq_zero (mem_erase.mpr ⟨hj,mem_erase.mpr ⟨hi,mem_univ _⟩⟩)
    (Matrix.one_apply_ne hk)

theorem matrix_units (x u : Spins R) (i j : Fin R) (hij : i ≠ j) (a b c d : Bool) :
    (E R i.val a b * E R j.val c d) x u =
      (Matrix.single a b 1 : Two) (x i) (u i) *
      ((Matrix.single c d 1 : Two) (x j) (u j) * outside x u i j) := by
  rw [E,E,tensor_mul,tensor,of_apply,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij.symm,mem_univ _⟩)]
  have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
  simp only [ite_true,ite_eq_right hv,ite_eq_right hv.symm,one_mul,mul_one]
  rw [← exterior]
  congr 2
  refine prod_congr rfl fun k hk => ?_
  have ha : k.val ≠ i.val := fun e => (mem_erase.mp (mem_erase.mp hk).2).1 (Fin.ext e)
  have hb : k.val ≠ j.val := fun e => (mem_erase.mp hk).1 (Fin.ext e)
  rw [ite_eq_right ha,ite_eq_right hb,one_mul]

def pairEntry (x y u v a b c d : Bool) : ℂ :=
  (Matrix.single a b 1 : Two) x u * (Matrix.single c d 1 : Two) y v

theorem evaluate (Δ : ℝ) (x y u v : Bool) :
    -((pairEntry x y u v false true true false + pairEntry x y u v true false false true)
      + (Δ:ℂ)/2 * (pairEntry x y u v false false false false -
        pairEntry x y u v false false true true -
        (pairEntry x y u v true true false false - pairEntry x y u v true true true true) -
        (if x=u ∧ y=v then 1 else 0))) =
    Charge.interaction Δ x u y v := by
  cases x <;> cases y <;> cases u <;> cases v <;>
    norm_num [pairEntry,Matrix.single_apply,Charge.interaction]

theorem identity_entry (x u : Spins R) (i j : Fin R) :
    (1 : Product.Physical R) x u =
      outside x u i j * (if x i=u i ∧ x j=u j then 1 else 0) := by
  rw [two_sites,delta,Matrix.one_apply]

theorem physical_edge (Δ : ℝ) (x u : Spins R) (i j : Fin R) (hij : i ≠ j) :
    edgeH Δ x u i j = ((-2:ℝ) • interactionEnergy Δ 0 R i.val j.val) x u := by
  have he (a b c d : Bool) :
      (E R i.val a b * E R j.val c d) x u =
        pairEntry (x i) (x j) (u i) (u j) a b c d * outside x u i j := by
    rw [matrix_units x u i j hij,pairEntry,mul_assoc]
  simp only [edgeH,← evaluate,interactionEnergy,phase,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,star_one,one_smul,Sz,smul_mul_assoc,mul_smul_comm,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    he,identity_entry x u i j,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

theorem finite_path (Δ : ℝ) (x u : Spins R) {m : ℕ} (hm : m < R) :
    walk (edgeH Δ x u) ⟨m,hm⟩ ((List.finRange m).map (Fin.castLE hm.le)).reverse =
      ((-2:ℝ) • (∑ i ∈ range m, interactionEnergy Δ 0 R i (i+1))) x u := by
  induction m with
  | zero => simp [walk]
  | succ m ih =>
    have h : m < R := by omega
    have he : (Fin.castLE hm.le) ∘ Fin.castSucc = Fin.castLE h.le := rfl
    rw [List.finRange_succ_last,List.map_append,List.map_map,he,List.map_singleton,
      List.reverse_append,List.reverse_singleton,List.singleton_append,walk_cons,
      sum_range_succ,smul_add,Matrix.add_apply,add_comm]
    have h0 : Fin.castLE hm.le (Fin.last m) = (⟨m,h⟩ : Fin R) := rfl
    rw [h0,physical_edge Δ _ _ _ _ (by intro e; have := congrArg Fin.val e; simp at this),
      ih h]

theorem hbar_eq (Δ : ℝ) (R : ℕ) :
    Hbar Δ R = dimensionless 1 0 0 0 Δ 0 true (R+2) := by
  ext x u
  have he : (Fin.castSucc : Fin (R+1) → Fin (R+2)) =
      Fin.castLE (show R+1 ≤ R+2 by omega) := rfl
  have hn : (Fin.last (R+1) : Fin (R+2)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  rw [Hbar,Matrix.of_apply,List.finRange_succ_last,List.reverse_append,
    List.reverse_singleton,List.singleton_append,walk_cons,physical_edge Δ x u _ _ hn,he]
  erw [finite_path Δ x u (Nat.lt_succ_self (R+1))]
  simp only [dimensionless,hamiltonian,endEnergy,div_one,zero_smul,sub_zero,
    add_zero,one_smul,show 2 ≤ R+2 by omega,ite_true,Fin.val_last,Fin.val_zero,
    smul_add,Matrix.add_apply]
  exact add_comm _ _

theorem generator_eq {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0)
    {Δ : ℝ} (hΔ : W.c W.η = Δ) {R : ℕ} (hR : 2 ≤ R) :
    (ordinaryJ W : Product.Physical R) =
      ((R:ℂ) * (Δ:ℂ)) • (1 : Product.Physical R) - dimensionless 1 0 0 0 Δ 0 true R := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hR
  rw [add_comm 2,ordinary_generator hW hw k,hΔ,hbar_eq]

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.exterior
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.matrix_units
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.evaluate
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.identity_entry
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.physical_edge
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.finite_path
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.hbar_eq
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.generator_eq
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end
