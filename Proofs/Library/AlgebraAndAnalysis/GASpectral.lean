import XXZ.Paper93BGAGeneration

/-! Interpolate the actual Laurent coefficients on the sector. -/
noncomputable section
open Polynomial Complex Matrix Finset
namespace XXZ.Paper93B.GA
open Step33 Step37 Step61.Site Bethe
variable {n : ℕ} {η : ℂ} {θ : FcSite n}

theorem spectral_coefficients (η : ℂ) (θ : FcSite n) :
    ∃ T : Matrix (Word n) (Word n) ℂ[X],
      (∀ i j, (T i j).natDegree ≤ 2*(2*n)) ∧
      (∀ u i j, (T i j).eval (exp (2*u)) =
        exp (2*u)^(2*n)*inhomogeneousSectorTransfer (2*n) n η θ u i j) ∧
      Algebra.adjoin ℂ (Set.range (fun k : ℕ => T.map (fun P => P.coeff k))) =
        Algebra.adjoin ℂ (Set.range (inhomogeneousSectorTransfer (2*n) n η θ)) := by
  choose T hd ht using TransferPolynomial.sectorTransfer_laurent (2*n) n η θ
  let A := inhomogeneousSectorTransfer (2*n) n η θ
  let B := fun k : ℕ => Matrix.map T (fun P => P.coeff k)
  let S := Algebra.adjoin ℂ (Set.range A)
  let R := Algebra.adjoin ℂ (Set.range B)
  refine ⟨T,hd,(fun u i j => ht i j u),le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · rintro _ ⟨k,rfl⟩
    let y := fun i : Fin (2*(2*n)+1) => (i.val:ℂ)+1
    have hi : Function.Injective y := by
      intro i j he
      exact Fin.ext (Nat.cast_injective (R:=ℂ) (add_right_cancel he))
    have hn (i) : y i ≠ 0 := by
      unfold y
      exact_mod_cast (Nat.succ_ne_zero i.val)
    let u := fun i => Complex.log (y i) / 2
    have hu (i) : exp (2*u i) = y i := by
      unfold u
      rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log (hn i)]
    have eq : B k = ∑ i, ((Lagrange.basis univ y i).coeff k * y i^(2*n)) • A (u i) := by
      ext a b
      change (T a b).coeff k = _
      have hp : T a b = Lagrange.interpolate univ y (fun i => (T a b).eval (y i)) := by
        apply Lagrange.eq_interpolate hi.injOn
        refine degree_le_natDegree.trans_lt ?_
        rw [card_univ,Fintype.card_fin]
        exact_mod_cast Nat.lt_succ_of_le (hd a b)
      conv_lhs => rw [hp]
      simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,Matrix.sum_apply,
        Matrix.smul_apply,smul_eq_mul]
      apply sum_congr rfl
      intro i _
      have hx := ht a b (u i)
      rw [hu] at hx
      rw [hx]
      unfold A
      ring
    change B k ∈ S
    rw [eq]
    exact S.sum_mem fun i _ => S.smul_mem (Algebra.subset_adjoin ⟨u i,rfl⟩) _
  rintro _ ⟨u,rfl⟩
  have eq : exp (2*u)^(2*n) • A u = ∑ k ∈ range (2*(2*n)+1), exp (2*u)^k • B k := by
    ext a b
    simp only [A,B,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Matrix.map_apply,← ht,
      eval_eq_sum_range' (Nat.lt_succ_of_le (hd a b))]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hm : exp (2*u)^(2*n) • A u ∈ R := by
    rw [eq]
    exact R.sum_mem fun i _ => R.smul_mem (Algebra.subset_adjoin ⟨i,rfl⟩) _
  have hh := R.smul_mem hm (exp (2*u)^(2*n))⁻¹
  rwa [inv_smul_smul₀ (pow_ne_zero _ (exp_ne_zero _))] at hh

end XXZ.Paper93B.GA
