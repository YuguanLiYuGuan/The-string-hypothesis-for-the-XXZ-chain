import XXZ.BetheSectorCommute
import XXZ.BetheTransferSitePermutation

/-! At every inhomogeneity the scalar Bethe formula and the actual
fixed-magnetization transfer matrix satisfy the same inversion relation. -/
noncomputable section
open Complex Function Finset Polynomial
open scoped Polynomial
namespace XXZ.Bethe

private theorem scalar_at_zero {L m : ℕ} {η : ℂ} (hη : sinh η≠0) (δ : Fin L → ℂ)
    (A : Fin m → ℂ) (ha : ∀ i, sinh (A i)≠0) (hb : ∀ i, sinh (A i+η)≠0) :
    siteTransferEigenvalue L η A (latticeSitePolynomial δ) 0=
      2*∏ j, siteUnitarityFactor η (δ j) := by
  have wt (x : ℂ) : sinh (η+x)*sinh (η-x)/sinh η^2=siteUnitarityFactor η x := by
    have eq := XXZ.BetheFusion.weight_identity x η
    rw [add_comm η x,show η-x= -(x-η) from by ring,sinh_neg]
    unfold siteUnitarityFactor
    rw [mul_neg,←eq,div_pow]
    field_simp [hη]
    exact neg_sub _ _
  unfold siteTransferEigenvalue latticeSitePolynomial
  have root (i : Fin m) := transferRootFirst_zero (ha i) (hb i)
  rw [mul_zero, zero_add, div_self hη, sub_self, zero_mul, mul_zero, add_zero,
    transferSiteFactor_product]
  simp only [root, prod_const_one, mul_one, wt, one_add_one_eq_two]

theorem sectorTransfer_eq_scalar_at_zero {L M m : ℕ} {η : ℂ} (hη : sinh η≠0)
    (δ : Fin L → ℂ) (A : Fin m → ℂ) (ha : ∀ i, sinh (A i)≠0) (hb : ∀ i, sinh (A i+η)≠0) :
    inhomogeneousSectorTransfer L M η δ 0 =
      siteTransferEigenvalue L η A (latticeSitePolynomial δ) 0 • (1 : Matrix (Sector L M) (Sector L M) ℂ) := by
  rw [scalar_at_zero hη δ A ha hb]
  exact inhomogeneousSectorTransfer_spectral_zero _ _ hη δ

private theorem scalar_on_omitting_site {N m : ℕ} {η : ℂ} (hη : sinh η≠0)
    (δ : Fin (N+1) → ℂ) (A : Fin m → ℂ) (j : Fin (N+1))
    (pre tail : List (Fin (N+1))) (ls : List.ofFn id=pre++j::tail)
    (p : sinh (2*δ j+η)≠0) (n : sinh (2*(-δ j)+η)≠0)
    (reg : ∀ i, sinh (A i-δ j)≠0 ∧ sinh (A i+δ j)≠0 ∧
        sinh ((A i+η)-δ j)≠0 ∧ sinh ((A i+η)+δ j)≠0) :
    siteTransferEigenvalue (N+1) η A (latticeSitePolynomial δ) (-δ j) *
      siteTransferEigenvalue (N+1) η A (latticeSitePolynomial δ) (δ j) =
      exteriorSiteScalar η (δ j) δ (pre++tail) := by
  classical
  let σ : Equiv.Perm (Fin (N+1)) := Equiv.swap 0 j
  have sj : σ 0=j := Equiv.swap_apply_left _ _
  have pp := siteTransferEigenvalue_outer_inversion hη (δ ∘ σ) A (by simpa [sj] using p)
    (by simpa [sj] using n) (by simpa [sj] using reg)
  have poly : (∏ i, (X-C (cosh (2*δ (σ i)))))=latticeSitePolynomial δ :=
    Equiv.prod_comp σ (fun i => X-C (cosh (2*δ i)))
  simp only [Function.comp_apply,sj,poly] at pp
  rw [pp]
  have all : (List.ofFn σ).Perm (List.ofFn (id : Fin (N+1) → Fin (N+1))) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr σ.injective)
      (List.nodup_ofFn.mpr injective_id)).mpr
    intro k
    constructor
    · intro _
      exact List.mem_ofFn.mpr ⟨k,rfl⟩
    · intro _
      exact List.mem_ofFn.mpr (σ.surjective k)
  rw [List.ofFn_succ,sj,ls] at all
  have rest : (List.ofFn (fun i : Fin N => σ i.succ)).Perm (pre++tail) :=
    (all.trans List.perm_middle).cons_inv
  let f (i : Fin (N+1)) := siteUnitarityFactor η (δ j-δ i)*siteUnitarityFactor η (δ j+δ i)
  have val := (rest.map f).prod_eq
  unfold exteriorSiteScalar doubleRowFactor
  congr 1
  simpa only [f,List.map_ofFn] using! val

private theorem rowTrace_eq_traced {I : Type*} [DecidableEq I] (η : ℂ) (δ : I → ℂ)
    (cs : List I) (u : ℂ) (w : SpinAmplitudes I) :
    rowTrace η δ cs u w=tracedInhomogeneousRow η u δ cs w := by
  funext x
  exact rowTrace_apply _ _ _ _ _ _

theorem sectorTransfer_site_inversion {L M m : ℕ} {η : ℂ} (hη : sinh η≠0)
    (δ : Fin L → ℂ) (A : Fin m → ℂ) (j : Fin L)
    (p : sinh (2*δ j+η)≠0) (n : sinh (2*(-δ j)+η)≠0)
    (reg : ∀ i, sinh (A i-δ j)≠0 ∧ sinh (A i+δ j)≠0 ∧
        sinh ((A i+η)-δ j)≠0 ∧ sinh ((A i+η)+δ j)≠0) :
    inhomogeneousSectorTransfer L M η δ (-δ j) * inhomogeneousSectorTransfer L M η δ (δ j) =
      (siteTransferEigenvalue L η A (latticeSitePolynomial δ) (-δ j) *
        siteTransferEigenvalue L η A (latticeSitePolynomial δ) (δ j)) •
          (1 : Matrix (Sector L M) (Sector L M) ℂ) := by
  cases L with
  | zero => exact j.elim0
  | succ N =>
    have hit : j∈List.ofFn (id : Fin (N+1) → Fin (N+1)) := List.mem_ofFn.mpr ⟨j,rfl⟩
    obtain ⟨pre,tail,ls⟩ := List.mem_iff_append.mp hit
    have ds : (pre++j::tail).Nodup := ls ▸ List.nodup_ofFn.mpr injective_id
    rw [scalar_on_omitting_site hη δ A j pre tail ls p n reg]
    have inj : Injective (@sectorBits (N+1) M) := by
      intro s t eq
      apply Subtype.ext
      ext i
      simpa [sectorBits] using congrFun eq i
    ext s t
    rw [sectorTransfer_product_entry,rowTrace_eq_traced,rowTrace_eq_traced,ls,
      tracedInhomogeneousRow_site_inversion_all hη δ j pre tail ds]
    simp [basisAmplitude,inj.eq_iff,Matrix.one_apply,smul_eq_mul]

end XXZ.Bethe
