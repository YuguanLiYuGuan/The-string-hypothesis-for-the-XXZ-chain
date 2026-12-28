import XXZ.BetheTransferCommute

noncomputable section
open Complex Finset
namespace XXZ.Bethe

def numberDown {I : Type*} [Fintype I] (x : I → Bool) : ℕ :=
  ∑ i, if x i then 1 else 0

theorem numberDown_swap {I : Type*} [Fintype I] [DecidableEq I] (i j : I)
    (x : I → Bool) : numberDown (x ∘ Equiv.swap i j) = numberDown x :=
  Equiv.sum_comp (Equiv.swap i j) (fun i => if x i then (1:ℕ) else 0)

theorem numberDown_option {I : Type*} [Fintype I] (x : Option I → Bool) :
    numberDown x = (if x none then 1 else 0) + numberDown (x ∘ some) := by
  simp only [numberDown,Fintype.sum_option,Function.comp_apply]

private theorem fixed_row {I : Type*} [Fintype I] [DecidableEq I] (a : I)
    (η u : ℂ) (δ : I → ℂ) (cs : List I) (w : SpinAmplitudes I) (M : ℕ)
    (hw : ∀ x, numberDown x≠M → w x=0) :
    ∀ x, numberDown x≠M → inhomogeneousSpinRow a η δ cs u w x=0 := by
  have loc (c : I) (z : ℂ) (g : SpinAmplitudes I)
      (hg : ∀ x, numberDown x≠M → g x=0) (x : I → Bool) (hn : numberDown x≠M) :
      localR a c η z g x=0 := by
    have hs := hg (x ∘ Equiv.swap a c) (by simpa only [numberDown_swap] using hn)
    simp [localR,swapSpin,hg x hn,hs]
  induction cs generalizing w with
  | nil => exact hw
  | cons c cs ih => exact loc _ _ _ (ih _ (loc _ _ _ hw))

theorem fixed_trace {I : Type*} [Fintype I] [DecidableEq I] (η u : ℂ) (δ : I → ℂ)
    (cs : List I) (w : SpinAmplitudes I) (M : ℕ) (hw : ∀ x, numberDown x≠M → w x=0)
    (x : I → Bool) (hn : numberDown x≠M) : rowTrace η δ cs u w x=0 := by
  have entry (b : Bool) : rowEntry η δ cs u b b w x=0 := by
    rw [rowEntry_apply]
    apply fixed_row _ _ _ _ _ _ ((if b then 1 else 0)+M)
    · intro z h
      by_cases hz : z none=b
      · simp only [auxKet,hz,ite_true]
        apply hw
        intro n
        exact h (by rw [numberDown_option,hz,n])
      · simp [auxKet,hz]
    · rw [numberDown_option]
      change (if b then 1 else 0) + numberDown x ≠ (if b then 1 else 0) + M
      exact fun h => hn (Nat.add_left_cancel h)
  simp [rowTrace,entry]

private theorem sectorCard {L M : ℕ} (s : Sector L M) : numberDown (sectorBits s)=M := by
  classical
  simp [numberDown,sectorBits,s.2]

theorem bits_of_card {L M : ℕ} {x : Fin L → Bool} (h : numberDown x=M) :
    ∃ s : Sector L M, x=sectorBits s := by
  classical
  let f := univ.filter (fun j => x j=true)
  have card : f.card=M := by simpa [numberDown,f,sum_boole] using h
  refine ⟨⟨f,card⟩,?_⟩
  funext j
  cases hj : x j <;> simp [sectorBits,f,hj]

theorem basis_fixed {L M : ℕ} (s : Sector L M) (x : Fin L → Bool) (h : numberDown x≠M) :
    basisAmplitude s x=0 := by
  simp [basisAmplitude,show x ≠ sectorBits s from fun eq => h (eq ▸ sectorCard s)]

theorem expand_fixed {L M : ℕ} (w : SpinAmplitudes (Fin L))
    (hw : ∀ x, numberDown x≠M → w x=0) :
    w = ∑ s : Sector L M, w (sectorBits s) • basisAmplitude s := by
  classical
  have inj : Function.Injective (@sectorBits L M) := by
    intro s t h; apply Subtype.ext; ext j; simpa [sectorBits] using congrFun h j
  funext x
  by_cases h : numberDown x=M
  · obtain ⟨s,rfl⟩ := bits_of_card h
    simp [basisAmplitude,inj.eq_iff,Finset.sum_apply,Pi.smul_apply]
  · simp [Finset.sum_apply,Pi.smul_apply,hw x h,fun s => basis_fixed s x h]

private theorem sectorTransfer_apply_row (L M : ℕ) (η : ℂ) (δ : Fin L → ℂ) (u : ℂ)
    (s t : Sector L M) : inhomogeneousSectorTransfer L M η δ u s t =
      rowTrace η δ (List.ofFn id) u (basisAmplitude t) (sectorBits s) := by
  rw [rowTrace_apply]; rfl

theorem sectorTransfer_product_entry (L M : ℕ) (η : ℂ) (δ : Fin L → ℂ) (p q : ℂ)
    (s t : Sector L M) :
    (inhomogeneousSectorTransfer L M η δ p * inhomogeneousSectorTransfer L M η δ q) s t =
    rowTrace η δ (List.ofFn id) p (rowTrace η δ (List.ofFn id) q (basisAmplitude t)) (sectorBits s) := by
  let sites := List.ofFn (id : Fin L → Fin L)
  let T := rowTrace η δ sites
  symm
  have ex := expand_fixed (T q (basisAmplitude t)) (fixed_trace η q δ sites _ M (basis_fixed t))
  apply (congrArg (fun z => T p z (sectorBits s)) ex).trans
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mul_apply,
    sectorTransfer_apply_row]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

/-- The actual double-row matrices in each fixed magnetization sector commute
for every pair of spectral parameters and all complex site shifts. -/
theorem inhomogeneousSectorTransfer_commute (L M : ℕ) (η : ℂ) (hη : sinh η≠0)
    (δ : Fin L → ℂ) (u v : ℂ) :
    Commute (inhomogeneousSectorTransfer L M η δ u) (inhomogeneousSectorTransfer L M η δ v) := by
  let sites := List.ofFn (id : Fin L → Fin L)
  have id' := physical_transfer_commute η hη δ sites (List.nodup_ofFn.mpr Function.injective_id) u v
  change _ * _ = _ * _
  ext s t
  rw [sectorTransfer_product_entry,sectorTransfer_product_entry]
  exact congrFun (DFunLike.congr_fun id'.eq (basisAmplitude t)) (sectorBits s)

end XXZ.Bethe
