import XXZ.FcPermuteTrace

/-! Adjacent changes of the inhomogeneities and the sign at the last site
on every fixed sector. The matrix restriction uses the expansion from
BetheSectorCommute.lean. The normalization is that of finite.tex §Degree. -/

noncomputable section
open Complex
namespace XXZ.Bethe

variable {L : ℕ}

def sectorPart (M : ℕ) (F : Module.End ℂ (SpinAmplitudes (Fin L))) :
    Matrix (Sector L M) (Sector L M) ℂ :=
  fun s t => F (basisAmplitude t) (sectorBits s)

def PreservesNumber (F : Module.End ℂ (SpinAmplitudes (Fin L))) : Prop :=
  ∀ (M : ℕ) (w : SpinAmplitudes (Fin L)), (∀ x, numberDown x ≠ M → w x = 0) →
    ∀ x, numberDown x ≠ M → F w x = 0

theorem fixed_rawChecked (j k : Fin L) (η v : ℂ) : PreservesNumber (rawChecked j k η v) := by
  intro M w hw x hx
  have hs := hw (x ∘ Equiv.swap j k) (by simpa only [numberDown_swap] using hx)
  simp [rawChecked_entry,hw x hx,hs]

theorem sectorPart_mul (M : ℕ) (F G : Module.End ℂ (SpinAmplitudes (Fin L)))
    (hg : PreservesNumber G) :
    sectorPart M F * sectorPart M G = sectorPart M (F * G) := by
  ext s t
  symm
  have ex := expand_fixed (G (basisAmplitude t)) (hg M _ (basis_fixed t))
  apply (congrArg (fun z => F z (sectorBits s)) ex).trans
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mul_apply,
    sectorPart]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem sectorPart_rowTrace (M : ℕ) (η : ℂ) (δ : Fin L → ℂ) (u : ℂ) :
    sectorPart M (rowTrace η δ (List.ofFn id) u) =
      inhomogeneousSectorTransfer L M η δ u := by
  ext s t
  simp only [sectorPart,rowTrace_apply]
  rfl

def checkedR (M : ℕ) (j k : Fin L) (η v : ℂ) : Matrix (Sector L M) (Sector L M) ℂ :=
  (sinh (v+η) / sinh η)⁻¹ • sectorPart M (rawChecked j k η v)

theorem sectorBasis_entry {M : ℕ} (s t : Sector L M) :
    basisAmplitude t (sectorBits s) = (1 : Matrix (Sector L M) (Sector L M) ℂ) s t := by
  have inj : Function.Injective (@sectorBits L M) := by
    intro i j h
    apply Subtype.ext
    ext k
    simpa [sectorBits] using congrFun h k
  simp [basisAmplitude,inj.eq_iff,Matrix.one_apply]

theorem checkedR_zero (M : ℕ) (j k : Fin L) {η : ℂ} (hη : sinh η ≠ 0) :
    checkedR M j k η 0 = 1 := by
  ext s t
  simp [checkedR,sectorPart,rawChecked_entry,hη,sectorBasis_entry]

theorem checkedR_parallel {M : ℕ} (j k : Fin L) {η v : ℂ}
    (hη : sinh η ≠ 0) (hv : sinh (v+η) ≠ 0)
    (s t : Sector L M) (h : sectorBits s j = sectorBits s k) :
    checkedR M j k η v s t = (1 : Matrix (Sector L M) (Sector L M) ℂ) s t := by
  simp only [checkedR,sectorPart,Matrix.smul_apply,smul_eq_mul,rawChecked_entry,h,
    ite_true,sectorBasis_entry,← mul_assoc, inv_mul_cancel₀ (div_ne_zero hv hη),one_mul]

private theorem drop_sites (j : Fin L) :
    (List.ofFn (id : Fin L → Fin L)).drop j.val =
      j :: (List.ofFn id).drop (j.val + 1) := by
  rw [List.drop_eq_getElem_cons
    (show j.val < (List.ofFn (id : Fin L → Fin L)).length by simp)]
  simp

theorem inhomogeneousSectorTransfer_adjacent (M : ℕ) {j k : Fin L}
    (hjk : j.val+1=k.val) {η : ℂ} (hη : sinh η ≠ 0) (δ : Fin L → ℂ) (u : ℂ) :
    inhomogeneousSectorTransfer L M η (δ ∘ Equiv.swap j k) u *
        checkedR M j k η (δ k - δ j) =
      checkedR M j k η (δ k - δ j) * inhomogeneousSectorTransfer L M η δ u := by
  let s := List.ofFn (id : Fin L → Fin L)
  let pre := s.take j.val
  let tail := s.drop (k.val+1)
  have hs : List.ofFn id = pre ++ j::k::tail := by
    have h := List.take_append_drop j.val (List.ofFn (id : Fin L → Fin L))
    rw [drop_sites j,hjk,drop_sites k] at h
    exact h.symm
  have hd : (pre++j::k::tail).Nodup := hs ▸ (List.nodup_ofFn.mpr Function.injective_id)
  obtain ⟨-,kn,dis⟩ := List.nodup_append.mp hd
  obtain ⟨jn,kt⟩ := List.nodup_cons.mp kn
  have jk : j ≠ k := fun e => jn (by simp [e])
  have jt : j ∉ tail := fun h => jn (List.mem_cons_of_mem _ h)
  have jp : j ∉ pre := fun h => dis j h j (by simp) rfl
  have kp : k ∉ pre := fun h => dis k h k (by simp) rfl
  rw [checkedR,Matrix.mul_smul,Matrix.smul_mul,
    ← sectorPart_rowTrace,← sectorPart_rowTrace,
    sectorPart_mul _ _ _ (fixed_rawChecked _ _ _ _),
    sectorPart_mul _ _ _ (fun m w hw => fixed_trace _ _ _ _ w m hw),hs]
  congr 2
  apply LinearMap.ext
  exact rowTrace_checked jk hη δ pre tail jp kp jt (List.nodup_cons.mp kt).1 u

theorem inhomogeneousSectorTransfer_last_sign (M : ℕ) (j : Fin L) (hj : j.val+1=L)
    (η u : ℂ) (δ : Fin L → ℂ) :
    inhomogeneousSectorTransfer L M η (Function.update δ j (-δ j)) u =
      inhomogeneousSectorTransfer L M η δ u := by
  let pre := (List.ofFn (id : Fin L → Fin L)).take j.val
  have hs : List.ofFn id = pre ++ [j] := by
    have h := List.take_append_drop j.val (List.ofFn (id : Fin L → Fin L))
    rw [drop_sites j, List.drop_eq_nil_of_le (by simp [hj])] at h
    exact h.symm
  have hd : (pre ++ [j]).Nodup := hs ▸ (List.nodup_ofFn.mpr Function.injective_id)
  rw [← sectorPart_rowTrace,← sectorPart_rowTrace,hs]
  apply congrArg (sectorPart M)
  apply rowTrace_last_sign j η u pre _ (by simp)
  intro i hi
  exact Function.update_of_ne (fun h => (List.nodup_append.mp hd).2.2 i hi j (by simp) h) _ _

end XXZ.Bethe
