import XXZ.PhaseThreeSignFourier

/-! A relation between columns at every sign pattern is unchanged by
permuting the selected rows. Projecting to j odd rows then removes every
column whose number of odd exponents differs from j. -/

noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed.Sign
open Step37
variable {n a : ℕ} {y : Fin n → ℝ} {c : Index n a → ℝ}

private theorem permuted_rows (h : ∀ s : Pattern n a, ∑ q, c q * entry y s q = 0)
    (f : Fin a → Fin n) (hf : Function.Injective f) (σ : Fin a → Bool) :
    ∑ q, c q * (Matrix.of fun i k => (bit (σ i) * y (f i))^degree q k).det = 0 := by
  let S : Sector n a := ⟨univ.map (⟨f,hf⟩ : Fin a ↪ Fin n), by simp⟩
  have hs (i : Fin a) : ∃ k, cmp_ord S k = f i := by
    apply cmp_exists_ord
    exact Finset.mem_map.mpr ⟨i,mem_univ _,rfl⟩
  choose g hg using hs
  have hg' : Function.Injective g := fun i j e => hf
    ((hg i).symm.trans ((congrArg (cmp_ord S) e).trans (hg j)))
  let p := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg')
  let s : Pattern n a := (S,σ ∘ p.symm)
  have he (i : Fin a) : value y s (p i) = bit (σ i) * y (f i) := by
    change bit (σ (p.symm (p i))) * y (cmp_ord S (g i)) = _
    rw [Equiv.symm_apply_apply, hg]
  have hd (q : Index n a) :
      (Matrix.of fun i k => (bit (σ i) * y (f i))^degree q k).det =
        (Equiv.Perm.sign p : ℝ) * entry y s q := by
    rw [entry, ← Matrix.det_permute]
    congr 1
    ext i k
    simp only [Matrix.of_apply, Matrix.submatrix_apply, he, id_eq]
  simp_rw [hd]
  calc
    _ = (Equiv.Perm.sign p : ℝ) * ∑ q, c q * entry y s q := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun q _ => by ring
    _ = 0 := by rw [h, mul_zero]

theorem extract (h : ∀ s : Pattern n a, ∑ q, c q * entry y s q = 0)
    (f : Fin a → Fin n) (hf : Function.Injective f) (j : Fin (a+1)) :
    ∑ R : Sector n j.val, ∑ S : Sector (n-j.val) (a-j.val),
      c ⟨j,R,S⟩ * (block (y ∘ f) j ⟨j,R,S⟩).det = 0 := by
  have hv : ∑ q, c q * (block (y ∘ f) j q).det = 0 := by
    simp only [block_det, Finset.mul_sum, Function.comp_apply]
    rw [sum_comm]
    apply sum_eq_zero
    intro σ _
    let d := ∏ i, factor (mask j i) (σ i) / 2
    refine Eq.trans ?_ ((congrArg (d * ·) (permuted_rows h f hf σ)).trans (mul_zero d))
    rw [Finset.mul_sum]
    exact sum_congr rfl fun q _ => mul_left_comm _ _ _
  rw [Fintype.sum_sigma, sum_eq_single j] at hv
  · rw [Fintype.sum_prod_type] at hv
    exact hv
  · intro i _ hi
    exact sum_eq_zero fun p _ =>
      mul_eq_zero_of_right _ (block_det_zero _ _ _ hi)
  · exact fun he => (he (mem_univ j)).elim

end XXZ.Step61.Fixed.Sign
