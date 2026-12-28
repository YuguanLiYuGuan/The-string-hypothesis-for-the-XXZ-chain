import XXZ.PhaseThreeLocalPowers

/-! Step 61, fixed angle, §4. Bound the compressed eigenvalues directly at
a component of maximal modulus, extending the eigenvector by zero. -/

noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36

variable {n : ℕ}

def scale (n : ℕ) : ℝ := (0.498 * n)⁻¹

private theorem walls_le (s : Word n) : (domainWallCount s : ℝ) ≤ 2 * n := by
  have h : domainWallCount s ≤ 2 * n := by
    change (∑ j : Fin (2*n-1), if (left j ∈ s.val ↔ right j ∈ s.val) then 0 else 1) ≤ 2 * n
    refine le_trans ?_ (show (∑ _ : Fin (2*n-1), (1 : ℕ)) ≤ 2 * n by simp)
    exact sum_le_sum fun _ _ => by split <;> decide
  exact_mod_cast h

theorem row_bound (u : Word n → ℝ) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ s, |u s| ≤ C) (s : Word n) :
    |(chain n 1 (1 / 2) *ᵥ u) s| ≤ 3 * n * C := by
  have hh : |(hopping n *ᵥ u) s| ≤ 2 * n * C := by
    rw [hopping_mulVec, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin (2*n-1), C := by
        refine sum_le_sum fun j _ => ?_
        cases hop s j with
        | none => simpa using hC
        | some t => exact hu t
      _ ≤ 2 * n * C := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (2*n) 1) hC
  rw [chain, one_smul, add_mulVec, smul_mulVec, W, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mulVec_diagonal]
  refine (abs_add_le _ _).trans (le_trans (add_le_add hh ?_) (le_of_eq
    (show 2 * (n : ℝ) * C + 1 / 2 * (2 * n * C) = 3 * n * C by ring)))
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (walls_le s) (hu s) (abs_nonneg _)
    (by positivity)) (by norm_num)

/-- The spectral range used in `cheb_le`, in units of 0.498 n. -/
theorem levels_bound (hn : 1 ≤ n) (j : Kept n) :
    |levels n (scale n) (1 / 2) j| ≤ 3 / 0.498 := by
  let u := transform n (scale n) (1 / 2) j
  let e : Word n → ℝ := fun s => if h : retained s then u ⟨s, h⟩ else 0
  have hu : u ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2
    ((compressed_hermitian n (scale n) (1 / 2)).eigenvectorBasis.orthonormal.ne_zero j)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨s, _, hs⟩ := exists_max_image (univ : Finset (Kept n)) (fun i => |u i|)
    ⟨i, mem_univ _⟩
  have hpos : 0 < |u s| := (abs_pos.mpr hi).trans_le (hs i (mem_univ _))
  have he : ∀ t, |e t| ≤ |u s| := by
    intro t
    unfold e
    split
    · exact hs _ (mem_univ _)
    · simp
  have hc : (chain n (scale n) (1 / 2) *ᵥ e) s.val =
      (compressed n (scale n) (1 / 2) *ᵥ u) s := by
    let f (t : Word n) := chain n (scale n) (1 / 2) s.val t * e t
    change ∑ t, f t = _
    rw [← sum_filter_of_ne (p := retained) (by
      intro t _ h
      by_contra h'
      simp [f, e, h'] at h)]
    rw [sum_subtype (p := retained) _ (by simp)]
    apply sum_congr rfl
    intro t _
    simp [f, e, t.property, compressed]
  have hc' : scale n * (chain n 1 (1 / 2) *ᵥ e) s.val =
      levels n (scale n) (1 / 2) j * u s := by
    have h := hc.trans (congrFun (transform_eigen n (scale n) (1 / 2) j) s)
    simpa only [chain, one_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul, u] using h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hscale : 0 < scale n := by unfold scale; positivity
  apply le_of_mul_le_mul_right _ hpos
  rw [← abs_mul, ← hc', abs_mul, abs_of_pos hscale]
  refine (mul_le_mul_of_nonneg_left (row_bound e hpos.le he s.val) hscale.le).trans_eq ?_
  unfold scale
  field_simp

end XXZ.Step61.Fixed
