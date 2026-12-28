import XXZ.PhaseThreeLocalNorm

/-! Step 61, fixed angle, §§2–4. For any list of distinct prescribed
input words, choose a single independent integer family and bound all its
overlaps with normalized full eigenvectors above the energy threshold. -/

noncomputable section
open Matrix Finset Filter Real
namespace XXZ.Step61.Fixed
open Step33 Step34

variable {n : ℕ} {ι : Type}

theorem initial_retained {s : Word n} (h : initial s) : retained s := by
  have hl : leftHoles s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (not_lt_of_ge (h.1 i (mem_filter.mp hi).1)) (mem_filter.mp hi).2
  have hr : rightParticles s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (not_le_of_gt (h.2 i (mem_filter.mp hi).1)) (mem_filter.mp hi).2
  simp only [retained, hl, hr, card_empty, Nat.cast_zero, and_self]
  unfold η
  positivity

def selected (w : ι ↪ Word n) (hw : ∀ i, initial (w i)) : ι ↪ Kept n where
  toFun i := ⟨w i, initial_retained (hw i)⟩
  inj' := fun _ _ h => w.injective (congrArg Subtype.val h)

def columns (w : ι ↪ Word n) (hw : ∀ i, initial (w i)) : Matrix (Kept n) ι ℝ :=
  (transform n (scale n) (1 / 2)).submatrix id (selected w hw)

theorem columns_orthogonal [DecidableEq ι] (w : ι ↪ Word n) (hw : ∀ i, initial (w i)) :
    (columns w hw)ᵀ * columns w hw = 1 := by
  ext i j
  have h := congrArg (fun M : Matrix (Kept n) (Kept n) ℝ => M (selected w hw i) (selected w hw j))
    (transform_orthogonal n (scale n) (1 / 2))
  simpa [columns, Matrix.mul_apply, Matrix.one_apply] using h

variable [Fintype ι]

def combination (w : ι ↪ Word n) (z : ι → ℤ) (s : Word n) : ℝ :=
  ∑ i, if w i = s then realVector z i else 0

theorem combination_support (w : ι ↪ Word n) (hw : ∀ i, initial (w i)) (z : ι → ℤ) :
    ∀ s, combination w z s ≠ 0 → initial s := by
  intro s hs
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hs
  by_cases h : w i = s
  · exact h ▸ hw i
  · simp [h] at hi

theorem combination_independent {k : ℕ} {e : Fin k → ι → ℤ} (w : ι ↪ Word n)
    (he : LinearIndependent ℝ (fun i => realVector (e i))) :
    LinearIndependent ℝ (fun i => combination w (e i)) := by
  let L : (Word n → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.pi (fun i => LinearMap.proj (w i))
  apply LinearIndependent.of_comp L
  have h : L ∘ (fun i => combination w (e i)) = (fun i => realVector (e i)) := by
    classical
    funext i j
    change combination w (e i) (w j) = _
    simp [combination]
  rwa [h]

theorem combination_coeff (w : ι ↪ Word n) (hw : ∀ i, initial (w i)) (z : ι → ℤ)
    (j : Kept n) :
    coefficient (transform n (scale n) (1 / 2)) (restrictWord (combination w z)) j =
      coefficient (columns w hw) (realVector z) j := by
  unfold coefficient restrictWord combination
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (selected w hw i)]
  · rw [ite_eq_left (show w i = (selected w hw i).val from rfl)]
    simp only [columns, Matrix.submatrix_apply, id_eq]
  · intro s _ hne
    have h : w i ≠ s.val := fun he => hne (Subtype.ext he.symm)
    simp [h]
  · simp

/-- Equations (6) and (7) for the physical chain at Δ = 1/2. The input
from §3 is the count of the two tails by the middle-block estimates.
The energies E here are unscaled. -/
theorem eventually_chain_overlap :
    ∀ᶠ n : ℕ in atTop, ∀ {b : ℕ} {ι τ : Type} [Fintype ι] [Fintype τ]
      (w : ι ↪ Word n) (hw : ∀ i, initial (w i)) (R : τ → ℝ) (q : τ → ℕ),
      |(b : ℝ) - n / 4| ≤ (n : ℝ) ^ ((2 : ℝ) / 3) →
      Fintype.card ι = b.centralBinom →
      (Fintype.card τ : ℝ) ≤ outside n ^ 2 →
      (∀ j, (q j : ℝ) ≤ B n + η * n) →
      (∀ j, R j ≤ blockBound n (q j)) →
      (Fintype.card {j // 1 < |levels n (scale n) (1 / 2) j|} : ℝ) ≤ ∑ j, R j →
      ∃ (k : ℕ) (e : Fin k → ι → ℤ),
        (1 - relativeLoss n) * b.centralBinom ≤ (k : ℝ) ∧
        SmallFamily n (badRows (columns w hw) (levels n (scale n) (1 / 2))) e ∧
        LinearIndependent ℝ (fun i => combination w (e i)) ∧
        ∀ (i : Fin k) (E : ℝ) (v : Word n → ℝ),
          0.499 * n ≤ |E| → ∑ s, v s ^ 2 ≤ 1 →
          (hopping n + (1 / 2 : ℝ) • W n) *ᵥ v = E • v →
          |v ⬝ᵥ combination w (e i)| ≤ exp (-γ * n ^ 2 + 4 * n) := by
  classical
  filter_upwards [eventually_ge_atTop 1, eventually_overlap_of_blocks] with n hn hf
  intro b ι τ _ _ w hw R q hb hd ht hq hR hr
  obtain ⟨k, e, hk, he, hover⟩ := hf (columns w hw) (levels n (scale n) (1 / 2))
    R q hb hd ht hq hR hr (columns_orthogonal w hw) (levels_bound hn)
  refine ⟨k, e, hk, he, combination_independent w he.independent, ?_⟩
  intro i E v hE hv hve
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 499 / 498 ≤ |scale n * E| := by
    rw [abs_mul, abs_of_pos (show 0 < scale n by unfold scale; positivity), scale,
      le_inv_mul_iff₀ (by positivity)]
    linarith
  have hv' : chain n (scale n) (1 / 2) *ᵥ v = (scale n * E) • v := by
    rw [chain, smul_mulVec, hve, mul_smul]
  refine hover i _ _ _ hx ((restricted_norm_le (μ := scale n) (Δ := 1 / 2) v).trans hv) ?_
  intro l hl
  rw [chain_moments (combination_support w hw (e i)) hv' hl]
  simp only [combination_coeff w hw]

end XXZ.Step61.Fixed
