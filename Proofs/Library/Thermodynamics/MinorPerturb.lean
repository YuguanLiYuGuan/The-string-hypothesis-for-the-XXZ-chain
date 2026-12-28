import XXZ.PhaseFourMinorLower
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Stability under the remainder left by the Cauchy expansion. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step70.Volume
variable {m : Type} [Fintype m] [DecidableEq m] {𝕜 : Type} [NormedField 𝕜]
variable {S A F : Matrix m m 𝕜} {p e : ℝ}

theorem stable_vec (hl : F*S=1) (hp : Entry F p) (he : Entry (S-A) e)
    (hs : (Fintype.card m:ℝ) * ((Fintype.card m:ℝ)*(p*e)) ≤ 1/2)
    (v : m → 𝕜) (K : ℝ) (hf : ∀ j, ‖((F*A) *ᵥ v) j‖ ≤ K) (i : m) : ‖v i‖ ≤ 2*K := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => ‖v j‖) ⟨i,mem_univ _⟩
  have h := hp.prod he
  rw [mul_sub,hl] at h
  let t := (Fintype.card m:ℝ)*(p*e)
  have h₀ : ‖((1-F*A) *ᵥ v) j‖ ≤ 1/2 * ‖v j‖ := by
    rw [mulVec,dotProduct]
    refine (norm_sum_le _ _).trans ?_
    have h₁ (k) : ‖(1-F*A) j k * v k‖ ≤ t * ‖v j‖ := by
      rw [norm_mul]
      exact mul_le_mul (h j k) (hj k (mem_univ _)) (norm_nonneg _)
        ((norm_nonneg _).trans (h j k))
    apply (sum_le_sum (s:=univ) (fun k _ => h₁ k)).trans
    simpa only [t,sum_const,nsmul_eq_mul,card_univ,←mul_assoc] using
      mul_le_mul_of_nonneg_right hs (norm_nonneg (v j))
  rw [sub_mulVec,one_mulVec,Pi.sub_apply] at h₀
  have ht := norm_add_le (v j - ((F*A) *ᵥ v) j) (((F*A) *ᵥ v) j)
  rw [sub_add_cancel] at ht
  exact (hj i (mem_univ _)).trans (by linarith only [hf j,h₀,ht])

theorem stable (hl : F*S=1) (hp : Entry F p) (he : Entry (S-A) e)
    (hs : (Fintype.card m:ℝ) * ((Fintype.card m:ℝ)*(p*e)) ≤ 1/2) :
    A*A⁻¹=1 ∧ Entry A⁻¹ (2*p) := by
  have ha : A.det ≠ 0 := by
    intro h
    obtain ⟨v,hv,h₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply hv
    ext i
    have hb := stable_vec hl hp he hs v 0 (fun j => by
      rw [←mulVec_mulVec,h₀];simp) i
    simpa using hb
  have hh := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha)
  refine ⟨hh,fun i j => stable_vec hl hp he hs (fun k => A⁻¹ k j) p ?_ i⟩
  intro k
  change ‖((F*A)*A⁻¹) k j‖ ≤ p
  rw [Matrix.mul_assoc,hh,mul_one]
  exact hp k j

end XXZ.Step70.Volume
end
