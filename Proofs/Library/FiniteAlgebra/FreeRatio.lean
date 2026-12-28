import Mathlib

/-! Step 60, free point §6. The ratios coming from the signed single
nodes can be large at one sign choice. Multiply over all signs first.
A zero numerator or denominator is harmless for the upper bound. -/
noncomputable section
namespace XXZ.Step60.Free
open Finset

variable {a m : ℕ}

def ratio (x y : ℂ) := (x+y)/(x-y)

def signed (s : Bool) (x : ℂ) := if s then x else -x

private theorem signed_not (s : Bool) (x : ℂ) : signed (!s) x = -signed s x := by
  cases s <;> simp [signed]

theorem ratio_neg_left (x y : ℂ) : ratio (-x) y = (ratio x y)⁻¹ := by
  rw [ratio,ratio,inv_div,show -x+y = -(x-y) by ring,show -x-y = -(x+y) by ring,
    neg_div_neg_eq]

theorem ratio_neg_right (x y : ℂ) : ratio x (-y) = (ratio x y)⁻¹ := by
  simp [ratio,sub_eq_add_neg,inv_div]

private theorem reciprocal_le (x : ℂ) : ‖x * x⁻¹‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx]

private def flipAt (k : Fin a) : Equiv.Perm (Fin a → Bool) where
  toFun s i := if i = k then !(s i) else s i
  invFun s i := if i = k then !(s i) else s i
  left_inv s := by funext i; by_cases h : i = k <;> simp [h]
  right_inv s := by funext i; by_cases h : i = k <;> simp [h]

private theorem over_signs (k : Fin a) (f : (Fin a → Bool) → ℂ)
    (h : ∀ s, f (flipAt k s) = (f s)⁻¹) :
    ‖∏ s, f s‖ ≤ 1 := by
  have hsq : ‖∏ s, f s‖ ^ 2 ≤ 1 := by
    rw [sq, ← norm_mul]
    conv_lhs => arg 1; rhs; rw [← Equiv.prod_comp (flipAt k) f]
    rw [←prod_mul_distrib,norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ => ?_
    rw [h]
    exact reciprocal_le _
  nlinarith

private theorem norm_sign_prod {ι : Type*} (I : Finset ι) (f : (Fin a → Bool) → ι → ℂ)
    (h : ∀ i ∈ I, ‖∏ s, f s i‖ ≤ 1) :
    ‖∏ s, ∏ i ∈ I, f s i‖ ≤ 1 := by
  rw [prod_comm, norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) h

/-- Ratios from the surviving value at a single node. The pole at this
node has already been combined with the vacuum zero. -/
def singleRatio (w : Fin a → ℂ) (s : Fin a → Bool) (i : Fin a) :=
  ∏ k ∈ univ.erase i, ratio (signed (s k) (w k)) (signed (s i) (w i))

theorem singleRatio_le (w : Fin a → ℂ) (i : Fin a) :
    ‖∏ s, singleRatio w s i‖ ≤ 1 := by
  unfold singleRatio
  apply norm_sign_prod
  intro k hk
  have hki := (mem_erase.mp hk).1
  apply over_signs k
  intro s
  simp [flipAt,hki.symm,signed_not,ratio_neg_left]

/-- The factor D₀(-v)/D₀(v) in an entry of the table (5). -/
def rowRatio (w : Fin a → ℂ) (s : Fin a → Bool) (v : ℂ) :=
  ∏ k, ratio (signed (s k) (w k)) v

theorem rowRatio_le (w : Fin a → ℂ) (v : ℂ) :
    ‖∏ s, rowRatio w s v‖ ≤ 1 := by
  unfold rowRatio
  apply norm_sign_prod
  intro k _
  apply over_signs k
  intro s
  simp [flipAt,signed_not,ratio_neg_left]

theorem derivativeRatio_le (w : Fin a → ℂ) (s : Fin a → Bool) (v : ℂ) :
    ‖rowRatio w s v * rowRatio w s (-v)‖ ≤ 1 := by
  have he : rowRatio w s (-v) = (rowRatio w s v)⁻¹ := by
    simp [rowRatio, ratio_neg_right]
  rw [he]
  exact reciprocal_le _

/-- The factors from H_G and the selected squarefree monomial in (8).
The subset I is independent of the signs. -/
def rowFactor (w : Fin a → ℂ) (v : Fin m → ℂ) (I : Finset (Fin m)) (s : Fin a → Bool) :=
  (∏ i, singleRatio w s i)^2 *
    (∏ j, rowRatio w s (v j) * rowRatio w s (-v j))^2 *
    (∏ j ∈ I, rowRatio w s (v j))

theorem rowFactor_le (w : Fin a → ℂ) (v : Fin m → ℂ) (I : Finset (Fin m)) :
    ‖∏ s, rowFactor w v I s‖ ≤ 1 := by
  have h₁ := norm_sign_prod univ (singleRatio w) (fun i _ => singleRatio_le w i)
  have h₂ : ‖∏ s, ∏ j, rowRatio w s (v j) * rowRatio w s (-v j)‖ ≤ 1 := by
    rw [norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ => ?_
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => derivativeRatio_le _ _ _
  have h₃ := norm_sign_prod I (fun s j => rowRatio w s (v j)) (fun j _ => rowRatio_le w (v j))
  unfold rowFactor
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow,prod_pow,norm_mul,norm_mul,norm_pow,norm_pow]
  have hp := pow_le_one₀ (norm_nonneg _) h₁ (n := 2)
  have hq := pow_le_one₀ (norm_nonneg _) h₂ (n := 2)
  exact (mul_le_of_le_one_right (by positivity) h₃).trans
    ((mul_le_of_le_one_right (by positivity) hq).trans hp)

end XXZ.Step60.Free
