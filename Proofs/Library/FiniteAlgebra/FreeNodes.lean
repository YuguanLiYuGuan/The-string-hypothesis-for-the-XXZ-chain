import XXZ.PhaseThreeFreeTable

/-! Step 60, free point §6. Explicit uniform bounds for the actual
squared nodes and their inverse separations. Relabelling any subset
does not affect the argument. -/
noncomputable section
open Real
namespace XXZ.Step60.Free
variable {n m : ℕ}

def angle (i : Fin n) : ℝ := (i.val+1:ℝ) * (π / height n)
def secSq (i : Fin n) : ℝ := (cos (angle i)^2)⁻¹

private theorem height_pos (n : ℕ) : 0 < height n := by
  unfold height
  positivity

private theorem theta_pos (n : ℕ) : 0 < π / height n :=
  div_pos pi_pos (height_pos n)

private theorem angle_bounds (i : Fin n) :
    π / height n ≤ angle i ∧ angle i + (π / height n) / 2 ≤ π / 2 := by
  have ht := theta_pos n
  constructor
  · exact le_mul_of_one_le_left ht.le (by simp)
  have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have h := mul_le_mul_of_nonneg_right hi ht.le
  have he : (2*(n:ℝ)+1)*(π/height n) = π :=
    mul_div_cancel₀ _ (height_pos n).ne'
  unfold angle
  linarith

private theorem sin_lower {t : ℝ} (hl : π / height n / 2 ≤ t)
    (hu : t ≤ π - π / height n / 2) : (height n)⁻¹ ≤ sin t := by
  have ht := theta_pos n
  have h (x : ℝ) (h₁ : π / height n / 2 ≤ x) (h₂ : x ≤ π / 2) :
      (height n)⁻¹ ≤ sin x := by
    refine le_trans ?_ (mul_le_sin (by linarith) h₂)
    exact le_trans (le_of_eq (show (height n)⁻¹ = 2/π * (π / height n / 2) by
      have := height_pos n
      field_simp)) (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rcases le_total t (π/2) with he|he
  · exact h t hl he
  · rw [← sin_pi_sub t]
    exact h _ (by linarith) (by linarith)

theorem cos_lower (i : Fin n) : (height n)⁻¹ ≤ cos (angle i) := by
  obtain ⟨hl,hu⟩ := angle_bounds i
  rw [← sin_pi_div_two_sub]
  exact sin_lower (by linarith) (by linarith [theta_pos n, pi_pos])

private theorem cos_sq_bounds (i : Fin n) :
    (height n ^ 2)⁻¹ ≤ cos (angle i)^2 ∧ cos (angle i)^2 ≤ 1 := by
  constructor
  · rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (height_pos n).le) (cos_lower i) _
  · nlinarith [abs_cos_le_one (angle i),sq_abs (cos (angle i)),abs_nonneg (cos (angle i))]

theorem secSq_bounds (i : Fin n) : 1 ≤ secSq i ∧ secSq i ≤ height n ^ 2 := by
  have hpos := sq_pos_of_pos (height_pos n)
  obtain ⟨hl,hu⟩ := cos_sq_bounds i
  exact ⟨(one_le_inv₀ ((inv_pos.mpr hpos).trans_le hl)).mpr hu,inv_le_of_inv_le₀ hpos hl⟩

private theorem secSq_sub {i j : Fin n} (hij : i < j) :
    (height n ^ 2)⁻¹ ≤ secSq j - secSq i := by
  have ht := theta_pos n
  have hgap : π / height n ≤ angle j - angle i := by
    have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hij
    have := mul_le_mul_of_nonneg_right h ht.le
    unfold angle
    linarith
  obtain ⟨hi,hi'⟩ := angle_bounds i
  obtain ⟨hj,hj'⟩ := angle_bounds j
  have h₁ : (height n)⁻¹ ≤ sin (angle j + angle i) :=
    sin_lower (by linarith) (by linarith)
  have h₂ : (height n)⁻¹ ≤ sin (angle j - angle i) :=
    sin_lower (by linarith) (by linarith)
  have hH := height_pos n
  have hp : 0 < (height n ^ 2)⁻¹ := by positivity
  have h₃ : (height n ^ 2)⁻¹ ≤ cos (angle i)^2 - cos (angle j)^2 := by
    rw [← inv_pow,sq]
    refine (mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ (height n)⁻¹).trans h₁)).trans ?_
    rw [sin_add,sin_sub]
    have hi0 := sin_sq (angle i)
    have hj0 := sin_sq (angle j)
    apply le_of_eq
    linear_combination cos (angle i)^2 * hj0 - cos (angle j)^2 * hi0
  obtain ⟨hl₁,hu₁⟩ := cos_sq_bounds i
  obtain ⟨hl₂,hu₂⟩ := cos_sq_bounds j
  rw [secSq,secSq, inv_sub_inv (hp.trans_le hl₂).ne' (hp.trans_le hl₁).ne']
  apply h₃.trans
  exact le_div_self (hp.trans_le h₃).le
    (mul_pos (hp.trans_le hl₂) (hp.trans_le hl₁))
    ((mul_le_of_le_one_left (sq_nonneg _) hu₂).trans hu₁)

theorem secSq_sep (i j : Fin n) (hne : i ≠ j) :
    (height n ^ 2)⁻¹ ≤ |secSq i - secSq j| := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [abs_sub_comm]
    exact (secSq_sub h).trans (le_abs_self _)
  exact (secSq_sub h).trans (le_abs_self _)

theorem secSq_nodes (f : Fin m → Fin n) (hf : Function.Injective f) :
    Nodes (height n) (fun j => (secSq (f j) : ℂ)) := by
  have hm := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin,Fintype.card_fin] at hm
  refine ⟨?_,?_,?_,?_⟩
  · have h : (m:ℝ) ≤ n := by exact_mod_cast hm
    unfold height
    linarith
  · intro j
    rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (secSq_bounds _).1)]
    exact (secSq_bounds _).1
  · intro j
    rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (secSq_bounds _).1)]
    exact (secSq_bounds _).2
  · intro i j hij
    rw [←Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs]
    exact inv_le_of_inv_le₀ (sq_pos_of_pos (height_pos _)) (secSq_sep _ _ (hf.ne hij))

end XXZ.Step60.Free
