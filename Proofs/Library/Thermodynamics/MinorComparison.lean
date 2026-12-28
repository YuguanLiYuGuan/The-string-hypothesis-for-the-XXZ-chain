import XXZ.PhaseFourMinorDual

/-! Step 70, §4.2. Finite comparison. The cost of excluding b directions
and the loss on a rank r perturbation are kept separate. -/
noncomputable section
open Matrix
namespace XXZ.Step70.Volume
variable {m N r : Type} [Fintype m] [DecidableEq m] [Fintype N] [DecidableEq N]
  [Fintype r] [DecidableEq r]

def charge (m N r : Type) [Fintype m] [Fintype N] [Fintype r] (d : ℕ)
    (R K z p : ℝ) :=
  ((Fintype.card r + d).factorial:ℝ) *
    (adjCost m z (Fintype.card N*R*loss N (Fin d) K)^Fintype.card r *
      (Fintype.card N*R)^d)^2 *
    ((Fintype.card m).factorial * p^Fintype.card m)

theorem comparison (d : ℕ) (hd : Fintype.card m + d = Fintype.card N)
    (J I : Matrix N N ℂ) (U : Matrix N m ℂ) (V : Matrix m N ℂ)
    (S : Matrix m N ℂ) (T : Matrix N m ℂ)
    (W : Matrix m r ℂ) (Z : Matrix r m ℂ) (F : Matrix m m ℂ)
    (hi : J*I = 1) (hs : S*U=1) (ht : V*T=1) (hf : (V*J*U-W*Z)*F=1)
    (u v : m → ℝ) {R H K z p : ℝ}
    (hR : 0 ≤ R) (hh : 1 ≤ H) (hK : 0 ≤ K) (hz : 0 ≤ z) (hpp : 0 ≤ p)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hj : Entry J (R*R)) (hb : Entry I (R*R)) (hp : Entry S K) (hq : Entry T K)
    (hw : Entry W z) (hx : Entry Z z) (he : Entry F p)
    (h₁ : ∀ i j, ‖(V*J*U) i j‖ ≤ v i * u j)
    (h₂ : ∀ i a, ‖V i a‖ ≤ v i*H) (h₃ : ∀ a j, ‖U a j‖ ≤ u j*H) :
    1 ≤ rows V * ‖J.det‖ * columns U * charge m N r d R K z p ∧
    rows V * ‖J.det‖ * columns U ≤ ((Fintype.card N).factorial:ℝ) *
      ((∏ i, v i)*compCost N (R*R) H^d * ((∏ i, u i)*compCost N (R*R) H^d)) := by
  let e : N ≃ m ⊕ Fin d := Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,hd])
  obtain ⟨U',hu',ho⟩ := supplement U d hd.le
  obtain ⟨X,hv',ho'⟩ := supplement (Vᴴ) d hd.le
  have hvx : V*X=0 := by simpa using congrArg Matrix.conjTranspose hv'
  let V' := Xᴴ
  have ho₁ : V' * V'ᴴ=1 := by simpa [V'] using ho'
  have hv₁ : V * V'ᴴ=0 := by simpa [V'] using hvx
  rw [←installed e J U U' V V' hu' hv₁ ho ho₁]
  have hu₀ := isometry_entries ho
  have hv₀ : Entry V' 1 := (isometry_entries ho').star
  constructor
  · obtain ⟨S₀,hs₀,he₀⟩ := dual e U U' hu' ho hs hp
    obtain ⟨T₀,ht₀,hf₀⟩ := dual_rows e V V' hv₁ ho₁ ht hq
    have h₀ : 0 ≤ loss N (Fin d) K := by unfold loss; positivity
    have hy := completed_lower J I U U' V V' S₀ U'ᴴ T₀ V'ᴴ W Z hi hs₀ ht₀
      hz hR h₀ hw hx hb he₀ hu₀.star hf₀ hv₀.star
    simp only [Fintype.card_fin, mul_one] at hy
    unfold charge
    rw [←mul_assoc _ _ (_ * p^_)]
    exact (control_inverse _ F hf he).trans (mul_le_mul_of_nonneg_right hy (by positivity))
  · simpa only [Fintype.card_fin,hd] using
      upper J U U' V V' u v (mul_self_nonneg R) hh hu hv hj h₁ h₂ h₃ hv₀ hu₀

end XXZ.Step70.Volume
end

