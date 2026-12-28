import XXZ.PhaseFourMinorSandwich

/-! Restrict the bad constants in the inverse interpolation to the rank
of the perturbation. No choice of a pivot minor of the small block. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step70.Volume
variable {m b N r : Type} [Fintype N] [DecidableEq N]
  [Fintype m] [DecidableEq m] [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
  {𝕜 : Type} [NormedField 𝕜]

omit [DecidableEq N] [DecidableEq m] [Fintype m] [Fintype r] [DecidableEq r] in
theorem Entry.triple {J : Matrix N N 𝕜} {V : Matrix m N 𝕜} {U : Matrix N r 𝕜}
    {R H K : ℝ} (h₁ : Entry V H) (h₂ : Entry J (R*R)) (h₃ : Entry U K) :
    Entry (V*J*U) ((Fintype.card N*R*H)*(Fintype.card N*R*K)) := by
  intro i j
  refine (sandwich (h₁ i) h₂ (fun a => h₃ a j)).trans (le_of_eq ?_)
  ring

theorem completed_lower
    (J I : Matrix N N 𝕜) (U : Matrix N m 𝕜) (U' : Matrix N b 𝕜)
    (V : Matrix m N 𝕜) (V' : Matrix b N 𝕜)
    (S : Matrix m N 𝕜) (S' : Matrix b N 𝕜)
    (T : Matrix N m 𝕜) (T' : Matrix N b 𝕜)
    (W : Matrix m r 𝕜) (Z : Matrix r m 𝕜)
    (hi : J*I = 1) (hs : fromCols U U'*fromRows S S' = 1)
    (ht : fromRows V V'*fromCols T T' = 1)
    {z R K : ℝ} (hz : 0 ≤ z) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hw : Entry W z) (hx : Entry Z z)
    (hb : Entry I (R*R)) (hp : Entry S K) (hp' : Entry S' 1)
    (hq : Entry T K) (hq' : Entry T' 1) :
    ‖(V*J*U-W*Z).det‖ ≤ ‖(fromRows V V'*J*fromCols U U').det‖ *
      (((Fintype.card r + Fintype.card b).factorial:ℝ) *
       (adjCost m z (Fintype.card N*R*K) ^ Fintype.card r *
         (Fintype.card N*R*1)^Fintype.card b)^2) := by
  have he : (fromRows V V'*J*fromCols U U') * (fromRows S S'*I*fromCols T T') = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (fromCols U U'),hs,Matrix.one_mul,
      ← Matrix.mul_assoc J,hi,Matrix.one_mul,ht]
  rw [fromRows_mul,fromRows_mul_fromCols,fromRows_mul,fromRows_mul_fromCols] at he
  rw [fromRows_mul,fromRows_mul_fromCols]
  exact lower _ _ _ _ W Z _ _ _ _ he hz (by positivity) (by positivity)
    hw hx (hp.triple hb hq) (hp.triple hb hq') (hp'.triple hb hq) (hp'.triple hb hq')

theorem control_inverse (G F : Matrix m m 𝕜) (hi : G*F=1) {p : ℝ} (hp : Entry F p) :
    1 ≤ ‖G.det‖ * (((Fintype.card m).factorial:ℝ)*p^Fintype.card m) := by
  have he : ‖F.det‖ ≤ ((Fintype.card m).factorial:ℝ)*p^Fintype.card m := by
    simpa using weighted_bound F (fun _ => p) (fun _ => 1) (by simpa [Entry] using hp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (norm_nonneg G.det))
  rw [←norm_mul,←det_mul,hi,det_one,norm_one]

end XXZ.Step70.Volume
end

