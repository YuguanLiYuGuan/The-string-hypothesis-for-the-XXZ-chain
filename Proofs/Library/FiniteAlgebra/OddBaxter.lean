import XXZ.PhaseThreeOddDet
/-! Step 65 (1) to (2). Use the congruence only on the unvaried
column. In particular no station derivative of a Baxter congruence
is assumed. -/
noncomputable section
open PowerSeries
namespace XXZ.Step65.Odd

abbrev flip : Series →+* Series := rescale (-1)
def bracket (p q r s : Series) := p*s - q*r

theorem bracket_swap (p q r s : Series) : bracket p q r s = -bracket r s p q := by
  unfold bracket
  ring

theorem flip_dvd {N : ℕ} {Z : Series} (h : X^N ∣ Z) : X^N ∣ flip Z := by
  rw [X_pow_dvd_iff] at h ⊢
  intro i hi
  rw [flip,coeff_rescale,h i hi,mul_zero]

theorem exchange {N : ℕ} {p q R : Series}
    (hp : X^N ∣ flip p - R*p) (hq : X^N ∣ flip q - R*q) (r s : Series) :
    X^N ∣ bracket (flip p) (flip q) r s - R * bracket p q r s := by
  convert dvd_sub (dvd_mul_of_dvd_left hp s) (dvd_mul_of_dvd_left hq r) using 1
  unfold bracket
  ring

theorem variation_of_exchange {L : ℕ} {α ν : ℂ} {p q V R U : Series}
    {B J : Mat L} (r s : Fin L → Series)
    (hp : X^(2*L+1) ∣ flip p - R*p) (hq : X^(2*L+1) ∣ flip q - R*q)
    (hb : ∀ j, col B j (C ν * U + C α) = bracket p q (r j) (s j))
    (hj : ∀ j, (2:Series) * (X * (C ν * col J j (X^2 * V))) =
      bracket (flip p) (flip q) (r j) (s j) +
        bracket (flip (r j)) (flip (s j)) p q) :
    Variation α ν V R U B J := by
  intro j i
  have hd := exchange hp hq (r j) (s j)
  have h := (X_pow_dvd_iff.mp (dvd_sub hd (flip_dvd hd))) (2*i.val+1) (by omega)
  have hf (f : Series) : flip (flip f) = f := by
    rw [flip,rescale_rescale,neg_one_mul,neg_neg,rescale_one,RingHom.id_apply]
  rw [map_sub (flip) (bracket _ _ _ _),show
    flip (bracket (flip p) (flip q) (r j) (s j)) =
        bracket p q (flip (r j)) (flip (s j)) by
          simp only [bracket,map_sub,map_mul,hf]] at h
  dsimp only
  rw [hj,hb,bracket_swap (flip (r j)),← sub_eq_add_neg,←sub_eq_zero,←map_sub]
  change coeff _ (_ - (_ - flip _)) = _
  convert h using 2
  ring

end XXZ.Step65.Odd
