import StringsIX.TieJump

/-! Theorem 6.1, strict comparison at a tie. The variables t₁, t₂,
g₁, g₂ are the four line densities at heights t'±a and g'±a.
The result also allows a coincident pair with zero derivative. -/
noncomputable section
namespace XXZ.StringsIX.Tie
open Metric Filter InnerProductSpace Real
open scoped Topology
variable {z : ℂ} {g h t u : ℂ → ℝ} {d e R t₁ t₂ g₁ g₂ U Z : ℝ}
set_option maxHeartbeats 700000

def gap (g h t u : ℂ → ℝ) (w : ℂ) := min (g w) (h w) - max (t w) (u w)

theorem strict (hg : g z = h z) (ht : t z = u z)
    (ho : Jump (fun w => g w + h w) z (-4*π*(g₁+g₂)))
    (hi : Jump (fun w => t w + u w) z (-4*π*(t₁+t₂)))
    (hd : HasDerivAt (fun y => g (step z y) - h (step z y)) d 0)
    (he : HasDerivAt (fun y => t (step z y) - u (step z y)) e 0)
    (hZ : |d| = 2*π*Z) (hU : |e| = 2*π*U)
    (hc : t₂ = g₁) (hw : t₁-t₂ ≤ U) (hv : g₁-g₂ ≤ Z)
    (hR : 0 < R)
    (ha : HarmonicContOnCl (gap g h t u) (ball (step z R) R))
    (hb : ∀ x ∈ sphere (step z R) R, 0 ≤ gap g h t u x)
    (hp : 0 < gap g h t u (step z R))
    (hm : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 ≤ gap g h t u (step z (-y))) :
    max (t z) (u z) < min (g z) (h z) := by
  have hj := (min_jump ho hd hg).sub (max_jump hi he ht)
  apply sub_pos.mp
  apply positive hR ha hb hp hm hj
  rw [hZ,hU]
  linarith only [mul_le_mul_of_nonneg_left hw pi_pos.le,
    mul_le_mul_of_nonneg_left hv pi_pos.le,congrArg (fun x => π*x) hc]

#print axioms strict
end XXZ.StringsIX.Tie
end
