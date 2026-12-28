import XXZ.PhaseFourDetOrbitBounds

/-! Step 65 orbit §2, (4) from just the lower estimate of (5).
The input W includes the factor 1+y as in PhaseThreeLowBaxter. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
open Step60.Fusion
variable {m d M N a : ℕ} {R G : ℂ[X]} {r : Rows m} {K : ℝ}

def Separation (r : Rows m) (M : ℕ) (K : ℝ) : Prop :=
  ∀ z, (b m z^M)^2 ≤ K * ∑ i, (b m z^i.val * ‖(r i).eval z‖)^2

def firstCost (m M N a : ℕ) (R : ℂ[X]) (K : ℝ) :=
  let B := K + rowCost m M R
  m*(N+1:ℝ)*loss m a N ((2*M+1)*B) B*2^N

def distanceCost (m M N a : ℕ) (R : ℂ[X]) (K : ℝ) :=
  firstCost m M N a R K * wedgeCost m M N R * (N+M+1:ℝ)

theorem firstCost_nonneg (m M N a : ℕ) (R : ℂ[X]) (hK : 0 ≤ K) :
    0 ≤ firstCost m M N a R K := by
  have ht := rowCost_nonneg m M R
  unfold firstCost loss
  positivity

theorem distance_coeffSum (hm : 2 ≤ m) (hd : d.Coprime m)
    (hn : N+1=M+a*m) (hR : R.Monic) (hr : R.natDegree = M) (hg : G.natDegree ≤ N)
    (he : Expanded (orbitLambda m d) R r M) (hK : 0 ≤ K) (hl : Separation r M K) :
    ∃ P : ℂ[X], P.degree < a ∧ euclidean (G-P.comp (orbitLambda m d)*R) ≤
      firstCost m M N a R K * (wedgeCost m M N R * coeffSum (W (angle d m) G R)) := by
  have hm' : 0 < m := by omega
  obtain ⟨g,hg'⟩ := expand hm' (disc hm' d).monic (disc hm' d).degree hg
  have hb := rowCost_nonneg m M R
  apply distance_of_minors hm' hn he hg' _ (add_nonneg hK hb)
    (mul_nonneg (wedgeCost_nonneg m M N R) (coeffSum_nonneg _)) _ _
    (actual_minors hm hd hR hr hg he hg')
  · intro z hz
    simpa [hz,show (1:ℝ)+1=2 by norm_num] using (disc hm' d).upper z
  · intro i
    exact (actual_rows hm hd hr.le he i).trans (le_add_of_nonneg_left hK)
  intro z
  exact (hl z).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb)
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem distance (hm : 2 ≤ m) (hd : d.Coprime m)
    (hn : N+1=M+a*m) (hR : R.Monic) (hr : R.natDegree = M) (hg : G.natDegree ≤ N)
    (he : Expanded (orbitLambda m d) R r M) (hK : 0 ≤ K) (hl : Separation r M K) :
    ∃ P : ℂ[X], P.degree < a ∧ euclidean (G-P.comp (orbitLambda m d)*R) ≤
      distanceCost m M N a R K * euclidean (W (angle d m) G R) := by
  obtain ⟨P,hP,h⟩ := distance_coeffSum hm hd hn hR hr hg he hK hl
  refine ⟨P,hP,h.trans ?_⟩
  have hs : Complex.sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (show 0 < m by omega) hd 1 (by omega) hm
  have hx := coeffSum_le ((W_le hs G R).trans (Nat.add_le_add hg hr.le))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
    (wedgeCost_nonneg m M N R)) (firstCost_nonneg m M N a R hK)).trans
  unfold distanceCost
  push_cast
  exact le_of_eq (by ring)

end XXZ.Step65.Orbits.Annulus
