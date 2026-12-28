import XXZ.PhaseFourDetOrbitSeparation
import XXZ.PhaseFourDetOrbitReduced

/-! Step 65 orbit §2. The explicit bound in (4) on a regular
homogeneous branch. The coefficient sums appearing here are finite
for each choice of the centre data. Their uniform estimates are
separate from the argument proving the inequality. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step65.Det
variable {n m d : ℕ} {A B : ℂ → ℂ[X]} {U V R P T H D : ℂ[X]}

def source (m d : ℕ) (P T U V : ℂ[X]) :=
  P.comp (orbitLambda m d)*V - T.comp (orbitLambda m d)*U

def sourceBound (m d : ℕ) (D : ℂ[X]) :=
  ∑ i : Fin m, coeffSum (W (angle d m) D (X^i.val))

def extent (n : ℕ) (R : ℂ[X]) := n+(n-R.natDegree)

def estimateCost (n m d : ℕ) (R P H D : ℂ[X]) :=
  distanceCost m R.natDegree (extent n R-1) (2*P.natDegree) R
    ((separationCost m R.natDegree (extent n R) R H (sourceBound m d D)
      (deriv (δ m) (angle d m)))^2)

theorem applied (hm : 2 ≤ m) (hd : d.Coprime m) (hn : m ≤ n)
    (h : RegularPair n m d A B)
    (hR : R.Monic)
    (ha : A (angle d m) = R*P.comp (orbitLambda m d))
    (hb : B (angle d m) = R*T.comp (orbitLambda m d))
    (hu : PolySlope A (angle d m) U) (hv : PolySlope B (angle d m) V) :
    ∃ H : ℂ[X],
      C (deriv (δ m) (angle d m)) * X^(2*n) =
        Step61.Limit.prodForm (cosh (angle d m)) R.natDegree R * H +
          W (angle d m) (source m d P T U V) R ∧
      ∀ G : ℂ[X], G.degree < extent n R →
        ∃ F : ℂ[X], F.degree < ↑(2*P.natDegree) ∧
          euclidean (G-F.comp (orbitLambda m d)*R) ≤
            estimateCost n m d R P H (source m d P T U V) * euclidean (W (angle d m) G R) := by
  have hm' : 0 < m := by omega
  have hsize := (reduced_center h hm hd ha hb).size
  rw [natDegree_comp,(disc hm' d).degree] at hsize
  have he : R.natDegree + extent n R = 2*n := by unfold extent;omega
  have hr : R.natDegree ≤ extent n R := by unfold extent;omega
  have hn' : 0 < extent n R := by unfold extent;omega
  have hk : (extent n R-1)+1 = R.natDegree+(2*P.natDegree)*m := by
    rw [Nat.mul_assoc]
    omega
  let D := source m d P T U V
  have hD : D.natDegree ≤ extent n R := center_degrees hm hd h ha hb hu hv rfl he
  obtain ⟨H,hH⟩ := center_reduced hm hd h ha hb hu hv
  refine ⟨H,hH,?_⟩
  rw [←he] at hH
  have hh := quotient_degree hm hd hR rfl hD hH
  obtain ⟨r,hrr⟩ := expand hm' (disc hm' d).monic (disc hm' d).degree (le_refl R.natDegree)
  have hs (i : Fin m) : coeffSum (W (angle d m) D (X^i.val)) ≤ sourceBound m d D :=
    single_le_sum (f:=fun j : Fin m => coeffSum (W (angle d m) D (X^j.val)))
      (fun _ _ => coeffSum_nonneg _) (mem_univ i)
  have hl := separation hm hd hr rfl hrr hh hD hs (delta_deriv hm hd) hH
  intro G hG
  have hg : G.natDegree ≤ extent n R-1 := by
    by_cases hz : G = 0
    · simp [hz]
    have := (natDegree_lt_iff_degree_lt hz).mpr hG
    omega
  exact distance hm hd hk hR rfl hg hrr (sq_nonneg _) hl

end XXZ.Step65.Orbits.Annulus
