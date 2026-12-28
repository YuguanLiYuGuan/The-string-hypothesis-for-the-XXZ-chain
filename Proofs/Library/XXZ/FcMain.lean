import XXZ.FcWeights
import XXZ.FcInterpolation
import XXZ.Step37Main

/-! FC1 for the transfer coefficients of the zero-field open chain.
The two spectral variables are independent, with a common anisotropy. -/
noncomputable section
open Polynomial
namespace XXZ.Step37

theorem coeffCommute_all (n : ℕ) : CoeffCommute n := by
  intro i j
  apply fc_x_commute _ _ fc_infinite_x
  rintro _ ⟨η,hη,rfl⟩
  let φ := eval₂RingHom (algebraMap ℚ ℝ) (2 * Real.cosh η)
  let A := (transferPoly n).map (Polynomial.map φ)
  have he (t : ℝ) : A.map (evalRingHom t) =
      (transferPoly n).map (tr_ev (2 * Real.cosh η) t) := by
    ext a b
    simp only [A, Matrix.map_apply, coe_evalRingHom, eval_map, tr_ev_apply, φ]
  have hc (k : ℕ) : A.map (fun p => p.coeff k) = (transferCoeff n k).map φ := by
    apply Matrix.ext
    intro a b
    simp only [A, Matrix.map_apply, transferCoeff, coeff_map]
  change Commute ((transferCoeff n i).map φ) ((transferCoeff n j).map φ)
  rw [← hc i, ← hc j]
  apply fc_coefficients _ (fc_infinite_t hη)
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  rw [he, he]
  exact evaluated_commute n η u v hη hu hv

theorem degree_lower_fc2 (n : ℕ) (hn : 2 ≤ n) (h₂ : FullRank n) :
    2 * Nat.centralBinom (n - 2) * (n ^ 2 + 6 * n - 12) ≤ M n :=
  degree_lower n hn (coeffCommute_all n) h₂

theorem degree_lower_thirty_two_fc2 (n : ℕ) (hn : 2 ≤ n) (h₂ : FullRank n) :
    (2*n).choose n * (2*n) ^ 2 ≤ 32 * M n :=
  degree_lower_thirty_two n hn (coeffCommute_all n) h₂

end XXZ.Step37
