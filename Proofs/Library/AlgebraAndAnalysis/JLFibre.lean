import XXZ.Paper93BJLInverse
import XXZ.Paper93BJDiff
import XXZ.Paper93BIBall

/-!
The continuation and exhaustion argument at the end of Appendix A,
alg_bounds.tex, lines 656–665.  All inverse branches are constructed on
the same ball.  When two lifts agree, their centres are at distance at
most r/2, so injectivity on the ball of radius r forces the centres to agree.
Freeness then rules out any additional points of the perturbed fibre.
-/

noncomputable section
open Polynomial Metric
namespace XXZ.Paper93B.Centre

open Step61 Step61.Orbit Step61.Chart Step61.Auxiliary Step61.Nearby
open Step65.Orbits.Annulus

variable {k : ℕ} {F : ℂ[X]} {r B : ℝ}

set_option maxHeartbeats 1300000

/-- Continue the entire fibre on a common ball in the coefficient sup norm.
The hypothesis on coprimality is only needed on balls around the initial points. -/
theorem auxiliary_inverse_branches
    (e : Fin k.centralBinom ≃ auxiliaryFibre k F)
    (hr : 0 < r) (hB : 1 ≤ B)
    (hsmall : (2 * ((k : ℝ) + 1)) ^ 5 * r ≤ 1 / (4 * B))
    (hx : ∀ x : auxiliaryFibre k F, Function.Bijective (fderiv ℂ (auxiliaryMap k) x.val))
    (hl : ∀ x : auxiliaryFibre k F, ∀ v, ‖v‖ ≤ B * ‖fderiv ℂ (auxiliaryMap k) x.val v‖)
    (hc : ∀ x : auxiliaryFibre k F, ∀ y : Values k 0, ‖y - x.val‖ ≤ r / 4 →
      IsCoprime (first y) (second ordinary y)) :
    ∃ g : Fin k.centralBinom → Values k 0 → Values k 0,
      (∀ i, g i (coefficients k F) = (e i).val) ∧
      ∀ z, ‖z - coefficients k F‖ ≤ r / (16 * B) →
        Function.Injective (fun i => g i z) ∧
        ∀ i, auxiliaryMap k (g i z) = z ∧
          Function.Bijective (fderiv ℂ (auxiliaryMap k) (g i z)) ∧
          IsCoprime (first (g i z)) (second ordinary (g i z)) ∧
          AnalyticAt ℂ (g i) z := by
  have hi (i) : auxiliaryMap k (e i).val = coefficients k F := funext (e i).property.2
  have hb (i) := JL.inverse_branch centre_analytic hr hB (hx (e i)) (hl (e i))
    (fun y hy v => (auxiliary_derivative_bound (e i).val y v).trans
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hy (by positivity)).trans hsmall) (norm_nonneg v)))
  have hg (i) := (hb i).2
  choose g hg₀ hg₁ using hg
  refine ⟨g, fun i => by rw [← hi i]; exact hg₀ i, ?_⟩
  intro z hz
  have hz' (i) : ‖z - auxiliaryMap k (e i).val‖ ≤ r / (16 * B) := by rwa [hi]
  have hd (i) : dist (g i z) (e i).val ≤ r / 4 := by
    rw [dist_eq_norm]
    exact (hg₁ i z (hz' i)).1
  constructor
  · intro i j hij
    change g i z = g j z at hij
    have hj : (e j).val ∈ closedBall (e i).val r := by
      apply mem_closedBall.mpr
      apply (dist_triangle _ (g i z) _).trans
      have ht := hd j
      rw [← hij, dist_comm] at ht
      linarith [hd i]
    apply e.injective
    apply Subtype.ext
    exact (hb i).1 (mem_closedBall_self hr.le) hj ((hi i).trans (hi j).symm)
  · intro i
    obtain ⟨hy, he, hd', ha⟩ := hg₁ i z (hz' i)
    exact ⟨he, hd', hc (e i) _ hy, ha⟩

/-- The Euclidean coefficient ball from Proposition 3.7.  The chain-dependent
inverse and coprimality bounds remain explicit inputs. -/
theorem quantitative_fibre_ball
    (hf : F.IsMonicOfDegree (2*k))
    (he : Nonempty (Fin k.centralBinom ≃ auxiliaryFibre k F))
    (hr : 0 < r) (hB : 1 ≤ B)
    (hsmall : (2 * ((k : ℝ) + 1)) ^ 5 * r ≤ 1 / (4 * B))
    (hx : ∀ x : auxiliaryFibre k F, Function.Bijective (fderiv ℂ (auxiliaryMap k) x.val))
    (hl : ∀ x : auxiliaryFibre k F, ∀ v, ‖v‖ ≤ B * ‖fderiv ℂ (auxiliaryMap k) x.val v‖)
    (hc : ∀ x : auxiliaryFibre k F, ∀ y : Values k 0, ‖y - x.val‖ ≤ r / 4 →
      IsCoprime (first y) (second ordinary y)) :
    FibreBall k F (r / (16 * B)) := by
  obtain ⟨e⟩ := he
  obtain ⟨g, _, hg⟩ := auxiliary_inverse_branches e hr hB hsmall hx hl hc
  intro u hu hu'
  have hm : (F-u).IsMonicOfDegree (2*k) := by
    by_cases he : u = 0
    · simpa [he] using hf
    exact hf.sub ((natDegree_lt_iff_degree_lt he).mpr hu)
  let z := coefficients k (F-u)
  have hpos : 0 < B := by linarith
  have hs : ‖z - coefficients k F‖ < r / (16 * B) := by
    rw [← dist_eq_norm]
    apply (dist_pi_lt_iff (by positivity)).mpr
    intro i
    have hi : eqIndex i < 2*k := (finSumFinEquiv i).isLt.trans_le (by omega)
    simp only [z, coefficients, Limit.segment, hi, ↓reduceDIte, Dimension.low,
      dist_eq_norm, coeff_sub, sub_sub_cancel_left, norm_neg]
    exact (coeff_euclidean _ _).trans_lt hu'
  obtain ⟨hi, hh⟩ := hg z hs.le
  have hp (i) : centerPolynomial (g i z) = F-u :=
    fibre_equation hm ⟨g i z, Nat.zero_le _, congrFun (hh i).1⟩
  obtain ⟨a, ha⟩ := CT.all_points (fun i => g i z) hi hp
  refine ⟨⟨a⟩, ?_⟩
  intro y
  obtain ⟨i, rfl⟩ := a.surjective y
  rw [ha]
  exact ⟨(hh i).2.1, (hh i).2.2.1⟩

end XXZ.Paper93B.Centre
