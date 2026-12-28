import XXZ.FcLift
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Generic nonsingularity of a finite polynomial map in characteristic
zero, for the degree argument of finite.tex. A kernel vector of the
formal Jacobian gives a derivation annihilating the output coordinates.
Algebraicity over the output ring forces the derivation to vanish. -/

noncomputable section
open Matrix
namespace XXZ.Step37.WeightedMap

section
open Polynomial

/-- A nonzero value of D at x would let us differentiate an algebraic
relation for x repeatedly, ending with a nonzero constant relation. -/
private theorem derivation_zero {S A : Type*} [CommRing S] [IsDomain S] [CharZero S]
    [CommRing A] [IsDomain A] [Algebra S A] [FaithfulSMul S A]
    (D : Derivation S A A) (x : A) (hx : IsAlgebraic S x) : D x = 0 := by
  obtain ⟨p,hp,he⟩ := hx
  by_contra hne
  have ha (m : ℕ) (q : S[X]) (hq : q.natDegree = m) (hq0 : q ≠ 0)
      (heq : aeval x q = 0) : False := by
    induction m using Nat.strong_induction_on generalizing q with
    | ind m ih =>
      by_cases hm : q.natDegree = 0
      · have hc := eq_C_of_natDegree_eq_zero hm
        rw [hc, aeval_C] at heq
        have hz := (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective S A)).mp heq
        exact hq0 (hc.trans (by rw [hz, map_zero]))
      have hd := D.map_aeval q x
      rw [heq, map_zero, smul_eq_mul] at hd
      exact ih _ ((natDegree_derivative_lt hm).trans_eq hq) q.derivative rfl
        (derivative_ne_zero.mpr hm) ((mul_eq_zero.mp hd.symm).resolve_right hne)
  exact ha _ p rfl hp he

end

/-- A derivation killing the generators of a finite extension of
subalgebras vanishes on the entire extension in characteristic zero. -/
private theorem kills_generators {B ι : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B]
    [CharZero B] (g : ι → B) [Module.Finite (Algebra.adjoin ℂ (Set.range g)) B]
    (D : Derivation ℂ B B) (hg : ∀ i, D (g i) = 0) (x : B) : D x = 0 := by
  let S := Algebra.adjoin ℂ (Set.range g)
  have he : Set.EqOn D (0 : Derivation ℂ B B) (Set.range g) := by
    rintro _ ⟨i,rfl⟩
    exact hg i
  have hs (s : S) : D (algebraMap S B s) = 0 := Derivation.eqOn_adjoin he s.property
  let E : Derivation S B B := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro s a
      change D (s • a) = s • D a
      rw [Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hs,
        smul_zero, add_zero, smul_eq_mul]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  have : Algebra.IsIntegral S B := Algebra.IsIntegral.of_finite _ _
  exact derivation_zero E x (Algebra.IsIntegral.isIntegral (R := S) x).isAlgebraic

open MvPolynomial

variable {σ : Type} [Fintype σ]
local notation "A" => MvPolynomial σ ℂ

def direction (v : σ → A) : Derivation ℂ (A) (A) :=
  ∑ j, v j • pderiv j

theorem direction_apply (v : σ → A) (p : A) :
    direction v p = ∑ j, pderiv j p * v j := by
  change (direction v : (A) →ₗ[ℂ] (A)) p = _
  rw [direction, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  simp only [Derivation.coe_smul_linearMap, LinearMap.smul_apply,
    Derivation.coeFn_coe, smul_eq_mul, mul_comm]

theorem direction_X (v : σ → A) (i : σ) : direction v (X i) = v i := by
  classical
  rw [direction_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [pderiv_X_self, one_mul]
  · intro j _ hji
    rw [pderiv_X_of_ne hji.symm, zero_mul]

/-- The rows are the output indices and the columns the input indices. -/
def jacobian (f : σ → MvPolynomial σ ℂ) : Matrix σ σ (MvPolynomial σ ℂ) :=
  fun (i j : σ) => MvPolynomial.pderiv j (f i)

theorem jacobian_det_ne (f : σ → MvPolynomial σ ℂ) [DecidableEq σ] [Module.Finite (ring f) (A)] :
    (jacobian f).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hD (i : σ) : direction v (f i) = 0 := by
    rw [direction_apply]
    exact congrFun he i
  apply hv
  funext i
  rw [← direction_X v i]
  exact kills_generators f (direction v) hD (X i)

end XXZ.Step37.WeightedMap
