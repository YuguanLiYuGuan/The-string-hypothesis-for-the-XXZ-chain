import StringsIX.FlipIXModel
import StringsIX.ThermoSector

/-! Equality of finite partition functions, probabilities, and expectations on
the whole chain and after projection onto a fixed particle number. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
variable {n m i j : ℕ}

open XXZ.StringsIX.Resonance.Model Bethe
variable {k : ℕ}

theorem reversed_count (x : Bits n) :
    numberDown (invertBits x) + numberDown x = n := by
  rw [numberDown,numberDown,← sum_add_distrib]
  have he (j : Fin n) :
      (if invertBits x j then 1 else 0) + (if x j then 1 else 0) = (1:ℕ) := by
    unfold invertBits
    cases x j <;> rfl
  simp only [he,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]

theorem reversal_sector (hm : m+k = n) :
    reversal n (sector n m) = sector n k := by
  ext x y
  rw [reversal_entry]
  by_cases h : x = y
  · subst y
    have hx := reversed_count x
    simp [sector,show numberDown (invertBits x) = m ↔ numberDown x = k by omega]
  have he : invertBits x ≠ invertBits y := (invert_involutive n).injective.ne h
  simp [sector,h,he]

theorem alternating_sector (n m : ℕ) :
    alternating n (sector n m) = sector n m := by
  ext x y
  rw [alternating_entry]
  by_cases h : x = y
  · subst y
    rw [mul_right_comm,sign_sq,one_mul]
  simp [sector,h]

def conditioned (m : ℕ) (K : Physical n) :=
  normalized (sector n m * NormedSpace.exp K * sector n m)

structure GibbsLaw (e : Physical n ≃ₐ[ℝ] Physical n) (m k : ℕ) (K T : Physical n) : Prop where
  exponent_eq : e K = T
  projector_eq : e (sector n m) = sector n k
  partition_eq : partition K = partition T
  state_eq : e (state K) = state T
  mass_eq : mass m K = mass k T
  sector_eq : sectorZ m K = sectorZ k T
  conditioned_eq : e (conditioned m K) = conditioned k T
  mean_eq : ∀ X, (state K * X).trace = (state T * e X).trace
  conditional_eq : ∀ X, (conditioned m K * X).trace = (conditioned k T * e X).trace

theorem transport (e : Physical n ≃ₐ[ℝ] Physical n) (K T : Physical n)
    (htrace : ∀ X, (e X).trace = X.trace)
    (hc : ∀ (c : ℂ) X, e (c • X) = c • e X)
    (hp : e (sector n m) = sector n k) (h : e K = T) : GibbsLaw e m k K T := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  have he : e (NormedSpace.exp K) = NormedSpace.exp T := by
    have ha : Continuous e := e.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    rw [NormedSpace.map_exp _ ha,h]
  have hnorm (X : Physical n) : e (normalized X) = normalized (e X) := by
    rw [normalized,normalized,hc,htrace]
  have hs : e (state K) = state T := by rw [state,state,hnorm,he]
  have hcond : e (conditioned m K) = conditioned k T := by
    rw [conditioned,conditioned,hnorm,map_mul,map_mul,he,hp]
  refine ⟨h,hp,?_,hs,?_,?_,hcond,?_,?_⟩
  · rw [partition,partition,← he,htrace]
  · rw [mass,mass,sector_star,sector_star,← htrace (sector n m * state K * sector n m),
      map_mul,map_mul,hp,hs]
  · rw [sectorZ,sectorZ,sector_star,sector_star,
      ← htrace (sector n m * NormedSpace.exp K * sector n m),map_mul,map_mul,hp,he]
  · intro X
    rw [← htrace (state K * X),map_mul,hs]
  · intro X
    rw [← htrace (conditioned m K * X),map_mul,hcond]

variable (b z Δ gL gR φ : ℝ) (periodic : Bool)

theorem reversal_law (hm : m+k = n) :
    GibbsLaw (reversal n) m k (exponent b z Δ gL gR φ periodic n)
      (exponent b (-z) Δ (-gL) (-gR) (-φ) periodic n) :=
  transport _ _ _ reversal_trace reversal_complex (reversal_sector hm)
    (reversal_exponent _ _ _ _ _ _ _ _)

theorem alternating_law (n m : ℕ) :
    GibbsLaw (alternating n) m m (exponent b z Δ gL gR φ periodic n)
      (exponent (-b) z (-Δ) (-gL) (-gR) (φ + Real.pi * n) periodic n) :=
  transport _ _ _ alternating_trace alternating_complex (alternating_sector n m)
    (alternating_exponent _ _ _ _ _ _ _ _)

#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reversed_count
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reversal_sector
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_sector
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.transport
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reversal_law
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_law
end XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX
end
