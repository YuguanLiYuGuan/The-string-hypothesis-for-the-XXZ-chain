import XXZ.FcJet

/-! Directional identities suffice for the local inverse theorem.
The d-th order coefficient of the right hand side is -eᵢ. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [DecidableEq κ]

def fcValues (P : κ → FcExpr κ) (x : κ → ℂ) (j : κ) := (P j).eval x

set_option maxHeartbeats 900000 in
theorem fc_jet_direction (P : κ → FcExpr κ) (A : ℂ → κ → Matrix ι ι ℂ)
    (i : κ) (d : ℕ) (ζ : ℂ) (U : ℂ → Matrix ι ι ℂ)
    (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) (ha : AnalyticAt ℂ U 0) (hu : U 0 = 1)
    (hA : ∀ j, AnalyticAt ℂ (fun t => A t j) 0)
    (hc : ∀ᶠ t : ℂ in 𝓝 0, ∀ j, A (ζ*t) j * U t = U t * A t j)
    (he : ∀ᶠ t : ℂ in 𝓝 0, ∀ j, (P j).matrix (A t) = (Pi.single i (-(t^d)) : κ → ℂ) j • (1:Matrix ι ι ℂ))
    (b : κ → ℂ) (l r : ι → ℂ) (hlr : l ⬝ᵥ r = 1)
    (hl : ∀ j, l ᵥ* A 0 j = b j • l) (hr : ∀ j, A 0 j *ᵥ r = b j • r) :
    HasStrictFDerivAt (fcValues P) (fderiv ℂ (fcValues P) b) b ∧
      ∃ w, fderiv ℂ (fcValues P) b w = Pi.single i (-1) := by
  obtain ⟨G,H,hG,hg,hH,hf⟩ := Cyclic.frame hζ ha hu d hd le_rfl
  choose B hB using fun j => Cyclic.descend hd hζ ha hu hG hg hH hf (hA j)
    (hc.mono fun _ ht => ht j)
  choose D X hD hX heX hcX using fun j => (P j).coefficient hA
    (fun k => hB k) hl hr
  have hF : HasStrictFDerivAt (fcValues P) (ContinuousLinearMap.pi D) b :=
    hasStrictFDerivAt_pi.mpr hD
  rw [hF.hasFDerivAt.fderiv]
  refine ⟨hF,fun j => l ⬝ᵥ ((B j 0) *ᵥ r),?_⟩
  funext j
  rw [ContinuousLinearMap.pi_apply,← hcX]
  have hz : (P j).matrix (A 0) = 0 := by
    rw [he.self_of_nhds j]
    simp [zero_pow hd.ne']
  have hX0 : X j 0 = ((Pi.single i (-1:ℂ) : κ → ℂ) j) • G 0 := by
    have hy : ContinuousAt (fun t => (Pi.single i (-1:ℂ) : κ → ℂ) j • G t) 0 :=
      hG.continuousAt.const_smul ((Pi.single i (-1:ℂ) : κ → ℂ) j)
    apply tendsto_nhds_unique_of_eventuallyEq
      ((hX j).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (hy.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
    change t ≠ (0:ℂ) at ht'
    apply smul_right_injective _ (pow_ne_zero d ht')
    change t^d • X j t = t^d • ((Pi.single i (-1:ℂ) : κ → ℂ) j • G t)
    rw [← heX, hz, mul_zero, sub_zero, ht j, smul_mul_assoc, one_mul, ← mul_smul]
    by_cases hj : j = i <;> simp [hj]
  rw [hX0,hg,smul_mulVec,one_mulVec,dotProduct_smul,hlr,smul_eq_mul,mul_one]

end XXZ.Step37
