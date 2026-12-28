import XXZ.FcCandidate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Removal of the exceptional rapidity denominators by polynomial identity. -/
noncomputable section
open Complex Filter Polynomial
open scoped Topology
namespace XXZ.Step37.FcPairing
open FcWronskian Bethe
variable {n : ℕ} {η : ℝ} {θ : Fin (2*n) → ℂ} {x : Index n → ℂ} {v : Fin n → ℂ}

theorem paired_infinite {A : Fin n → ℂ} (hη : 0 < η)
    (h0 : TransferSpectralParameterRegular η A 0) :
    (crossingVariable η '' {u | TransferSpectralParameterRegular η A u}).Infinite := by
  have hh : ∀ᶠ u in 𝓝 (0:ℂ), TransferSpectralParameterRegular η A u := by
    refine (ContinuousAt.eventually_ne (x:=(0:ℂ)) (y:=0) (g:=fun u : ℂ => sinh (2*u+η)) (by fun_prop) h0.1).and ?_
    refine (ContinuousAt.eventually_ne (x:=(0:ℂ)) (y:=0) (g:=fun u : ℂ => cosh u) (by fun_prop) h0.2.1).and ?_
    refine (ContinuousAt.eventually_ne (x:=(0:ℂ)) (y:=0) (g:=fun u : ℂ => cosh (u+η)) (by fun_prop) h0.2.2.1).and ?_
    refine eventually_all.mpr fun i => ?_
    obtain ⟨a,b,c,d⟩ := h0.2.2.2 i
    exact (ContinuousAt.eventually_ne (x:=(0:ℂ)) (y:=0) (g:=fun u : ℂ => sinh (A i-u)) (by fun_prop) a).and
      ((ContinuousAt.eventually_ne (x:=(0:ℂ)) (y:=0) (g:=fun u : ℂ => sinh (A i+η+u)) (by fun_prop) b).and
      ((ContinuousAt.eventually_ne (x:=(0:ℂ)) (y:=0) (g:=fun u : ℂ => sinh (u+(A i+η))) (by fun_prop) c).and
      (ContinuousAt.eventually_ne (x:=(0:ℂ)) (y:=0) (g:=fun u : ℂ => sinh (u-A i)) (by fun_prop) d)))
  let S := {u : ℝ | 0 < 2*u+η ∧ TransferSpectralParameterRegular η A u}
  have hs : S ∈ 𝓝 (0:ℝ) := by
    have ht : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_ofReal.tendsto (0:ℝ))
    exact Filter.Eventually.and
      (ContinuousAt.eventually_lt continuousAt_const
        (show ContinuousAt (fun u : ℝ => 2*u+η) 0 by fun_prop) (by simpa using hη)) (ht hh)
  have hi : Set.InjOn (fun u : ℝ => crossingVariable η u) S := by
    intro a ha b hb he
    have hc (u : ℝ) : crossingVariable η u = (↑(Real.cosh (2*u+η)) : ℂ) := by
      simp [crossingVariable]
    change crossingVariable η a = crossingVariable η b at he
    rw [hc,hc] at he
    have := Real.cosh_strictMonoOn.injOn (show 2*a+η ∈ Set.Ici 0 from ha.1.le)
      (show 2*b+η ∈ Set.Ici 0 from hb.1.le) (ofReal_injective he)
    linarith
  apply ((infinite_of_mem_nhds _ hs).image hi).mono
  rintro z ⟨u,hu,rfl⟩
  exact ⟨_,hu.2,rfl⟩

theorem Regular.candidate_identity (h : Regular η θ x v) (hη : 0 < η)
    (h0 : TransferSpectralParameterRegular η (halfShift η v) 0)
    {p : ℂ[X]} (hp : ∀ u, TransferSpectralParameterRegular η (halfShift η v) u →
      p.eval (crossingVariable η u) =
        siteTransferEigenvalue (2*n) η (halfShift η v) (latticeSitePolynomial θ) u)
    (u : ℝ) (hu : 0 < u) : p.eval (crossingVariable η u) * betheDenominator n x η u =
      betheNumerator n x η u := by
  let Q' := Candidate.rapidityPolynomial η (halfShift η v)
  let a := (2*sinh (η:ℂ)^2)^(2*n)
  have ha : a ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero (pow_ne_zero _ h.eta))
  have pol : C a * (p * Q') = Candidate.numerator η θ (halfShift η v) := by
    apply eq_of_infinite_eval_eq
    apply (paired_infinite hη h0).mono
    rintro z ⟨t,ht,rfl⟩
    change (C a * (p * Q')).eval _ = _
    unfold Q'
    rw [eval_mul,eval_C,eval_mul,hp t ht,crossingVariable,Candidate.numerator_transfer _ _ _ _ ht]
    exact mul_div_cancel₀ _ ha
  have hz : sinh (2*(u:ℂ)+η) ≠ 0 := by
    simpa using ofReal_ne_zero.mpr
      (Real.sinh_pos_iff.mpr (add_pos (mul_pos (by norm_num : (0:ℝ)<2) hu) hη)).ne'
  have hr : Q'.eval (crossingVariable η u) = 2^n*betheDenominator n x η u := by
    unfold Q' crossingVariable
    rw [show 2*(u:ℂ)+η=2*((u:ℂ)+η/2) by ring,h.paired_root_value,betheDenominator]
  have h₁ := congrArg (eval (crossingVariable η u)) pol
  rw [eval_mul,eval_C,eval_mul,hr,crossingVariable,h.paired_numerator _ hz] at h₁
  apply mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero n (two_ne_zero : (2:ℂ)≠0)))
  unfold a crossingVariable
  unfold a at h₁
  rw [← h₁]
  ring

end XXZ.Step37.FcPairing
