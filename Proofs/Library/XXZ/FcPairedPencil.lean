import XXZ.FcCandidate
import XXZ.BethePairedPhysicalBranch
import XXZ.BetheAnalyticSitePencil
import XXZ.FcPencilTarget
import XXZ.FcSitesSpectrum

/-! From ordered regular roots of (F) to an eigenvalue for the given
inhomogeneities. Paired-site argument adapted from this project's
lean/XXZ/HalfFillingExteriorEP.lean, first theorem. -/
noncomputable section
open Complex Polynomial Function XXZ.BetheFusion.FusedVector
namespace XXZ.Step37.FcPairing
open FcWronskian Bethe

variable {n : ℕ} {η q : ℂ} {θ : Fin (2*n) → ℂ}
  {x : Index n → ℂ} {v : Fin n → ℂ} {r : ℝ}

private theorem inj_of_sep {a : Fin n → ℂ} (nq : q≠0) (n1 : ‖q‖≠1)
    (na : ∀ i, a i≠0) (sep : SeparatedRapidities (shiftedForbiddenPowers q 8) a) :
    Injective (siteNodes q a) := by
  have hs := separated_shifted_abscissae nq n1 na sep
  rintro (i|i) (j|j) h
  · simpa using ((hs i j 0 0 (by norm_num) (by norm_num)).mp (by simpa [siteNodes] using h))
  · have e := (hs i j 0 2 (by norm_num) (by norm_num)).mp (by norm_num [siteNodes] at h ⊢; exact h)
    norm_num at e
  · have e := (hs i j 2 0 (by norm_num) (by norm_num)).mp (by norm_num [siteNodes] at h ⊢; exact h)
    norm_num at e
  simpa using ((hs i j 2 2 (by norm_num) (by norm_num)).mp (by norm_num [siteNodes] at h ⊢; exact h))

theorem Regular.paired_avoid (h : Regular η θ x v) (i : Fin n ⊕ Fin n) :
    (latticeSitePolynomial θ).eval (siteNodes (exp η)
      (fun i => exp (2*halfShift η v i)) i) ≠ 0 := by
  rw [← nodes_eq_siteNodes (η:=η) (t:=halfShift η v) rfl (fun _ => rfl)]
  cases i with
  | inl j =>
    change (latticeSitePolynomial θ).eval (cosh (2*halfShift η v j)) ≠ 0
    rw [h.paired_site_value,halfShift,sub_eq_add_neg,← neg_div]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (h.site_ne (.inr rfl) j)
  | inr j =>
    change (latticeSitePolynomial θ).eval (cosh (2*(halfShift η v j + η))) ≠ 0
    rw [h.paired_site_value,show halfShift η v j + η = v j + η/2 by unfold halfShift; ring]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (h.site_ne (.inl rfl) j)

theorem Regular.paired_spectrum (h : Regular η θ x v) (hd : 1 < ‖cosh η‖)
    (sep : SeparatedRapidities (shiftedForbiddenPowers (exp η) 8)
      (fun i => exp (2*halfShift η v i)))
    (hr : SwapRadius (2*n) n η r) (ht : SmallSites r θ)
    (u : ℂ) (ru : TransferSpectralParameterRegular η (halfShift η v) u) :
    siteTransferEigenvalue (2*n) η (halfShift η v) (latticeSitePolynomial θ) u ∈
      spectrum ℂ (inhomogeneousSectorTransfer (2*n) n η θ u) := by
  let A := halfShift η v
  let d := pairShifts (siteOrder n) η A
  have inj := inj_of_sep (exp_ne_zero _) (norm_exp_ne_one_of_one_lt_cosh hd)
    (fun _ => exp_ne_zero _) sep
  obtain ⟨sample,centers,simple,r0⟩ := paired_geometry_of_separated η A hd sep
  have he := h.eta
  obtain ⟨δ,conv,pencil,regular⟩ :=
    exists_regular_paired_site_shifts η A θ inj h.paired_avoid simple
  obtain ⟨Q,qd,qe⟩ := h.paired_candidate
  obtain ⟨w,wn,hw⟩ := singletPolynomial_physical he A
  have hf : (physicalSitePencilParameters (L:=2*n) η u A
      (latticeSitePolynomial d) (latticeSitePolynomial θ)).Infinite := by
    apply infinite_physical_pencil_of_paired_polynomials he A u ru r0 d (latticeSitePolynomial θ)
      (singletPolynomial η A) Q (fun j => ((siteOrder n).symm j).2)
      (singletPolynomial_degree η A) qd (singletPolynomial_candidate he A) qe w wn hw sample
      (fun j => pairedEdge_fused_zero η A j) _ δ conv pencil regular
    intro j
    change (singletPolynomial η A).eval (crossingVariable η (-pairedEdge d j))≠0
    rw [pairedEdge_fused_center]
    exact singlet_center_ne_zero he A _ (centers _)
  obtain ⟨e,hb,hg⟩ := physical_pencil_target hf
  rwa [near_site_spectrum h.eta hr u ht hb] at hg

end XXZ.Step37.FcPairing
