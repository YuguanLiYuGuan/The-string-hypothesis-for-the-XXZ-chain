import XXZ.FcSitesPermute
import XXZ.BetheGenericPairedPoints
import XXZ.BetheSectorSpectralPolynomial

/-! At nearby sites the characteristic spectrum depends only on the
entire site polynomial. No simplicity of the sites is needed. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Bethe

variable {L M : ℕ} {η : ℂ} {r : ℝ}

private theorem siteRoots (d : Fin L → ℂ) :
    (latticeSitePolynomial d).roots =
      Finset.univ.val.map (fun i => cosh (2*d i)) := by
  have h := roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun i => cosh (2*d i)))
  rw [Multiset.map_map] at h
  exact h

theorem sitePolynomial_matching {e d : Fin L → ℂ}
    (hs : latticeSitePolynomial e = latticeSitePolynomial d) :
    ∃ p : Equiv.Perm (Fin L), ∀ i, cosh (2*d (p i)) = cosh (2*e i) := by
  classical
  let f := fun i => cosh (2*e i)
  let g := fun i => cosh (2*d i)
  have h := congrArg roots hs
  rw [siteRoots,siteRoots] at h
  have he (z : ℂ) : Nonempty ({i // f i = z} ≃ {j // g j = z}) := by
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have hm := congrArg (Multiset.count z) h
    rw [Multiset.count_map,Multiset.count_map] at hm
    simpa only [f,g,eq_comm,Finset.card,Finset.filter_val] using hm
  let b := fun z => (he z).some
  exact ⟨Equiv.ofFiberEquiv b, Equiv.ofFiberEquiv_map b⟩

private theorem exp_sign (x y : ℂ) (h : cosh (2*x) = cosh (2*y)) :
    ∃ z k : ℂ, (z = x ∨ z = -x) ∧ k*k = 1 ∧ exp y = k*exp z := by
  have hc : siteAbscissa (exp x ^ 2) = siteAbscissa (exp y ^ 2) := by
    simpa only [siteAbscissa,cosh,exp_neg,two_mul,exp_add,pow_two] using h
  have hz : ∃ z, (z = x ∨ z = -x) ∧ exp z ^ 2 = exp y ^ 2 := by
    rcases (siteAbscissa_eq_iff (pow_ne_zero _ (exp_ne_zero _))
      (pow_ne_zero _ (exp_ne_zero _))).mp hc with eq|eq
    · exact ⟨x,.inl rfl,eq⟩
    exact ⟨-x,.inr rfl,by rw [exp_neg,inv_pow,inv_eq_of_mul_eq_one_right eq]⟩
  obtain ⟨z,hz,eq⟩ := hz
  exact ⟨z,exp y / exp z,hz,by rw [← pow_two,div_pow,eq,div_self (pow_ne_zero _ (exp_ne_zero _))],
    (div_mul_cancel₀ _ (exp_ne_zero _)).symm⟩

theorem near_site_spectrum (he : sinh η ≠ 0) (hr : SwapRadius L M η r) (u : ℂ)
    {e d : Fin L → ℂ} (hd : SmallSites r d) (hs : latticeSitePolynomial e = latticeSitePolynomial d) :
    spectrum ℂ (inhomogeneousSectorTransfer L M η e u) =
    spectrum ℂ (inhomogeneousSectorTransfer L M η d u) := by
  obtain ⟨p,hp⟩ := sitePolynomial_matching hs
  choose z k hk using (fun i => exp_sign (d (p i)) (e i) (hp i))
  exact (inhomogeneousSectorTransfer_spectrum_siteSign (M:=M) η u k
    (fun i => (hk i).2.1) (δ:=z) (δ':=e) (fun i => (hk i).2.2)).trans
    ((spectrum_sites_sign he hr u (d ∘ p) z (fun i => hd (p i))
      (fun i => (hk i).1)).trans (spectrum_permute_sites he hr u p d hd))

end XXZ.Bethe
