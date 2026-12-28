import XXZ.FcPairedPencil
import XXZ.FcPairedRegular
import XXZ.BetheCommonPolynomial
import XXZ.BetheTransferPolynomial
import XXZ.FcReadFull

/-! Unconditional joint spectrum input via the paired-site pencil. -/
noncomputable section
open Complex Filter Matrix Polynomial
open scoped Topology
namespace XXZ.Step37
open Step33 Bethe FcWronskian FcPairing

theorem paired_physical (n : ℕ) {η : ℝ} (hη : 0 < η) : FcPhysical n η := by
  classical
  have he : sinh (η:ℂ) ≠ 0 := by
    rw [← ofReal_sinh,ofReal_ne_zero]
    exact (Real.sinh_pos_iff.mpr hη).ne'
  have hd : 1 < ‖cosh (η:ℂ)‖ := by
    rw [← ofReal_cosh,norm_real,Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)]
    exact Real.one_lt_cosh.mpr hη.ne'
  obtain ⟨b,hb,hc⟩ := generic_separation n hη
  obtain ⟨r,hr,hs⟩ := exists_swapRadius (2*n) n he
  have hm : ∀ᶠ θ in 𝓝 (0: Fin (2*n) → ℂ), SmallSites r θ := by
    refine eventually_all.mpr fun i => ?_
    exact (continuous_apply i).continuousAt.norm.eventually_lt continuousAt_const (by simpa using hr)
  refine ⟨b,hb,?_⟩
  filter_upwards [hm] with θ ht x hx hbx
  obtain ⟨v,h,sep⟩ := hc x hbx θ hx
  let A := halfShift η v
  have h0 := (paired_geometry_of_separated η A hd sep).2.2.2
  obtain ⟨p,_,hp⟩ := h.paired_candidate
  obtain ⟨T,hT,ht'⟩ := TransferPolynomial.sectorTransfer_polynomial (2*n) n he θ
  have heq (u : ℂ) : T.map (evalRingHom (crossingVariable η u)) =
      inhomogeneousSectorTransfer (2*n) n η θ u := Matrix.ext (ht' u)
  have com : ∀ y ∈ crossingVariable η '' {u | TransferSpectralParameterRegular η A u},
      ∀ z ∈ crossingVariable η '' {u | TransferSpectralParameterRegular η A u},
      Commute (T.map (evalRingHom y)) (T.map (evalRingHom z)) := by
    rintro _ ⟨u,_,rfl⟩ _ ⟨w,_,rfl⟩
    rw [heq,heq]
    exact inhomogeneousSectorTransfer_commute _ _ _ he _ _ _
  have spec : ∀ z ∈ crossingVariable η '' {u | TransferSpectralParameterRegular η A u},
      p.eval z ∈ spectrum ℂ (T.map (evalRingHom z)) := by
    rintro _ ⟨u,hu,rfl⟩
    rw [heq,crossingVariable,hp u hu]
    exact h.paired_spectrum hd sep hs ht u hu
  obtain ⟨ψ,hψ,hψ'⟩ := common_vector_of_polynomial_spectrum (2*n) T p hT
    (paired_infinite hη h0) com spec
  refine ⟨fun u => p.eval (crossingVariable η u.val),
    fun u => h.candidate_identity hη h0 hp u.val u.property,ψ,hψ,fun u => ?_⟩
  rw [← heq]
  exact hψ' _

theorem fullRank_all (n : ℕ) : FullRank n :=
  fullRank_of_physical (by norm_num : (0:ℝ) < 1) (paired_physical n (by norm_num))

end XXZ.Step37
