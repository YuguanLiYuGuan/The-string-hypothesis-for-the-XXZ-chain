import XXZ.FcJetInverse
import XXZ.FcShiftLimit
import XXZ.FcReadCurve

/-! Homogeneous specialization without a global analytic descent
construction. Different curves are used for different coefficients. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37
open Step33 FcWronskian

variable {n : ℕ} {η : ℝ}

set_option maxHeartbeats 650000 in
theorem fcRead_local (hη : 0 < η) (p : FcRead n)
    (hp : closure {θ | fcReadGood n η p θ} ∈ 𝓝 0)
    (r : Word n → ℂ) (b : Index n → ℂ) (hr : r ≠ 0)
    (he : ∀ j, fcRead n η p 0 j *ᵥ r = b j • r) :
    ∃ U ∈ 𝓝 b, Set.InjOn (mapCoeff n (Complex.cosh η)) U := by
  let P := expressions n (Complex.cosh η)
  have hf : mapCoeff n (Complex.cosh η) = fcValues P :=
    funext fun x => funext (mapCoeff_eq n _ x)
  rw [hf]
  obtain ⟨l,h0,hl⟩ := fc_common_left n (2 * Real.cosh η) (fcRead n η p 0)
    (fcRead_mem hη p) r b hr he
  apply fc_inverse_directions
  intro i
  obtain ⟨d,ζ,θ,U,hd,hζ,ha,hz,hc,hU,hU0,hcy⟩ := fcRead_cycle hη p i
  refine fc_jet_direction P (fun t => fcRead n η p (θ t)) i d ζ U hd hζ hU hU0
    (fcRead_analytic n η p ha) hcy ?_ b l r h0 (by simpa only [hz] using hl) (by simpa only [hz] using he)
  have ht : Tendsto θ (𝓝 0) (𝓝 0) := by simpa only [hz] using ha.continuousAt.tendsto
  filter_upwards [ht hp] with t ht'
  intro j
  simpa only [hc] using fcRead_identity p (θ t) ht' j

set_option maxHeartbeats 850000 in
/-- The only spectral input is now the common transfer action and
its scalar identity at regular, inhomogeneous sites. -/
theorem specialized_rank_of_physical (hη : 0 < η) (h : FcPhysical n η) :
    (2*n).choose n ≤ Module.finrank ℂ (fcAlgebra n ((2 * Real.cosh η : ℝ) : ℂ)) := by
  classical
  obtain ⟨p,hp⟩ := fc_recover_at_sites hη h
  obtain ⟨c,hc,ht⟩ := mem_closure_iff_seq_limit.mp (mem_of_mem_nhds hp)
  choose v w hv hw hf he using (show ∀ m, ∃ (v : Word n → Word n → ℂ) (w : Word n → Index n → ℂ),
      (∀ i, v i ≠ 0) ∧ Function.Injective w ∧
      (∀ i, mapCoeff n (Complex.cosh η) (w i) = fcSiteCoordinates n (c m)) ∧
      ∀ i j, fcRead n η p (c m) j *ᵥ v i = w i j • v i from hc)
  let v' := fun m i => ‖v m i‖⁻¹ • v m i
  have hv' (m i) : ‖v' m i‖ = 1 := by
    unfold v'
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv m i))]
  have he' (m i j) : fcRead n η p (c m) j *ᵥ v' m i = w m i j • v' m i := by
    unfold v'
    rw [mulVec_smul,he,smul_comm]
  obtain ⟨r,bb,hr,hb,hjoint⟩ := fc_specialize_shifts
    (mapCoeff n (Complex.cosh η)) (fcRead n η p) 0 c v' w
    (fun j => (fcRead_continuous n η p j).continuousAt)
    ht hv' he' hw (fun m i j => (hf m i).trans (hf m j).symm) (fcRead_local hη p hp)
  rw [← sector_card]
  exact fc_card_le _ (fcRead n η p 0) (fcRead_mem hη p) r bb hr hb hjoint

theorem fullRank_of_physical (hη : 0 < η) (h : FcPhysical n η) : FullRank n :=
  le_antisymm (joint_finrank_le n)
    ((specialized_rank_of_physical hη h).trans (fc_specialization_le n _))

end XXZ.Step37
