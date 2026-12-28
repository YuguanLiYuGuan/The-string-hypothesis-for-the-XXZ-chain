import GermRoot
import StringsIX.VarIXBulk

/-! Adapted from the pinned S8 source StringsIX/CompactIXProject.lean.
Spectral separation under a perturbation of one transfer operator.
A single strict power estimate for T-P is open in the operator norm.
The nearby projection is constructed from the same left and right
vectors at the centre and the inverse in the scalar equation. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 620000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Transfer E}

variable {t : ℂ} {A R : (E →L[ℂ] E)}

theorem Gap.germ_spectrum_near [CompleteSpace E] [Nontrivial E] (h : Gap F) :
    ∀ᶠ A in 𝓝 (F.T-F.P), ∀ z ∈ spectrum ℂ A, ‖z‖ < 1 := by
  let f : C(Unit,(E →L[ℂ] E)) := ⟨fun _ => F.T-F.P,continuous_const⟩
  obtain ⟨M,γ,_,hg,hp⟩ := uniform_power f fun _ => h.spectrum_lt
  obtain ⟨n,hn⟩ := ((exp_decay M hg).eventually (gt_mem_nhds zero_lt_one)).exists
  have he : ‖(F.T-F.P)^n‖ < 1 := (hp () n).trans_lt hn
  have hc : ContinuousAt (fun A : (E →L[ℂ] E) => ‖A^n‖) (F.T-F.P) :=
    (continuousAt_id.pow n).norm
  filter_upwards [hc.eventually (gt_mem_nhds he)] with A hA z hz
  by_contra! hu
  have hb := spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow A n hz)
  rw [norm_pow] at hb
  exact (not_le.mpr hA) ((one_le_pow₀ hu).trans hb)

namespace Perron

def germProjection (h : Perron F) (R : (E →L[ℂ] E)) : (E →L[ℂ] E) :=
  (h.u (R (R h.v)))⁻¹ • (R * F.P * R)

theorem germProjection_apply (h : Perron F) (R : (E →L[ℂ] E)) (x : E) :
    h.germProjection R x = ((h.u (R (R h.v)))⁻¹ * h.u (R x)) • R h.v := by
  rw [germProjection,_root_.smul_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    h.projection,map_smul,smul_smul]

theorem germModified_center [CompleteSpace E] (h : Perron F) :
    let R := germModifiedInv F F.T 1
    R h.v = h.v ∧ (∀ x, h.u (R x) = h.u x) ∧ h.u (R (R h.v)) = 1 ∧
      h.germProjection R = F.P := by
  let R := germModifiedInv F F.T 1
  have hi : IsUnit (germModified F F.T 1) := by simpa [germModified] using projection_unit h.gap
  have hv : R h.v = h.v := by
    have e := germModified_cancel' hi h.v
    rw [germModified_apply,one_smul,h.right,sub_self,zero_add,h.projection,h.normalized,
      one_smul] at e
    exact e
  have hu (x : E) : h.u (R x) = h.u x := by
    have e := congrArg h.u (germModified_cancel hi x)
    rw [germModified_apply,one_smul,h.projection,map_add,map_sub,h.left,sub_self,
      zero_add,map_smul,h.normalized,smul_eq_mul,mul_one] at e
    exact e
  have ha : h.u (R (R h.v)) = 1 := by rw [hv,hv,h.normalized]
  refine ⟨hv,hu,ha,?_⟩
  change h.germProjection R = F.P
  ext x
  rw [h.germProjection_apply,ha,inv_one,one_mul,hu,hv,h.projection]

theorem germ_vectors (h : Perron F) (hi : IsUnit (germModified F A t)) (ht : t ≠ 0)
    (he : h.germEquation (A,t) = 1) :
    let R := germModifiedInv F A t
    (t⁻¹ • A) (R h.v) = R h.v ∧ ∀ x, h.u (R ((t⁻¹ • A) x)) = h.u (R x) := by
  let R := germModifiedInv F A t
  have hu : h.u (R h.v) = 1 := h.germ_normalized hi ht he
  change (t⁻¹ • A) (R h.v) = R h.v ∧ ∀ x, h.u (R ((t⁻¹ • A) x)) = h.u (R x)
  constructor
  · have h1 : germModified F A t (R h.v) = h.v := germModified_cancel hi _
    rw [germModified_apply,h.projection,hu,one_smul,add_eq_right,sub_eq_zero] at h1
    rw [_root_.smul_apply,←h1,inv_smul_smul₀ ht]
  intro x
  have e : h.u (R (germModified F A t x)) = h.u x := congrArg h.u (germModified_cancel' hi x)
  rw [germModified_apply,h.projection,map_add,map_add,map_sub,map_sub,map_smul,map_smul,
    map_smul,map_smul,hu,smul_eq_mul,smul_eq_mul,mul_one,add_eq_right,sub_eq_zero] at e
  rw [_root_.smul_apply,map_smul,map_smul,←e,smul_eq_mul,inv_mul_cancel_left₀ ht]

theorem germ_gap (h : Perron F) (hi : IsUnit (germModified F A t)) (ht : t ≠ 0)
    (he : h.germEquation (A,t) = 1)
    (hd : h.u (germModifiedInv F A t (germModifiedInv F A t h.v)) ≠ 0)
    (ha : F.left (h.germProjection (germModifiedInv F A t) F.right) ≠ 0)
    (hs : ∀ z ∈ spectrum ℂ (t⁻¹ • A - h.germProjection (germModifiedInv F A t)), ‖z‖ < 1) :
    Gap {F with T := t⁻¹ • A, P := h.germProjection (germModifiedInv F A t)} := by
  let R := germModifiedInv F A t
  obtain ⟨hv,hu⟩ := h.germ_vectors hi ht he
  refine ⟨⟨R h.v,(h.u (R (R h.v)))⁻¹ • (h.u.comp R),h.germProjection_apply R⟩,
    ?_,?_,?_,ha,hs⟩
  · change h.germProjection R * h.germProjection R = h.germProjection R
    have hp : h.germProjection R (R h.v) = R h.v := by
      rw [h.germProjection_apply,inv_mul_cancel₀ hd,one_smul]
    ext x
    rw [mul_apply_eq_comp,h.germProjection_apply R x,map_smul,hp]
  · change h.germProjection R * (t⁻¹ • A) = h.germProjection R
    ext x
    rw [mul_apply_eq_comp,h.germProjection_apply,h.germProjection_apply,hu]
  change (t⁻¹ • A) * h.germProjection R = h.germProjection R
  ext x
  rw [mul_apply_eq_comp,h.germProjection_apply,map_smul,hv]

end Perron
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
