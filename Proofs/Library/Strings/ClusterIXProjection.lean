import StringsIX.ClusterIXSpectral

/-! Continuity of the spectral projection is a consequence of
continuity of the normalized transfer operator. In a neighbourhood of
a parameter with rank-one projection Q the inverse of 1 - T + Q
recovers the new projection by a rank-one formula. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Transfer E} {Q : E →L[ℂ] E}

theorem sandwich {v : E} {u : E →L[ℂ] ℂ} (hQ : ∀ x, Q x = u x • v)
    (B : E →L[ℂ] E) :
    Q * B * Q = u (B v) • Q := by
  ext x
  simp only [mul_apply_eq_comp,_root_.smul_apply,hQ,map_smul,
    smul_smul,mul_comm]

theorem projection_ne (h : Gap F) : F.P ≠ 0 := by
  intro he
  apply h.nonzero
  simp [amplitude,he]

theorem projection_formula (h : Gap F) {v : E} {u : E →L[ℂ] ℂ}
    (hQ : ∀ x, Q x = u x • v) (hi : IsUnit (1-F.T+Q)) :
    let R := Ring.inverse (1-F.T+Q)
    u ((R*R) v) ≠ 0 ∧ F.P = (u ((R*R) v))⁻¹ • (R*Q*R) := by
  let R := Ring.inverse (1-F.T+Q)
  have hl : R * Q * F.P = F.P := by
    have he : (1-F.T+Q)*F.P = Q*F.P := by
      rw [add_mul,sub_mul,one_mul,h.right,sub_self,zero_add]
    rw [mul_assoc,←he,Ring.inverse_mul_cancel_left _ _ hi]
  have hr : F.P * Q * R = F.P := by
    have he : F.P*(1-F.T+Q) = F.P*Q := by
      rw [mul_add,mul_sub,mul_one,h.left,sub_self,zero_add]
    rw [←he,Ring.mul_inverse_cancel_right _ _ hi]
  let a := u (F.P v)
  let b := u ((R*R) v)
  let W := R*Q*R
  have hm : F.P = a • W := by
    calc
      F.P = R * Q * F.P * Q * R := by rw [hl,hr]
      _ = R * (Q * F.P * Q) * R := by simp only [mul_assoc]
      _ = a • W := by rw [sandwich hQ,mul_smul_comm,smul_mul_assoc]
  have hw : W * W = b • W := by
    calc
      W * W = R * (Q * (R*R) * Q) * R := by simp only [W,mul_assoc]
      _ = b • W := by rw [sandwich hQ,mul_smul_comm,smul_mul_assoc]
  have hp : W * F.P = b • F.P := by rw [hm,mul_smul_comm,hw,smul_comm]
  have hab : a*b = 1 := by
    apply smul_left_injective ℂ (projection_ne h)
    change (a*b) • F.P = (1:ℂ) • F.P
    rw [one_smul,mul_smul,←hp,←smul_mul_assoc,←hm,h.idempotent]
  have hb : b ≠ 0 := right_ne_zero_of_mul_eq_one hab
  have ha : a = b⁻¹ := eq_inv_of_mul_eq_one_left hab
  rw [ha] at hm
  exact ⟨hb,hm⟩

theorem projection_unit (h : Gap F) : IsUnit (1-F.T+F.P) := by
  have he : (1:ℂ) ∉ spectrum ℂ (F.T-F.P) := by
    intro hh
    have hb := h.spectrum_lt 1 hh
    simp at hb
  simpa [spectrum.mem_iff,sub_sub_eq_add_sub,sub_add_eq_add_sub] using he

variable {ι : Type*} [TopologicalSpace ι] {V : ι → Transfer E} [CompleteSpace E]

theorem projection_continuous (ht : Continuous fun t => (V t).T) (hg : ∀ t, Gap (V t)) :
    Continuous fun t => (V t).P := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let Q := (V t).P
  obtain ⟨v,u,hQ⟩ := (hg t).rank
  let A (s : ι) := 1-(V s).T+Q
  let R (s : ι) := Ring.inverse (A s)
  have ha : Continuous A := (continuous_const.sub ht).add continuous_const
  have hi : IsUnit (A t) := projection_unit (hg t)
  have hn : ∀ᶠ s in 𝓝 t, IsUnit (A s) :=
    ha.continuousAt.eventually (Units.isOpen.eventually_mem hi)
  have hr : ContinuousAt R t := by
    have hc : ContinuousAt Ring.inverse (A t) := by
      obtain ⟨w,hw⟩ := hi
      rw [←hw]
      exact NormedRing.inverse_continuousAt w
    exact hc.comp ha.continuousAt
  have hb : ContinuousAt (fun s => u ((R s * R s) v)) t :=
    u.continuous.continuousAt.comp ((hr.mul hr).clm_apply continuousAt_const)
  have hd : u ((R t * R t) v) ≠ 0 := (projection_formula (hg t) hQ hi).1
  have hw : ContinuousAt (fun s => R s * Q * R s) t :=
    (hr.mul continuousAt_const).mul hr
  apply ((hb.inv₀ hd).smul hw).congr_of_eventuallyEq
  filter_upwards [hn] with s hs
  exact (projection_formula (hg s) hQ hs).2

theorem family_of_continuous (ht : Continuous fun t => (V t).T)
    (hl : Continuous fun t => (V t).left) (hr : Continuous fun t => (V t).right)
    (hg : ∀ t, Gap (V t)) : Family V :=
  ⟨ht,projection_continuous ht hg,hl,hr,hg⟩

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.sandwich
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.projection_ne
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.projection_formula
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.projection_unit
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.projection_continuous
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.family_of_continuous
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
