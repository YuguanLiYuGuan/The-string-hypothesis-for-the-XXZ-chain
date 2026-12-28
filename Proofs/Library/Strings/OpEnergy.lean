import StringsIX.OpLines
import StringsIX.OpRatLines

/-! The normalization of the double-row transfer matrix depends on the
spectral coordinate. Differentiating the same eigenvector equation in
both coordinates recovers the logarithmic derivative and the boundary
term in the energy. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open Matrix Complex Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy WithLp
open Ends (Bases Values)
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

variable {m : ℕ → ℕ} {L : ℕ}

theorem open_energy_deriv {T : ℂ → Product.Physical L} {H : Product.Physical L}
    {τ : ℂ → ℂ} {w : State L} {a Δ E : ℂ} (hw : ‖w‖ = 1)
    (ha : a ≠ 0) (hΔ : Δ ≠ 0)
    (h0 : T 0 = (2*Δ) • (1 : Product.Physical L))
    (hd : HasDerivAt T
      ((4*(L:ℂ)*Δ^2-2) • (1 : Product.Physical L) + (-4*Δ) • H) (0:ℂ))
    (hx : ∀ u, T u *ᵥ w.ofLp = (a⁻¹^(2*L)*τ (a*u)) • w.ofLp)
    (he : H *ᵥ w.ofLp = E • w.ofLp) (hf : AnalyticAt ℂ τ 0) :
    τ 0 = 2*Δ*a^(2*L) ∧ E = L*Δ - 1/(2*Δ) - a/2 * (deriv τ 0 / τ 0) := by
  have hn : w.ofLp ≠ 0 :=
    (ofLp_eq_zero 2).ne.mpr (norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero))
  have h0v := hx 0
  rw [h0,smul_mulVec,one_mulVec,mul_zero] at h0v
  have hi := smul_left_injective ℂ hn h0v
  have hτ : τ 0 = 2*Δ*a^(2*L) := by
    rw [hi,inv_pow]
    field_simp
  let A : Product.Physical L →L[ℂ] _ := ((Matrix.mulVecBilin ℂ ℂ).flip w.ofLp).toContinuousLinearMap
  have hA (X : Product.Physical L) : A X = X *ᵥ w.ofLp := rfl
  have ht := A.hasFDerivAt.comp_hasDerivAt 0 hd
  have heq : A ∘ T = fun u => (a⁻¹^(2*L)*τ (a*u)) • w.ofLp := funext hx
  rw [heq] at ht
  have hu := (hasDerivAt_id' (0:ℂ)).const_mul a
  have hr := ((hf.differentiableAt.hasDerivAt.comp_of_eq 0 hu (by simp)).const_mul
    (a⁻¹^(2*L))).smul_const w.ofLp
  have hv := ht.unique hr
  rw [hA,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,he,smul_smul,← add_smul,mul_one] at hv
  have hh := smul_left_injective ℂ hn hv
  refine ⟨hτ,?_⟩
  rw [hτ]
  rw [inv_pow] at hh
  field_simp at hh ⊢
  linear_combination -hh

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.open_energy_deriv

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
end
