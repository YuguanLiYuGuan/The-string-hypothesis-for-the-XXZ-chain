import ProofBetheFrameTQ
import ProofBetheRealExpand

/-! Recover both unscaled solutions of the very same TQ equation and
recover coefficients from their functions by independence. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex WithLp
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped ComplexConjugate ComplexOrder
set_option maxHeartbeats 750000

variable {L M : ℕ} {l : List (Fin L)} {z η : ℂ} {θ : Fin L → ℂ} {t b d : ℝ} {per : Bool}
  {B : Frame L M} {τ : Values L M} {c : Coeff L M}

open Separate

theorem unscale {D : Q.Equation (Fin (M+1))} {r : Fin (M+1) → ℂ}
    {a d F : ℂ → ℂ} {k : ℂ} (hz : z ≠ 0) (hk : k ≠ 0)
    (h : D.TQ (D.eval r)) (he : D.η = η) (hv : ∀ u, D.eval r (2*u+η) = F (z*u))
    (ha : ∀ u, D.a u = k * a (z*u)) (hd : ∀ u, D.d u = k * d (z*u)) :
    Solves (z*η) a d (fun u => D.τ (u/z) / k) F := by
  intro u
  have hx := h (u/z)
  rw [he,ha,hd,show 2*(u/z)-η = 2*(u/z-η)+η by ring,
    show 2*(u/z)+3*η = 2*(u/z+η)+η by ring,hv,hv,hv,mul_sub,mul_add,
    mul_div_cancel₀ _ hz] at hx
  apply mul_left_cancel₀ hk
  rw [← mul_assoc,mul_div_cancel₀ _ hk,hx]
  ring

theorem unscale_per {w : ℂ} {f F : ℂ → ℂ} {r : Fin (M+1) → ℂ} (hz : z ≠ 0)
    (h : (perEq M z θ η w f).TQ ((perEq M z θ η w f).eval r))
    (hv : ∀ u, (perEq M z θ η w f).eval r (2*u+η) = F (z*u)) :
    Solves (z*η) (perA (z • θ) (z*η)) (perD (z • θ) w)
      (fun u => f (u/z) / (z⁻¹)^L) F := by
  refine unscale hz (pow_ne_zero _ (inv_ne_zero hz)) h rfl hv ?_ ?_
  · intro u
    simp only [perEq,perA,sites_scale hz,mul_add]
  · intro u
    simp only [perEq,perD,sites_scale hz]
    ring

theorem unscale_op {p q : ℂ} {f F : ℂ → ℂ} {r : Fin (M+1) → ℂ} (hz : z ≠ 0)
    (h : (opEq M z θ η p q f).TQ ((opEq M z θ η p q f).eval r))
    (hv : ∀ u, (opEq M z θ η p q f).eval r (2*u+η) = F (z*u)) :
    Solves (z*η) (opA (z • θ) (z*η) (p*z⁻¹) (q*z⁻¹))
      (opD (z • θ) (z*η) (p*z⁻¹) (q*z⁻¹))
      (fun u => (opEq M z θ η p q f).τ (u/z) / (z⁻¹ * (z⁻¹)^(2*L))) F := by
  refine unscale hz (mul_ne_zero (inv_ne_zero hz) (pow_ne_zero _ (inv_ne_zero hz))) h rfl hv ?_ ?_
  · intro u
    simp only [opEq,Limit.s_ne hz,Limit.b_scale hz,bulk_scale hz,opA,Open.r,Open.ends,
      two_mul,mul_add,add_assoc]
    ring
  · intro u
    simp only [opEq,Limit.s_ne hz,Limit.b_scale hz,bulk_scale hz,opD,Open.ends,
      two_mul,mul_add,mul_neg,mul_sub]
    ring

theorem independent (hz : conj z = z ∨ conj z = -z) (per : Bool) (M : ℕ)
    (θ : Fin L → ℂ) (t b d : ℝ) (f : ℂ → ℂ) (r : Fin (M+1) → ℂ)
    (h : (equation per M z θ t b d f).eval r = 0) : r = 0 := by
  cases per
  · exact (Limit.weights hz t).open_indep L M f b d r h
  exact (Limit.weights hz t).periodic_indep L M f (Q.twist b) r h

theorem proportional {D : Q.Equation (Fin (M+1))} {r q : Fin (M+1) → ℂ} {a : ℂ}
    (hi : ∀ x, D.eval x = 0 → x = 0)
    (he : ∀ u, D.eval r (2*u+η) = a * D.eval q (2*u+η)) : r = a • q := by
  apply sub_eq_zero.mp
  apply hi
  funext v
  have h := he ((v-η)/2)
  rw [show 2*((v-η)/2)+η = v by ring] at h
  exact (show D.eval (r-a • q) v = 0 by
    rw [Q.Equation.eval,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_eq_zero]
    exact h)

#print axioms independent
#print axioms unscale_per
#print axioms unscale_op
end XXZ.Annals55.BetheFrame
