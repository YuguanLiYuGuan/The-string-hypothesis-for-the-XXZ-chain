import ProofBetheRealConjugate
import ProofBetheRealUnscale

/-! At each regular physical point the root polynomial has full degree.
Consequently the original coefficient vector is unique up to a scalar
and represents a real projective point. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex WithLp
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped ComplexConjugate ComplexOrder
set_option maxHeartbeats 750000

variable {L M : ℕ} {l : List (Fin L)} {z η : ℂ} {θ : Fin L → ℂ} {t b d : ℝ} {per : Bool}
  {B : Frame L M} {τ : Values L M} {c : Coeff L M}

open Separate Polynomial
variable {hl : l.Nodup} {hall : ∀ i, i ∈ l}

private theorem op_proportional {J : Type} [Fintype J] {p q : ℂ} {f : ℂ → ℂ}
    (hz : z ≠ 0) (hM : M ≤ L) (hg : OpGood L M (z*η) (p*z⁻¹) (q*z⁻¹))
    (hJ : Fintype.card J = M) (v : J → ℂ) {a r : Fin (M+1) → ℂ}
    (hi : ∀ x, (opEq M z θ η p q f).eval x = 0 → x = 0)
    (ha : (opEq M z θ η p q f).TQ ((opEq M z θ η p q f).eval a))
    (hr : (opEq M z θ η p q f).TQ ((opEq M z θ η p q f).eval r))
    (hv : ∀ u, (opEq M z θ η p q f).eval a (2*u+η) =
      Open.poly (z*η) v Finset.univ (z*u)) : ∃ x : ℂ, r = x • a := by
  obtain ⟨R,hR,hq⟩ := open_expand hz M θ η p q f r
  simp only [open_product] at hv
  have h₁ := unscale_op (F:=wave 0 (opY (z*η)) (rootPoly (opY (z*η)) v)) hz ha hv
  have h₂ := unscale_op (F:=wave 0 (opY (z*η)) R) hz hr hq
  obtain ⟨x,hx⟩ := op_unique hM hg (Separate.monic _ v).ne_zero
    ((Separate.degree _ v).trans hJ) hR h₁ h₂
  refine ⟨x,proportional (η:=η) hi (fun u => ?_)⟩
  rw [hq,hv,hx]
  simp only [wave,pow_zero,one_mul,eval_mul,eval_C]

private theorem per_proportional {J : Type} [Fintype J] {w : ℂ} {f : ℂ → ℂ}
    (hz : z ≠ 0) (hM : M ≤ L) (hg : PerGood L M (z*η) w)
    (hJ : Fintype.card J = M) (v : J → ℂ) {a r : Fin (M+1) → ℂ}
    (hi : ∀ x, (perEq M z θ η w f).eval x = 0 → x = 0)
    (ha : (perEq M z θ η w f).TQ ((perEq M z θ η w f).eval a))
    (hr : (perEq M z θ η w f).TQ ((perEq M z θ η w f).eval r))
    (hv : ∀ u, (perEq M z θ η w f).eval a (2*u+η) =
      ∏ j, sinh (z*u-v j)) : ∃ x : ℂ, r = x • a := by
  obtain ⟨R,hR,hq⟩ := periodic_expand hz M θ η w f r
  have h₁ := unscale_per (F:=fun u => ∏ j, sinh (u-v j)) hz ha hv
  have h₂ := unscale_per (F:=wave M perY R) hz hr hq
  obtain ⟨x,hx⟩ := per_unique hM hg (Separate.monic perY v).ne_zero
    ((Separate.degree _ v).trans hJ) hR (periodic_solve v hJ h₁) h₂
  obtain ⟨e,he,heq⟩ := periodic_product v hJ
  refine ⟨x/e,proportional (η:=η) hi (fun u => ?_)⟩
  rw [hq,hv,hx,heq,← mul_assoc,div_mul_cancel₀ _ he]
  simp only [wave,eval_mul,eval_C]
  ring

theorem Actual.unique (h : Actual per hl hall z θ t b d B τ c) (hM : M ≤ L)
    (i : Sector L M) {r : Fin (M+1) → ℂ}
    (hr : (equation per M z θ t b d (τ i)).TQ
      ((equation per M z θ t b d (τ i)).eval r)) : ∃ a : ℂ, r = a • c i := by
  have hi := independent h.2.1 per M θ t b d (τ i)
  have ha := (h.ready i).2.2
  have hJ := (Fintype.card_coe i.val).trans i.property
  have hw := h.2.2.2.2
  cases per
  · simp only [Bool.false_eq_true,ite_false] at hw
    obtain ⟨w,hf,hv⟩ := hw
    exact op_proportional (θ:=θ) (f:=τ i) (η:=I*t) (p:=Limit.ratio z t b)
      (q:=Limit.ratio z t d) h.1 hM hf.2.1 hJ
      (openRoots l z θ t (Limit.ratio z t b) (Limit.ratio z t d) w i)
      hi ha hr (hv i).2
  simp only [ite_true] at hw
  obtain ⟨w,hf,hv⟩ := hw
  exact per_proportional (θ:=θ) (f:=τ i) (η:=I*t) (w:=Q.twist b) h.1 hM hf.2.1 hJ
    (periodicRoots l z θ t b w i) hi ha hr (hv i).2

theorem Actual.projective_real (h : Actual per hl hall z θ t b d B τ c) (hM : M ≤ L)
    (i : Sector L M) : ∃ a : ℂ, a ≠ 0 ∧ ∀ j, conj (a * c i j) = a * c i j := by
  obtain ⟨x,hx⟩ := h.unique hM i (h.ready.conjugate hl h.2.1 h.2.2.1 i)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (h.ready i).2.1
  change c i k ≠ 0 at hk
  have he (j) : conj (c i j) = x * c i j := congrFun hx j
  have hm : x ≠ 0 := fun hn => ((_root_.map_ne_zero (conj : ℂ →+* ℂ)).mpr hk) (by rw [he,hn,zero_mul])
  refine ⟨(c i k)⁻¹,inv_ne_zero hk,fun j => ?_⟩
  rw [map_mul,map_inv₀,he,he,mul_inv]
  field_simp

#print axioms Actual.unique
#print axioms Actual.projective_real
end XXZ.Annals55.BetheFrame
