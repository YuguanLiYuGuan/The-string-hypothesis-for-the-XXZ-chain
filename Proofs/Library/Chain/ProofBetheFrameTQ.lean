import ProofBetheFrameDefs

/-! Scaling the functional equation with nonzero shifts. Products are
taken before the specialization to homogeneous sites. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA Separate
set_option maxHeartbeats 500000

variable {L M : ℕ} {z η w p q : ℂ} {θ : Fin L → ℂ} {f F : ℂ → ℂ}

private theorem transport {D : Q.Equation (Fin (M+1))} {c : Fin (M+1) → ℂ}
    {a d : ℂ → ℂ} (h : Solves (z*η) a d f F) (k : ℂ)
    (hv : ∀ u, D.eval c (2*u+η) = F (z*u)) (he : D.η = η)
    (ht : ∀ u, D.τ u = k * f (z*u)) (ha : ∀ u, D.a u = k * a (z*u))
    (hd : ∀ u, D.d u = k * d (z*u)) : D.TQ (D.eval c) := by
  intro u
  rw [he,ht,ha,hd,show 2*u-η = 2*(u-η)+η by ring,
    show 2*u+3*η = 2*(u+η)+η by ring,hv,hv,hv,mul_sub,mul_add,
    mul_assoc,h, mul_add]
  ring

theorem sites_scale (hz : z ≠ 0) (θ : Fin L → ℂ) (u : ℂ) :
    sites z θ u = (z⁻¹)^L * RegularLimit.sites (z • θ) (z*u) := by
  simp only [sites,RegularLimit.sites,Limit.s_ne hz,Pi.smul_apply,smul_eq_mul,mul_sub,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem bulk_scale (hz : z ≠ 0) (θ : Fin L → ℂ) (u : ℂ) :
    bulk z θ u = (z⁻¹)^(2*L) * Open.bulk (z • θ) (z*u) := by
  have hm (a b : ℂ) : z⁻¹ * a * (z⁻¹ * b) = (z⁻¹)^2 * (a*b) := by ring
  unfold bulk Open.bulk
  simp only [Limit.s_ne hz,Pi.smul_apply,smul_eq_mul,mul_sub,mul_add,hm]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul]

theorem per_solve (hz : z ≠ 0)
    (h : Solves (z*η) (perA (z • θ) (z*η)) (perD (z • θ) w) f F)
    {c : Fin (M+1) → ℂ}
    (hv : ∀ u, (perEq M z θ η w (fun u => (z⁻¹)^L * f (z*u))).eval c (2*u+η) = F (z*u)) :
    let D := perEq M z θ η w (fun u => (z⁻¹)^L * f (z*u))
    D.TQ (D.eval c) := by
  refine transport h ((z⁻¹)^L) hv rfl (fun _ => rfl) ?_ ?_
  · intro u
    simp only [perEq,perA,sites_scale hz,mul_add]
  · intro u
    simp only [perEq,perD,sites_scale hz]
    ring

theorem op_solve (hz : z ≠ 0)
    (h : Solves (z*η) (opA (z • θ) (z*η) (p*z⁻¹) (q*z⁻¹))
      (opD (z • θ) (z*η) (p*z⁻¹) (q*z⁻¹)) (fun u => Open.t (z*η) u * f u) F)
    {c : Fin (M+1) → ℂ}
    (hv : ∀ u, (opEq M z θ η p q (fun u => (z⁻¹)^(2*L) * f (z*u))).eval c (2*u+η) = F (z*u)) :
    let D := opEq M z θ η p q (fun u => (z⁻¹)^(2*L) * f (z*u))
    D.TQ (D.eval c) := by
  refine transport h (z⁻¹ * (z⁻¹)^(2*L)) hv rfl ?_ ?_ ?_
  · intro u
    simp only [opEq,Limit.s_ne hz,Open.t,two_mul,mul_add]
    ring
  · intro u
    simp only [opEq,Limit.s_ne hz,Limit.b_scale hz,bulk_scale hz,opA,Open.r,Open.ends,
      two_mul,mul_add,add_assoc]
    ring
  · intro u
    simp only [opEq,Limit.s_ne hz,Limit.b_scale hz,bulk_scale hz,opD,Open.ends,
      two_mul,mul_add,mul_neg,mul_sub]
    ring

#print axioms per_solve
#print axioms op_solve
end XXZ.Annals55.BetheFrame
