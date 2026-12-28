import XXZ.PhaseThreePrimitivePhysical

/-! TQ on an individual eigenline on the real ray. This is the
weighted-row calculation in PhysicalHalfFillingBaxter, with both powers
already equal to q^(2n) because centered is padded to the given degree.
No nonvanishing condition on a value of Q is used. -/

noncomputable section
open Polynomial Matrix Complex
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37 Step37.FcWronskian Step60.Fusion

variable {n : ℕ} {η : ℝ} {P : ℂ[X]} {v : Word n → ℂ} {τ : FcParameter → ℂ}

theorem SolvesOnRay.regular (h : SolvesOnRay n η τ P) (hη : 0 < η) (u : FcParameter) :
    τ u * P.eval (s (u.val+(η:ℂ)/2)) =
    a n η u.val * P.eval (s ((u.val:ℂ)-(η:ℂ)/2)) +
    d n η u.val * P.eval (s (u.val+3*(η:ℂ)/2)) := by
  have ha : a n η u.val = numeratorA (n := n) 0 η u.val / normDen n η u.val := by
    simp [a,numeratorA,normDen,sitePower,s,←pow_mul]
  have hd : d n η u.val = numeratorD (n := n) 0 η u.val / normDen n η u.val := by
    simp [d,numeratorD,normDen,sitePower,s,←pow_mul]
  rw [ha,hd,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff (den_ne n hη u)]
  rw [← h u]
  ring

theorem centered_shifts (h : P.natDegree ≤ n) (η u : ℂ) :
    let q := exp (-η)
    let y := ray η u
    (centered n P).eval (q^2*y) = q^(2*n)*y^n*P.eval (s (u+η/2)) ∧
    (centered n P).eval (q^4*y) = (q^(2*n))^2*y^n*P.eval (s (u-η/2)) ∧
    (centered n P).eval y = y^n*P.eval (s (u+3*η/2)) := by
  let q := exp (-η)
  let y := ray η u
  have hc : exp (2*(u+η/2)) = q^2*y := by
    unfold q y ray
    rw [← exp_nat_mul (-η) 2, ← exp_add]
    congr 1
    push_cast
    ring
  have hm : exp (2*(u-η/2)) = q^4*y := by
    unfold q y ray
    rw [← exp_nat_mul (-η) 4, ← exp_add]
    congr 1
    push_cast
    ring
  have hp : exp (2*(u+3*η/2)) = y := by
    unfold y ray
    congr 1
    ring
  have c := centered_exp h (u+η/2)
  have m := centered_exp h (u-η/2)
  have p := centered_exp h (u+3*η/2)
  rw [hc,mul_pow,← pow_mul] at c
  rw [hm,mul_pow,← pow_mul,show 4*n = (2*n)*2 by omega,pow_mul q (2*n) 2] at m
  rw [hp] at p
  exact ⟨c,m,p⟩

private theorem weighted (e b σ τ a d r l A₀ Am Ap Q₀ Qm Qp : ℂ)
    (tq : τ*Q₀=a*Qm+d*Qp) (va : σ*a=e*r) (vd : e*σ*d=l)
    (c₀ : A₀=e*b*Q₀) (cm : Am=e^2*b*Qm) (cp : Ap=b*Qp) :
    A₀*(σ*τ)=l*Ap+r*Am := by
  calc
    _ = e*b*σ*(τ*Q₀) := by rw [c₀]; ring
    _ = (e*σ*d)*(b*Qp)+(σ*a)*(e*b*Qm) := by rw [tq]; ring
    _ = _ := by rw [va,vd,cp,cm]; ring

def OnLine (n : ℕ) (q : ℂ) (v : Word n → ℂ) (Q : ℂ[X]) (y : ℂ) : Prop :=
  Q.eval (q^2*y) • (S n q y *ᵥ v) =
    ((leftFactor (2*n) q).eval y * Q.eval y +
      (rightFactor (2*n) q).eval y * Q.eval (q^4*y)) • v

theorem onLine_ray (hη : 0 < η) (hP : P.natDegree ≤ n) (ht : SolvesOnRay n η τ P)
    (he : ∀ u : FcParameter, Step60.Fusion.T n η u.val *ᵥ v = τ u • v)
    (u : FcParameter) :
    OnLine n (exp (-(η:ℂ))) v (centered n P) (ray η u.val) := by
  have hn : sinh (η:ℂ) ≠ 0 := by
    rw [← ofReal_sinh,ofReal_ne_zero]
    exact (Real.sinh_pos_iff.mpr hη).ne'
  obtain ⟨h₁,h₂,h₃⟩ := ray_regular hη u
  obtain ⟨ha,hd⟩ := vacuum_factors n η u.val _ (ray_eq η u.val) h₃ h₁
  obtain ⟨hc,hm,hp⟩ := centered_shifts hP η u.val
  have hv := weighted _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ht.regular hη u) ha hd hc hm hp
  rw [OnLine, S_physical _ _ _ _ (ray_eq η u.val) h₂ hn, smul_mulVec, he,
    smul_smul, smul_smul, mul_assoc, hv]

end XXZ.Step61.Fixed.Comparison
