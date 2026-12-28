import ProofBetheFrameActual

/-! Reflection of the actual joint eigenvalues at real shifts. In the
open case u ↦ -conj u fixes the two terms separately since the Q basis
is even. Thus no crossing theorem for shifted matrices is needed. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex WithLp
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped ComplexConjugate ComplexOrder
set_option maxHeartbeats 750000

variable {L M : ℕ} {l : List (Fin L)} {z η : ℂ} {θ : Fin L → ℂ} {t b d : ℝ} {per : Bool}
  {B : Frame L M} {τ : Values L M} {c : Coeff L M}

private theorem periodic_reflect (hz : conj z = z ∨ conj z = -z) (hθ : SiteAdjoint.RealSites θ)
    {f : ℂ → ℂ} (hf : ∀ u, conj (f (conj u - I*t)) = (Q.twist b)⁻¹ * f u) :
    Q.Physical (perEq M z θ (I*t) (Q.twist b) f) := by
  have W : Q.Functions (Limit.s z) (Limit.c z) (I*t) := (Limit.weights hz t).symm
  have hw : conj (Q.twist b) = (Q.twist b)⁻¹ := by
    simp [Q.twist,← Complex.exp_conj,← Complex.exp_neg]
  have hn : Q.twist b ≠ 0 := Complex.exp_ne_zero _
  have hsites (u) : conj (sites z θ u) = sites z θ (conj u) := by
    simp only [sites,map_prod,← W.real_s,map_sub,hθ _]
  refine ⟨W.imaginary,(Q.periodic_physical W L M hw hn hf).basis,fun u =>
    ⟨_,inv_ne_zero hn,hf u,?_,?_⟩⟩
  · simp only [perEq,sub_add_cancel,hsites,starRingEnd_self_apply,← mul_assoc,inv_mul_cancel₀ hn,
      one_mul]
  · simp only [perEq,map_mul,hw,hsites,map_sub,starRingEnd_self_apply,W.imaginary,sub_neg_eq_add]

private theorem open_scalar {J : Type} [Fintype J] {T : ℂ → Matrix J J ℂ}
    {f : ℂ → ℂ} {v : J → ℂ} (hn : v ≠ 0) (hv : ∀ u, T u *ᵥ v = f u • v)
    (ha : ∀ u, (T u)ᴴ = T (-conj u)) (u : ℂ) : conj (f (-conj u)) = f u := by
  have h : star v ⬝ᵥ v ≠ 0 := fun hz => hn (dotProduct_star_self_eq_zero.mp hz)
  apply mul_right_cancel₀ h
  change star (f (-conj u)) • (star v ⬝ᵥ v) = f u • (star v ⬝ᵥ v)
  rw [← smul_dotProduct,← star_smul,← hv,star_mulVec,← dotProduct_mulVec,
    ha,map_neg,starRingEnd_self_apply,neg_neg,hv,dotProduct_smul]

private theorem bulk_reflect (W : Q.Functions (Limit.s z) (Limit.c z) η)
    (hθ : SiteAdjoint.RealSites θ) (u) : conj (bulk z θ u) = bulk z θ (-conj u) := by
  rw [bulk,map_prod,bulk]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_mul,← W.real_s,← W.real_s,map_sub,map_add,hθ j,
    show -conj u - θ j = -(conj u + θ j) by ring,
    show -conj u + θ j = -(conj u - θ j) by ring,W.odd_s,W.odd_s,neg_mul_neg,mul_comm]

private theorem open_reflect {D : Q.Equation (Fin (M+1))} {a : Fin (M+1) → ℂ}
    (he : conj D.η = -D.η)
    (hp : ∀ w j, conj (D.P (-conj w) j) = D.P w j)
    (hf : ∀ u, conj (D.τ (-conj u)) = -D.τ u)
    (ha : ∀ u, conj (D.a (-conj u)) = -D.a u)
    (hd : ∀ u, conj (D.d (-conj u)) = -D.d u)
    (h : D.TQ (D.eval a)) :
    D.TQ (D.eval (fun j => conj (a j))) := by
  have hv (w) : conj (D.eval a (-conj w)) = D.eval (fun j => conj (a j)) w := by
    simp only [Q.Equation.eval,dotProduct,map_sum,map_mul,hp]
  intro u
  have h₁ : 2*(-conj u)+D.η = -conj (2*u+D.η) := by
    rw [map_add,map_mul,Q.conjugate_two,he]; ring
  have h₂ : 2*(-conj u)-D.η = -conj (2*u-D.η) := by
    rw [map_sub,map_mul,Q.conjugate_two,he]; ring
  have h₃ : 2*(-conj u)+3*D.η = -conj (2*u+3*D.η) := by
    rw [map_add,map_mul,Q.conjugate_two,map_mul,he,
      show conj (3:ℂ) = 3 by rw [show (3:ℂ) = 2+1 by norm_num,map_add,map_one,Q.conjugate_two]]
    ring
  have hu := congrArg (conj : ℂ → ℂ) (h (-conj u))
  rw [map_mul,map_add,map_mul,map_mul,h₁,h₂,h₃,hf,ha,hd,hv,hv,hv] at hu
  linear_combination -hu

private theorem op_conjugate (hz : conj z = z ∨ conj z = -z) (hθ : SiteAdjoint.RealSites θ)
    {f : ℂ → ℂ} (hf : ∀ u, conj (f (-conj u)) = f u)
    {a : Fin (M+1) → ℂ}
    (h : (equation false M z θ t b d f).TQ ((equation false M z θ t b d f).eval a)) :
    (equation false M z θ t b d f).TQ
      ((equation false M z θ t b d f).eval (fun j => conj (a j))) := by
  have W : Q.Functions (Limit.s z) (Limit.c z) (I*t) := (Limit.weights hz t).symm
  have h₀ (u : ℂ) : conj (2 * (-conj u)) = -(2*u) := by
    rw [map_mul,Q.conjugate_two,map_neg,starRingEnd_self_apply,mul_neg]
  have h₁ (u) : conj (2 * (-conj u) + I*t) = -(2*u+I*t) := by
    rw [map_add,h₀,W.imaginary,neg_add]
  have h₂ (u) : conj (2 * (-conj u) + 2*(I*t)) = -(2*u+2*(I*t)) := by
    rw [map_add,h₀,map_mul,Q.conjugate_two,W.imaginary,mul_neg,neg_add]
  have h₃ (u) : -conj (-conj u + I*t) = u + I*t := by
    rw [map_add,map_neg,starRingEnd_self_apply,W.imaginary,neg_add,neg_neg,neg_neg]
  have h₄ (u) : -conj (-(-conj u) - I*t) = -u - I*t := by
    rw [neg_neg,map_sub,starRingEnd_self_apply,W.imaginary]; ring
  have hb (u) : conj (Limit.b z (Limit.ratio z t b) u * Limit.b z (Limit.ratio z t d) u) =
      Limit.b z (Limit.ratio z t b) (-conj u) * Limit.b z (Limit.ratio z t d) (-conj u) := by
    simp only [Limit.b_ratio]
    exact Q.ends_reflect W b d u
  refine open_reflect W.imaginary ?_ ?_ ?_ ?_ h
  · intro w j
    simp only [equation,Bool.false_eq_true,ite_false,opEq,map_pow,← W.real_s,
      map_div₀,Q.conjugate_two,starRingEnd_self_apply,neg_div,W.odd_s,neg_sq]
  · intro u
    simp only [equation,Bool.false_eq_true,ite_false,opEq,map_mul,← W.real_s,h₁,W.odd_s,hf,neg_mul]
  · intro u
    simp only [equation,Bool.false_eq_true,ite_false,opEq]
    rw [map_mul,map_mul,hb,bulk_reflect W hθ,← W.real_s,h₂,W.odd_s,
      map_neg,starRingEnd_self_apply,neg_neg,h₃,neg_mul,neg_mul]
  · intro u
    simp only [equation,Bool.false_eq_true,ite_false,opEq]
    rw [map_mul,map_mul,hb,bulk_reflect W hθ,← W.real_s,h₀,W.odd_s,h₄,
      map_neg,starRingEnd_self_apply,neg_neg,neg_mul,neg_mul]

theorem Ready.conjugate (h : Ready per l z θ t b d B τ c)
    (hl : l.Nodup) (hz : conj z = z ∨ conj z = -z) (hθ : SiteAdjoint.RealSites θ)
    (i : Sector L M) :
    let D := equation per M z θ t b d (τ i)
    D.TQ (D.eval (fun j => conj (c i j))) := by
  have hn : (B i).ofLp ≠ 0 := (ofLp_eq_zero 2).ne.mpr (B.orthonormal.ne_zero i)
  cases per
  · have hf := open_scalar hn (h i).1 (SiteAdjoint.Scale.op_adjoint M l hz hθ (by simp)
      (Limit.ratio_conj hz t b) (Limit.ratio_conj hz t d))
    exact op_conjugate hz hθ hf (h i).2.2
  have hf := Q.reflection_of_adjoint hn (h i).1 (SiteAdjoint.Scale.per_adjoint M hl hz hθ t b)
  exact Q.conjugate_TQ (periodic_reflect hz hθ hf) (h i).2.2

#print axioms Ready.conjugate
end XXZ.Annals55.BetheFrame
