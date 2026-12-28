import ProofCoordProjection
import ProofPolynomialJacProjection

/-! The common variables for all solutions include both signs of the
exponential coordinates and ordinary boundary coordinates. -/
noncomputable section
namespace XXZ.Annals55.Coordinate

variable {U V R : Type} [Fintype U] [Fintype V] [Fintype R]

theorem coords_differentiable (i : Idx U V R) :
    Differentiable ℂ (fun x : Space U V R => coords x i) := by
  rcases i with ((i|i)|i|(i|i)) <;>
    simp only [coords,extP,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

set_option maxHeartbeats 950000 in
omit [Fintype U] [Fintype V] [Fintype R] in
theorem coords_directional (v : Space U V R) (i : Idx U V R) :
    ∃ d, Poly coords d ∧ ∀ x, HasDerivAt
      (fun t : ℂ => coords (x + t • v) i) (d x) 0 := by
  have ha (a b : ℂ) : HasDerivAt (fun t : ℂ => a + t * b) b 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0 : ℂ)).mul_const b).const_add a
  rcases i with ((i|i)|i|(i|i))
  · refine ⟨_,(Poly.proj coords (.inl (.inl i))).mul (Poly.const coords (v.1.1 i)),fun x => ?_⟩
    simpa only [coords,extP,Sum.elim_inl,Sum.elim_inr,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero_mul,add_zero]
      using (ha (x.1.1 i) (v.1.1 i)).cexp
  · refine ⟨_,Poly.const coords (v.1.2 i),fun x => ?_⟩
    simpa only [coords,extP,Sum.elim_inl,Sum.elim_inr,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      using ha (x.1.2 i) (v.1.2 i)
  · refine ⟨_,(Poly.proj coords (.inr (.inl i))).mul (Poly.const coords (-v.1.1 i)),fun x => ?_⟩
    simpa only [coords,extP,Sum.elim_inl,Sum.elim_inr,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,zero_mul,add_zero]
      using (ha (x.1.1 i) (v.1.1 i)).neg.cexp
  · refine ⟨_,(Poly.proj coords (.inr (.inr (.inl i)))).mul (Poly.const coords (v.2 i)),fun x => ?_⟩
    simpa only [coords,extP,Sum.elim_inl,Sum.elim_inr,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero_mul,add_zero]
      using (ha (x.2 i) (v.2 i)).cexp
  · refine ⟨_,(Poly.proj coords (.inr (.inr (.inr i)))).mul (Poly.const coords (-v.2 i)),fun x => ?_⟩
    simpa only [coords,extP,Sum.elim_inl,Sum.elim_inr,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,zero_mul,add_zero]
      using (ha (x.2 i) (v.2 i)).neg.cexp

variable {I Y : Type} [Fintype I] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem Cut.jac {F : Y → I → ℂ} (π : Space U V R →L[ℂ] Y)
    (S : Y →L[ℂ] Space U V R) (hπ : ∀ y, π (S y) = y)
    (V' : (I → ℂ) →L[ℂ] Y) (hF : ∀ i, Poly coords (fun x => F (π x) i)) :
    Cut coords (fun x => ((fderiv ℂ F (π x)).comp V').IsInvertible) := by
  classical
  have h := Poly.jacobian_projection (V := V') π S hπ hF coords_differentiable
    (fun j => coords_directional (S (V' (Pi.single j 1))))
  exact h.ne.iff fun x => jacobian_ne_iff F V' (π x)
#print axioms coords_differentiable
#print axioms coords_directional
#print axioms Cut.jac
end XXZ.Annals55.Coordinate
end
