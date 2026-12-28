import StringsIX.FlipIXSymmetry

/-! Compose the two inverse changes of basis. Scalar multiples of the
transfer matrices retain their common eigenlines, including at a repeated
eigenvalue. The composition is an identity in each finite sector. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
open Matrix Complex Finset Step33.WallCount Gibbs.Bond.FlipIX
open scoped ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 420000
variable {L M : ℕ} {z Ω : ℂ} {l : List (Fin L)}

open Gibbs Gibbs.Bond
variable {N K : ℕ} {p q r : Gibbs.Bond.FlipIX.Chain}

def transferAt (p : Gibbs.Bond.FlipIX.Chain) (L : ℕ) (u : ℂ) :=
  if p.periodic then periodicMatrix L p.Δ p.φ u
  else openMatrix L p.Δ (p.hL/p.J) (p.hR/p.J) u

def equationAt (p : Gibbs.Bond.FlipIX.Chain) (L M : ℕ) (τ : ℂ → ℂ) :=
  if p.periodic then periodicEquation L M p.Δ p.φ τ
  else openEquation L M p.Δ (p.hL/p.J) (p.hR/p.J) τ

structure Moves (p q : Gibbs.Bond.FlipIX.Chain) (a : Change L M N) : Prop where
  H : a.op (p.H L) = q.H L
  K : a.op (p.K L) = q.K L
  T : ∀ u, ∃ w v : ℂ, transferAt q L u * sector L N =
    w • (a.op (transferAt p L v) * sector L N)

theorem unchanged_moves (p : Gibbs.Bond.FlipIX.Chain) (L M : ℕ) :
    Moves p p (unchanged L M) :=
  ⟨rfl,rfl,fun u => ⟨1,u,(one_smul ℂ _).symm⟩⟩

theorem Moves.comp {a : Change L M N} {b : Change L N K} (g : Moves p q a) (h : Moves q r b) :
    Moves p r (a.thenApply b) := by
  refine ⟨(congrArg b.op g.H).trans h.H,(congrArg b.op g.K).trans h.K,?_⟩
  intro u
  obtain ⟨x,t,hx⟩ := h.T u
  obtain ⟨y,v,hy⟩ := g.T t
  have he := congrArg b.op hy
  rw [map_mul,b.project,b.complex,map_mul,b.project] at he
  exact ⟨x*y,v,by rw [hx,he,smul_smul]; rfl⟩

theorem reverse_moves (p : Gibbs.Bond.FlipIX.Chain) (hm : M+N=L) :
    Moves p.flip p (reverseChange hm) := by
  have hh : reversal L (p.H L) = p.flip.H L := reversal_H p.J p.h p.hL p.hR p.Δ p.φ p.periodic L
  refine ⟨(congrArg (reversal L) hh.symm).trans (reversal_twice _),
    (congrArg (reversal L) (p.flip_exponent L).symm).trans (reversal_twice _),?_⟩
  intro u
  by_cases h : p.periodic = true
  · obtain ⟨w,hw⟩ := flip_periodic_matrix L p.Δ (-p.φ)
    simp only [neg_neg] at hw
    refine ⟨w,u,?_⟩
    simp only [transferAt,Gibbs.Bond.FlipIX.Chain.flip,h,ite_true,hw u,smul_mul_assoc,reverseChange]
  refine ⟨1,u,?_⟩
  have ht := flip_open_matrix L p.Δ (-(p.hL/p.J)) (-(p.hR/p.J)) u
  simp only [neg_neg] at ht
  simp only [one_smul,transferAt,Gibbs.Bond.FlipIX.Chain.flip,ite_eq_right h,neg_div,ht,reverseChange]

theorem rotate_moves (p : Gibbs.Bond.FlipIX.Chain) (L M : ℕ) (h : p.Δ < 0) :
    Moves (p.rotate L) p (signChange L M) := by
  have hh : alternating L (p.H L) = (p.rotate L).H L := alternating_H p.J p.h p.hL p.hR p.Δ p.φ p.periodic L
  refine ⟨(congrArg (alternating L) hh.symm).trans (alternating_twice _),
    (congrArg (alternating L) (p.rotate_exponent L).symm).trans (alternating_twice _),?_⟩
  intro u
  by_cases hp : p.periodic = true
  · simp only [transferAt,Gibbs.Bond.FlipIX.Chain.rotate,hp,ite_true]
    exact rotate_periodic_matrix L M p.Δ p.φ h u
  simp only [transferAt,Gibbs.Bond.FlipIX.Chain.rotate,ite_eq_right hp,div_neg]
  exact rotate_open_matrix L M p.Δ (p.hL/p.J) (p.hR/p.J) h u

theorem from_chosen (p : Gibbs.Bond.FlipIX.Chain) (hm : M ≤ L) :
    ∃ a : Change L (min M (L-M)) M, Moves (p.chosen L M) p a := by
  have h₁ : ∃ a : Change L (min M (L-M)) M, Moves (p.minority L M) p a := by
    by_cases h : M ≤ L-M
    · rw [min_eq_left h,Gibbs.Bond.FlipIX.Chain.minority,ite_eq_left h]
      exact ⟨_,unchanged_moves p L M⟩
    rw [min_eq_right (not_le.mp h).le,Gibbs.Bond.FlipIX.Chain.minority,ite_eq_right h]
    exact ⟨_,reverse_moves p (Nat.sub_add_cancel hm)⟩
  obtain ⟨a,ha⟩ := h₁
  let q := p.minority L M
  have h₂ : ∃ c : Change L (min M (L-M)) (min M (L-M)), Moves (q.positive L) q c := by
    unfold Gibbs.Bond.FlipIX.Chain.positive
    split
    next h => exact ⟨_,rotate_moves q _ _ h⟩
    exact ⟨_,unchanged_moves q _ _⟩
  obtain ⟨c,hc⟩ := h₂
  exact ⟨_,hc.comp ha⟩

#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.unchanged_moves
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Moves.comp
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.reverse_moves
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.rotate_moves
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.from_chosen
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
end
