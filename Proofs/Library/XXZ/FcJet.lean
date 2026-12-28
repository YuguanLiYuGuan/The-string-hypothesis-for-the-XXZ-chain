import XXZ.FcCyclic
import XXZ.FcDifferential

/-! First nonzero order in a single coordinate of the site polynomial.
Multiplications retain the ordering of the recovered operators. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

theorem FcExpr.coefficient (p : FcExpr κ)
    {A : ℂ → κ → Matrix ι ι ℂ} {G : ℂ → Matrix ι ι ℂ}
    {B : κ → ℂ → Matrix ι ι ℂ} {d : ℕ} {b : κ → ℂ} {l r : ι → ℂ}
    (hA : ∀ i, AnalyticAt ℂ (fun t => A t i) 0)
    (hB : ∀ i, AnalyticAt ℂ (B i) 0 ∧ ∀ t, A t i * G t - G t * A 0 i = t^d • B i t)
    (hl : ∀ i, l ᵥ* A 0 i = b i • l) (hr : ∀ i, A 0 i *ᵥ r = b i • r) :
    ∃ (D : (κ → ℂ) →L[ℂ] ℂ) (H : ℂ → Matrix ι ι ℂ),
      HasStrictFDerivAt p.eval D b ∧ ContinuousAt H 0 ∧
      (∀ t, p.matrix (A t) * G t - G t * p.matrix (A 0) = t^d • H t) ∧
      l ⬝ᵥ ((H 0) *ᵥ r) = D (fun i => l ⬝ᵥ ((B i 0) *ᵥ r)) := by
  have hc (q : FcExpr κ) : ContinuousAt (fun t => q.matrix (A t)) 0 := by
    induction q with
    | const _ => exact continuousAt_const
    | var i => exact (hA i).continuousAt
    | add _ _ h k => exact h.add k
    | mul _ _ h k => exact h.mul k
  induction p with
  | const a =>
    exact ⟨0,fun _ => 0,hasStrictFDerivAt_const _ _,continuousAt_const,
      fun t => by simp [matrix],by simp⟩
  | var i => exact ⟨_,_,hasStrictFDerivAt_apply i b,(hB i).1.continuousAt,(hB i).2,rfl⟩
  | add p q hp hq =>
    obtain ⟨d₁,X,dX,hX,eX,fX⟩ := hp
    obtain ⟨d₂,Y,dY,hY,eY,fY⟩ := hq
    refine ⟨_,fun t => X t + Y t,dX.add dY,hX.add hY,fun t => ?_,?_⟩
    · rw [matrix,matrix, Matrix.add_mul, Matrix.mul_add,smul_add,← eX,← eY]
      abel
    simp only [add_mulVec,dotProduct_add,fX,fY,add_apply]
  | mul p q hp hq =>
    obtain ⟨d₁,X,dX,hX,eX,fX⟩ := hp
    obtain ⟨d₂,Y,dY,hY,eY,fY⟩ := hq
    refine ⟨_,fun t => p.matrix (A t) * Y t + X t * q.matrix (A 0),
      dX.mul dY,((hc p).mul hY).add (hX.mul continuousAt_const),fun t => ?_,?_⟩
    · rw [matrix,matrix,smul_add,← mul_smul_comm,← smul_mul_assoc,← eX,← eY,
        mul_sub,sub_mul,mul_assoc,mul_assoc,mul_assoc]
      abel
    rw [add_mulVec,dotProduct_add,← mulVec_mulVec,← mulVec_mulVec,
      dotProduct_mulVec l (p.matrix (A 0)),(p.eigen hl hr).1,(q.eigen hl hr).2,
      mulVec_smul,smul_dotProduct,dotProduct_smul,fX,fY]
    rfl

end XXZ.Step37
