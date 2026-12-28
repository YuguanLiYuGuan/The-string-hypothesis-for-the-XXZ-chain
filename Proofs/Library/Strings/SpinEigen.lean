import StringsIX.SpinFlip
import AnnalsGibbs.FactorPhysical
import AnnalsGibbs.OpBasisPhysical

/-! Obtain the opposite magnetization Q on the same eigenline after
spin reversal. No separate existence or simplicity assumption is used. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Reversal
open Matrix Complex
variable {L M N : ℕ} {l : List (Fin L)}
set_option maxHeartbeats 950000

theorem reversed {j k : Type} [Fintype j] [Fintype k] (e : j ≃ k)
    {A : ℂ → Matrix j j ℂ} {B : ℂ → Matrix k k ℂ} {c : ℂ}
    (h : ∀ u x y, B u (e x) (e y) = c * A u x y)
    {f : ℂ → ℂ} {w : j → ℂ} (hw : w ≠ 0) (he : ∀ u, A u *ᵥ w = f u • w) :
    ∃ v : k → ℂ, v ≠ 0 ∧ ∀ u, B u *ᵥ v = (c * f u) • v := by
  refine ⟨fun y => w (e.symm y),fun hn => hw ?_,fun u => ?_⟩
  · funext x
    simpa using congrFun hn (e x)
  funext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [Pi.smul_apply,smul_eq_mul,e.symm_apply_apply,mul_assoc]
  have hx : f u * w x = (A u *ᵥ w) x := by rw [he]; rfl
  rw [hx,mulVec,mulVec,dotProduct,dotProduct,Finset.mul_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun y => ?_
  rw [h,e.symm_apply_apply,mul_assoc]

theorem twist_neg (φ : ℝ) : twist (-φ) = (twist φ)⁻¹ := by
  rw [twist,twist,ofReal_neg,mul_neg,exp_neg]

theorem ratio_neg (a g : ℝ) : Open.ratio a (-g) = -Open.ratio a g := by
  simp [Open.ratio,neg_div]

theorem dual_periodic (hl : l.Nodup) (hall : ∀ j, j ∈ l) (h : N+M=L)
    (t φ : ℝ) {f : ℂ → ℂ} {w : Sector L M → ℂ} (hw : w ≠ 0)
    (he : ∀ u, transfer M l (I*t) 0 (twist φ) u *ᵥ w = f u • w) :
    ∃ q, (Q.periodic L N sinh cosh (fun u => f u / twist φ) (I*t) (twist φ)⁻¹).RealSolution q := by
  have hz : twist φ ≠ 0 := exp_ne_zero _
  obtain ⟨v,hv,hve⟩ := reversed (flip h)
    (B:=transfer N l (I*t) 0 (twist φ)⁻¹)
    (c:=(twist φ)⁻¹) (A:=transfer M l (I*t) 0 (twist φ))
    (periodic h l _ 0 hz) hw he
  rw [← twist_neg] at hve ⊢
  exact physical_periodic hl hall t (-φ) hv (τ:=fun u => f u / twist φ)
    (fun u => by simpa [twist_neg,div_eq_mul_inv,mul_comm] using hve u)

theorem dual_ends (hl : l.Nodup) (hall : ∀ j, j ∈ l) (h : N+M=L)
    (t g d : ℝ) {f : ℂ → ℂ} {w : Sector L M → ℂ} (hw : w ≠ 0)
    (he : ∀ u, Open.transfer M l (I*t) 0 (Open.ratio t g) (Open.ratio t d) u *ᵥ w = f u • w) :
    ∃ q, (Q.openEnds L N sinh cosh f (I*t) (-g) (-d)).RealSolution q := by
  obtain ⟨v,hv,hve⟩ := reversed (flip h)
    (B:=Open.transfer N l (I*t) 0 (-Open.ratio t g) (-Open.ratio t d))
    (c:=1) (A:=Open.transfer M l (I*t) 0 (Open.ratio t g) (Open.ratio t d))
    (fun u x y => by rw [ends,one_mul]) hw he
  exact Open.physical_open hl hall t (-g) (-d) hv
    (fun u => by simpa [ratio_neg] using hve u)

#print axioms reversed
#print axioms dual_periodic
#print axioms dual_ends
end XXZ.AnnalsGibbs.Q.Generic.ABA.Reversal
end
