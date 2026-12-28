import XXZ.PhaseFourHardyMat

/-! Restricting an ordered matrix expression to the cyclic invariants.
There is no need to invert the joint eigenvector matrix on the circle. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)


local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {ι : Type} [Fintype ι]
local notation "F" => EuclideanSpace ℂ ι
local notation "Mat" => F →L[ℂ] F

open scoped Matrix.Norms.Operator
open Matrix Metric
variable [DecidableEq ι]
local notation "ρ" => Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)
variable {R : ℝ} {A : ℂ → Matrix ι ι ℂ}

open Step37
variable {κ : Type} {Q : Loop (EuclideanSpace ℂ ι) →L[ℂ] Loop (EuclideanSpace ℂ ι)}
variable {X : κ → invariants Q →L[ℂ] invariants Q}
  {Y : ℂ → κ → Matrix ι ι ℂ}

theorem act_ae (h : ∀ j (x : invariants Q),
    ∀ᵐ t ∂μ, (X j x).val t = ρ (Y (z R t) j) (x.val t)) (p : FcExpr κ) (x : invariants Q) :
    ∀ᵐ t ∂μ, (act X p x).val t = ρ (p.matrix (Y (z R t))) (x.val t) := by
  induction p generalizing x with
  | const c =>
    filter_upwards [Lp.coeFn_smul c x.val] with t ht
    rw [FcExpr.matrix,map_smul,map_one]
    exact ht
  | var j => exact h j x
  | add p q hp hq =>
    filter_upwards [Lp.coeFn_add (act X p x).val (act X q x).val,hp x,hq x] with t ht hp' hq'
    refine ht.trans ?_
    rw [Pi.add_apply,hp',hq',FcExpr.matrix,map_add,add_apply]
  | mul p q hp hq =>
    filter_upwards [hp (act X q x),hq x] with t h₁ h₂
    refine h₁.trans ?_
    rw [h₂,FcExpr.matrix,map_mul]
    rfl

theorem act_one (h : ∀ j (x : invariants Q),
    ∀ᵐ t ∂μ, (X j x).val t = ρ (Y (z R t) j) (x.val t)) {d : ℕ}
    {p : FcExpr κ} {b : ℂ} (he : ∀ t, p.matrix (Y t) = (b * t^d) • 1)
    {U : invariants Q →L[ℂ] invariants Q} (hu : ∀ x, (U x).val = shift d x.val)
    (x : invariants Q) : act X p x = (b*(R:ℂ)^d) • U x := by
  apply Subtype.ext
  change (act X p x).val = (b*(R:ℂ)^d) • (U x).val
  rw [hu]
  apply Lp.ext
  filter_upwards [act_ae h p x,Lp.coeFn_smul (b*(R:ℂ)^d) (shift d x.val), shift_ae d x.val]
    with t hp h₁ h₂
  rw [hp,h₁,Pi.smul_apply,h₂,←mul_smul,he,map_smul,map_one,smul_apply]
  have hz : z R t ^ d = (R:ℂ)^d * fourier d t := by rw [z,mul_pow,pow_fourier]
  rw [hz,←mul_assoc]
  rfl

end XXZ.Step65.Hardy
end
