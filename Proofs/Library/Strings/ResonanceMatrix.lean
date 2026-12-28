import StringsIX.ResonanceScalar
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The matrix calculation of Lemma 5.4. All operators are differentiated
in fixed coordinates. No derivative of a chosen diagonalizer is assumed
to vanish. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open Filter Matrix
open scoped Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eigen_deriv {M : ℂ → Matrix ι ι ℂ} {U : Matrix ι ι ℂ}
    {b : ℂ → ι → ℂ} {x : ι → ℂ} {l : ℂ → ℂ} {μ : ℂ}
    (hM : ∀ i j, HasDerivAt (fun z => M z i j) (U i j) 0)
    (hb : ∀ j, HasDerivAt (fun z => b z j) (x j) 0)
    (hl : HasDerivAt l μ 0)
    (hs : M 0 = l 0 • 1)
    (he : ∀ᶠ z in 𝓝 0, M z *ᵥ b z = l z • b z) : U *ᵥ b 0 = μ • b 0 := by
  ext i
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hM i j).mul (hb j))
  have hh := (hl.mul (hb i)).congr_of_eventuallyEq
    (f₁ := fun z => (M z *ᵥ b z) i) (he.mono fun z hz => congrFun hz i)
  have hx := h.unique hh
  simp only [Finset.sum_add_distrib] at hx
  change (U *ᵥ b 0) i + (M 0 *ᵥ x) i = _ at hx
  rw [hs, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at hx
  exact add_right_cancel hx

def N (A B C A' C' U : Matrix ι ι ℂ) (h hs ω J ν m : ℂ) : Matrix ι ι ℂ :=
  ((h*hs)⁻¹ • (A*B)) * (U - ((1+m)*J/2+ν) • 1 - (ω/h) • C') +
  ((h*hs)⁻¹ • (B*A')) * (1 + (ω/h) • C)

theorem eval {A B C A' C' U : Matrix ι ι ℂ} {x : ι → ℂ}
    {a b c a' c' μ h hs ω J ν m P : ℂ}
    (hA : A *ᵥ x = a • x) (hB : B *ᵥ x = b • x)
    (hC : C *ᵥ x = c • x) (hA' : A' *ᵥ x = a' • x)
    (hC' : C' *ᵥ x = c' • x) (hU : U *ᵥ x = μ • x)
    (he : a * (μ - ((1+m)*J/2 + ν) - ω*c'/h) = (1-m)*a*P - a'*(1 + ω*c/h)) :
    N A B C A' C' U h hs ω J ν m *ᵥ x = ((1-m)*(a*b/(h*hs))*P) • x := by
  rw [← combine (Hs:=hs) he b]
  unfold N
  simp only [add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,
    hU,hC',hC,hA',hA,hB,mulVec_smul,mulVec_sub,mulVec_add]
  ext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,div_eq_mul_inv]
  ring

theorem resonance {κ : Type} {x : κ → ι → ℂ} (hx : Submodule.span ℂ (Set.range x) = ⊤)
    {T : Matrix ι ι ℂ} {p P : κ → ℂ} (m : ℂ) (hm : m = 1)
    (he : ∀ i, T *ᵥ x i = ((1-m) * p i * P i) • x i) : T = 0 := by
  have hz : T.mulVecLin = 0 := by
    apply LinearMap.ext_on hx
    rintro _ ⟨i,rfl⟩
    rw [mulVecLin_apply,he,hm]
    simp
  apply Matrix.mulVec_injective
  funext v
  change T.mulVecLin v = _
  rw [hz,LinearMap.zero_apply,zero_mulVec]

#print axioms eigen_deriv
#print axioms eval
#print axioms resonance
end XXZ.StringsIX.Resonance
end
