import XXZ.PhaseFourHardySpace
import XXZ.PhaseFourHardyEval

/-! The functional evaluating the jet is bounded for each physical
unit eigenvector. The covering degree enters only through R^d. -/
noncomputable section
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder
namespace XXZ.Step65.Hardy
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {J M S : H →L[ℂ] H}

open Matrix Step37
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
namespace Sections
variable (s : Sections H ι) {X : κ → H →L[ℂ] H} {A : κ → Matrix ι ι ℂ}

structure Action (s : Sections H ι) (X : Op) (A : Matrix ι ι ℂ) : Prop where
  symm : s.form * X = star X * s.form
  preserve : ∀ y ∈ s.P, X y ∈ s.P
  shift : ∀ y, X (s.up y) = s.up (X y)
  value : ∀ y ∈ s.P, s.read (X y) = A *ᵥ s.read y

variable {s : Sections H ι} {x : H} {b : κ → ℂ}

omit [Fintype κ] [DecidableEq κ] in
theorem on_center (ha : ∀ i, s.Action (X i) (A i)) (hx : x ∈ s.P)
    (hl : ∀ i, star (s.read x) ᵥ* A i = b i • star (s.read x)) :
    ∀ i, Acts (X i) s.up s.P (s.test x) (b i) := by
  intro i y hy
  have h := ha i
  refine ⟨h.preserve y hy,h.shift y,?_⟩
  change ⟪x,s.form (X i y)⟫ = b i*⟪x,s.form y⟫
  rw [s.center _ hx _ (h.preserve _ hy),s.center _ hx _ hy,h.value _ hy,
    dotProduct_mulVec,hl,smul_dotProduct,smul_eq_mul]

omit [Fintype κ] [DecidableEq κ] in
theorem right (ha : ∀ i, s.Action (X i) (A i)) (hx : x ∈ s.P)
    (hr : ∀ i, A i *ᵥ s.read x = b i • s.read x) (i : κ) :
    ∃ y ∈ s.P, X i x = b i • x + s.up y := by
  have hn : X i x - b i • x ∈ s.N := by
    apply (s.vanish _ (s.P.sub_mem ((ha i).preserve _ hx) (s.P.smul_mem _ hx))).mp
    rw [map_sub,map_smul,(ha i).value _ hx,hr,sub_self]
  obtain ⟨y,hy,he⟩ := s.divide _ hn
  exact ⟨y,hy,by rw [he,add_sub_cancel]⟩

set_option maxHeartbeats 800000 in
theorem per_entry {r : ι → ℂ} (hv : star r ⬝ᵥ r = 1) (ha : ∀ i, s.Action (X i) (A i))
    (hr : ∀ i, A i *ᵥ r = b i • r) (hl : ∀ i, star r ᵥ* A i = b i • star r)
    (F : κ → FcExpr κ) (k : κ) {R : ℝ} {K : κ → ℝ} (hR : 0 < R)
    (he : ∀ j f, act X (F j) f = (Pi.single k (-(R:ℂ)) : κ → ℂ) j • s.up f)
    (hf : ∀ j, (F j).eval b = 0) (hb : ∀ j, ‖X j‖ ≤ K j) (hb' : ∀ j, ‖b j‖ ≤ K j) :
    ∃ y, fderiv ℂ (fcValues F) b y = Pi.single k 1 ∧ ∀ j, ‖y j‖ ≤ 2*K j/R := by
  obtain ⟨f,hg,hv',hh⟩ := s.good r
  have hfo : s.test f f = 1 := (s.center _ hg _ hg).trans (by rwa [hv'])
  subst r
  choose v hm hn using right ha hg hr
  choose D hD w _ hE hW using fun i => first (on_center ha hg hl) hm hn (F i)
  have hh' : HasStrictFDerivAt (fcValues F) (ContinuousLinearMap.pi D) b :=
    hasStrictFDerivAt_pi.mpr hD
  refine ⟨(-(R:ℂ))⁻¹ • (s.test f ∘ v),?_,?_⟩
  · rw [hh'.hasFDerivAt.fderiv,map_smul]
    funext i
    rw [Pi.smul_apply,ContinuousLinearMap.pi_apply,←hW]
    have ht := hE i
    rw [he,hf,zero_smul,zero_add,←map_smul] at ht
    rw [←s.left.injective ht,map_smul,hfo,smul_eq_mul,smul_eq_mul,mul_one]
    have h : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    by_cases hk : i = k <;> simp [hk,h]
  · intro i
    rw [Pi.smul_apply,norm_smul,norm_inv,norm_neg,Complex.norm_real,
      Real.norm_of_nonneg hR.le,←div_eq_inv_mul]
    exact div_le_div_of_nonneg_right ((s.estimate hh hfo (ha i).symm (hn i)).trans
      (by linarith [hb i,hb' i])) hR.le

theorem diagonal {r : ι → ℂ} (hv : star r ⬝ᵥ r = 1) (ha : ∀ i, s.Action (X i) (A i))
    (hr : ∀ i, A i *ᵥ r = b i • r) (hl : ∀ i, star r ᵥ* A i = b i • star r)
    (F : κ → FcExpr κ) (k : κ) {R K : ℝ} (hR : 0 < R)
    (he : ∀ j f, act X (F j) f = (Pi.single k (-(R:ℂ)) : κ → ℂ) j • s.up f)
    (hf : ∀ j, (F j).eval b = 0) (hb : ∀ j, ‖X j‖ ≤ K) (hb' : ∀ j, ‖b j‖ ≤ K) :
    ∃ y, fderiv ℂ (fcValues F) b y = Pi.single k 1 ∧ ∀ j, ‖y j‖ ≤ 2*K/R :=
  per_entry (K:=fun _ => K) hv ha hr hl F k hR he hf hb hb'

end Sections
end XXZ.Step65.Hardy
end
