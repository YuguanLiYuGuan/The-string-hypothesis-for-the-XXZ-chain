import StringsIX.QtmCloseExtra

/-! A sufficient condition for simplicity in terms of the powers
of the actual operator at zero displacement. The projection removes
the scalar vector using its distinguished coordinate. No rate of
decay and no bound on derivatives of the family are needed here. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
namespace Expansion
open LocalLine

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {C : E → (I → ℂ) → I → ℂ} {x : I} {v : I → ℂ} {ρ : ℂ}

def projection (x : I) (v q : I → ℂ) : I → ℂ := q - q x • v

def quotient (C : (I → ℂ) → I → ℂ) (ρ : ℂ) (x : I) (v q : I → ℂ) :=
  ρ⁻¹ • projection x v (C q)

theorem projection_sum (hv : v x = 1) (q : I → ℂ) (a b : ℂ) :
    projection x v (a • q + b • v) = a • projection x v q := by
  funext i
  simp only [projection,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv]
  ring

theorem quotient_fixed (h : Affine C) (he : C 0 v = ρ • v) (hn : ρ ≠ 0)
    (hv : v x = 1) {q : I → ℂ} {t : ℂ} (hq : C 0 q = ρ • q + t • v) :
    quotient (C 0) ρ x v (projection x v q) = projection x v q := by
  have hc : C 0 (projection x v q) = ρ • q + (t+(-q x)*ρ) • v := by
    rw [projection,sub_eq_add_neg,←neg_smul,h 0 q v (-q x),hq,he,smul_smul,
      add_assoc,←add_smul]
  rw [quotient,hc,projection_sum hv,smul_smul,inv_mul_cancel₀ hn,one_smul]

theorem projected_zero (h : Affine C) (he : C 0 v = ρ • v) (hn : ρ ≠ 0)
    (hv : v x = 1)
    (hd : ∀ q i, Tendsto (fun l : ℕ => (quotient (C 0) ρ x v)^[l] q i) atTop (𝓝 0))
    {q : I → ℂ} {t : ℂ} (hq : C 0 q = ρ • q + t • v) : q = q x • v := by
  have hf := quotient_fixed h he hn hv hq
  have hz : projection x v q = 0 := by
    funext i
    have ha := hd (projection x v q) i
    have hl (l : ℕ) : (quotient (C 0) ρ x v)^[l] (projection x v q) = projection x v q :=
      Function.iterate_fixed hf l
    simp only [hl] at ha
    exact tendsto_nhds_unique tendsto_const_nhds ha
  exact sub_eq_zero.mp hz

theorem simple_of_decay (h : Affine C) (he : C 0 v = ρ • v) (hn : ρ ≠ 0)
    (hv : v x = 1)
    (hd : ∀ q i, Tendsto (fun l : ℕ => (quotient (C 0) ρ x v)^[l] q i) atTop (𝓝 0)) :
    SimpleAtZero C x v := by
  intro q hq
  have hρ : C 0 v x = ρ := by rw [he,Pi.smul_apply,smul_eq_mul,hv,mul_one]
  rw [hρ] at hq
  let u := C 0 q - ρ • q
  have hu : C 0 u = ρ • u + (0:ℂ) • v := by rw [zero_smul,add_zero]; exact hq
  have hp : C 0 q - ρ • q = u x • v := projected_zero h he hn hv hd hu
  exact projected_zero h he hn hv hd (t:=u x) (sub_eq_iff_eq_add'.mp hp)

namespace Extra
variable {n m : ℕ} {α : Angle} {u : ℂ} {z : ℝ}

def reduced (n m : ℕ) (α : Angle) (z : ℝ) (u : ℂ) :=
  quotient (W (size n m) α.η z (center n u) 0) (character z) (distinguished (size n m))
    (tensor (size n m) α.η)

theorem simple (hms : m < α.s) (hu : u.re ≠ 0)
    (hd : ∀ q i, Tendsto (fun l : ℕ => (reduced n m α z u)^[l] q i) atTop (𝓝 0)) :
    SimpleAtZero (W (size n m) α.η z (center n u))
      (distinguished (size n m)) (tensor (size n m) α.η) := by
  have hr : ∀ i, Pair.Regular (size n m i) α.η :=
    fun i _ hj => Pair.weights_ne α (bounded n hms i) hj
  have hg := denominator_ne (size n m) α (good α n m hu)
  exact simple_of_decay (W_affine _ _ _ _) (W_zero _ hr z hg) (character_ne z)
    (tensor_one _ _) hd

theorem closure_of_decay (hm : 0 < m) (hms : m < α.s) (hu : u.re ≠ 0)
    (hd : ∀ q i, Tendsto (fun l : ℕ => (reduced n m α z u)^[l] q i) atTop (𝓝 0)) :
    ∃ A : Line n m α z u, A.value 0 = 2*cosh ((z:ℂ)/2) ∧
      ∀ᶠ b in 𝓝 0, (∀ x, numberDown x ≠ n+m → (A.siteFrame b).w x = 0) ∧
      ∀ v, 1 ≤ v → v < α.s → ∀ y,
      A.q (α.s+v) y b = A.q (α.s-v) y b +
        2*(-1:ℂ)^(α.p*(n+m))*cosh ((α.s:ℂ)*z/2) * A.q v (y+α.s*α.η) b :=
  Extra.closure hm hms hu (Extra.simple hms hu hd)

end Extra

end Expansion
#print axioms XXZ.StringsIX.QtmClose.Expansion.projection_sum
#print axioms XXZ.StringsIX.QtmClose.Expansion.quotient_fixed
#print axioms XXZ.StringsIX.QtmClose.Expansion.projected_zero
#print axioms XXZ.StringsIX.QtmClose.Expansion.simple_of_decay
#print axioms XXZ.StringsIX.QtmClose.Expansion.Extra.simple
#print axioms XXZ.StringsIX.QtmClose.Expansion.Extra.closure_of_decay
end XXZ.StringsIX.QtmClose
end
