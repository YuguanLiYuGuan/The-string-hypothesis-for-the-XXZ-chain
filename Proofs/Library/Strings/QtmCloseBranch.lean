import StringsIX.QtmCloseAnalytic
import StringsIX.QtmCloseState

/-! The only spectral input for a product with extra pairs is the
algebraic simplicity of the scalar eigenvalue at zero displacement.
The family below is normalized by the exact G factors, with all
pair arguments kept independent. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
namespace Expansion
variable {n : ℕ} (d : Fin n → ℕ)
variable {η : ℂ} {z : ℝ} {ζ δ : Variables n}

theorem W_affine (η : ℂ) (z : ℝ) (ζ : Variables n) :
    LocalLine.Affine (W d η z ζ) := by
  intro b u h t
  simp only [W,matrix_affine d η z ζ b u h t,smul_add]
  rw [smul_comm _ t]

theorem W_analytic (η : ℂ) (z : ℝ) (ζ : Variables n) (v : Vector (multiplicity d)) :
    AnalyticAt ℂ (fun p : Variables n × Vector (multiplicity d) =>
      W d η z ζ p.1 p.2) (0,v) :=
  (analyticAt_const (v:=(denominator d η ζ)⁻¹)).smul (matrix_analytic d η z ζ v)

theorem W_simple {w : Vector (multiplicity d)}
    (h : LocalLine.Simple (W d η z ζ) (distinguished d) δ w) :
    LocalLine.Simple (matrix d η z ζ) (distinguished d) δ w := by
  have hne : W d η z ζ δ w (distinguished d) ≠ 0 := h.nonzero
  rw [W,Pi.smul_apply,smul_eq_mul] at hne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hne
  refine ⟨h.normalized,hb,?_,?_⟩
  · have he := h.eigen
    rw [W,Pi.smul_apply,smul_eq_mul,← smul_smul] at he
    exact smul_right_injective _ ha he
  intro q hq
  apply h.unique
  simp only [W,Pi.smul_apply,smul_eq_mul,hq,smul_smul]

theorem zero_eigen (h : ∀ i, Pair.Regular (d i) η) (z : ℝ)
    (hg : denominator d η ζ ≠ 0) :
    W d η z ζ 0 (tensor d η) (distinguished d) = character z := by
  rw [W_zero d h z hg,Pi.smul_apply,tensor_one,smul_eq_mul,mul_one]

theorem W_germ (α : Angle) (z : ℝ) (hm : ∀ i, d i < α.s)
    (hg : ∀ i, Good (Q.hyperbolic α.t) (d i+1) (-ζ i))
    (hs : SimpleAtZero (W d α.η z ζ) (distinguished d) (tensor d α.η)) :
    ∃ w : Variables n → Vector (multiplicity d),
      w 0 = tensor d α.η ∧ AnalyticAt ℂ w 0 ∧
      ∀ᶠ b in 𝓝 0, LocalLine.Simple (W d α.η z ζ) (distinguished d) b (w b) := by
  have hr : ∀ i, Pair.Regular (d i) α.η :=
    fun i _ hj => Pair.weights_ne α (hm i) hj
  have hn := denominator_ne d α hg
  have hz := zero_eigen d hr z hn
  exact germ (W_affine d α.η z ζ) (W_analytic d α.η z ζ _)
    (by rw [hz,W_zero d hr z hn]) (by rw [hz]; exact character_ne z) (tensor_one d α.η) hs

structure Eigenline (d : Fin n → ℕ) (α : Angle) (z : ℝ) (ζ : Variables n) where
  w : Variables n → Vector (multiplicity d)
  init : w 0 = tensor d α.η
  analytic : AnalyticAt ℂ w 0
  simple : ∀ᶠ b in 𝓝 0, LocalLine.Simple (W d α.η z ζ) (distinguished d) b (w b)

theorem exists_line (α : Angle) (z : ℝ) (hm : ∀ i, d i < α.s)
    (hg : ∀ i, Good (Q.hyperbolic α.t) (d i+1) (-ζ i))
    (hs : SimpleAtZero (W d α.η z ζ) (distinguished d) (tensor d α.η)) :
    Nonempty (Eigenline d α z ζ) := by
  obtain ⟨w,hw,ha,he⟩ := W_germ d α z hm hg hs
  exact ⟨⟨w,hw,ha,he⟩⟩

namespace Eigenline
variable {d} {α : Angle} (A : Eigenline d α z ζ)

def siteFrame (b : Variables n) := pairFrame d α.η ζ b (A.w b)
def q (D : ℕ) (y : ℂ) (b : Variables n) := (A.siteFrame b).q (Q.hyperbolic α.t) z D y
def value (b : Variables n) := W d α.η z ζ b (A.w b) (distinguished d)

theorem joint (hd : ∀ i, 0 < d i) :
    ∀ᶠ b in 𝓝 0, (A.siteFrame b).Line (Q.hyperbolic α.t) z :=
  A.simple.mono fun _ h => simple_pairs d α hd (W_simple d h)

theorem eigen (hd : ∀ i, 0 < d i) :
    ∀ᶠ b in 𝓝 0, ∀ k y,
      column (Q.hyperbolic α.t) z (A.siteFrame b).ξ (A.siteFrame b).a k y
        (A.siteFrame b).w = A.q (k+1) y b • (A.siteFrame b).w := by
  filter_upwards [A.joint hd] with b hb k y
  exact hb.eigen (Physical.sinh α.t) α.nonzero k y

theorem closure (hd : ∀ i, 0 < d i) :
    ∀ᶠ b in 𝓝 0, ∀ v, 1 ≤ v → v < α.s → ∀ y,
      A.q (α.s+v) y b = A.q (α.s-v) y b +
        2*(-1:ℂ)^(α.p*mass d)*cosh ((α.s:ℂ)*z/2) * A.q v (y+α.s*α.η) b :=
  A.simple.mono fun _ h => closure_pairs d α hd (W_simple d h)

theorem normalized (hd : ∀ i, 0 < d i) (hg : denominator d α.η ζ ≠ 0) (b : Variables n) :
    A.q 2 0 b =
      divisor (multiplicity d) α.η (centers α.η ζ b) (pairs n) 0 *
        denominator d α.η ζ * A.value b := by
  have he := eigenvalue (multiplicity d) (W:=Q.hyperbolic α.t) (fun i => hd i.1) rfl z 0
    (centers α.η ζ b) (pairs n) (distinguished d) (A.w b)
  change A.q 2 0 b = divisor (multiplicity d) α.η (centers α.η ζ b) (pairs n) 0 *
    matrix d α.η z ζ b (A.w b) (distinguished d) at he
  rw [he,value,W,Pi.smul_apply,smul_eq_mul]
  field_simp

end Eigenline

end Expansion
#print axioms XXZ.StringsIX.QtmClose.Expansion.W_simple
#print axioms XXZ.StringsIX.QtmClose.Expansion.W_germ
#print axioms XXZ.StringsIX.QtmClose.Expansion.exists_line
#print axioms XXZ.StringsIX.QtmClose.Expansion.Eigenline.joint
#print axioms XXZ.StringsIX.QtmClose.Expansion.Eigenline.eigen
#print axioms XXZ.StringsIX.QtmClose.Expansion.Eigenline.closure
#print axioms XXZ.StringsIX.QtmClose.Expansion.Eigenline.normalized
end XXZ.StringsIX.QtmClose
end
