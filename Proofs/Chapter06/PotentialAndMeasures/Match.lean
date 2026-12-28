import AFYFused
import Bridge.SixChainPos

/-! Keep the quotient as a germ, even if the Baxter sum has a removable singularity. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory XXZ.AnnalsGibbs.TBA.Inv
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {R : Regime} {E : Set ℝ} {e : Bdry} {L m u v : ℕ} {r : Fin m → ℂ ⊕ R.E}
  {F : ℕ → ℕ → ℂ → ℂ} {x : ℝ}

theorem Off.ordinary_germ (O : Off R E)
    (hF : HolExt ((e.toEnds L).h R.s R.c (R.t * Complex.I) L) (R.Q r) R.t E F)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (t' : ℝ) (hx : x ∉ E) :
    rowPsi R e L (R.Q r) t' u v =ᶠ[𝓝[≠] (x:ℂ)] fun w =>
      Har.PsiO ((e.toEnds L).h R.s R.c (R.t * Complex.I) L) F u v
        (w - ((t' + 2*v*R.t:ℝ):ℂ) * Complex.I) := by
  rw [rowPsi_eq]
  let t := -(t' + 2*v*R.t)
  filter_upwards [(O.near _ L r hF (show v < u+v by omega) t hx).2,
    (O.near _ L r hF (show 0 < u+2*v by omega) t hx).2,
    (O.near _ L r hF (show u+v+1 < u+2*v+1 by omega) t hx).2,
    (O.near _ L r hF (show 0 < v by omega) t hx).2] with w h₁ h₂ h₃ h₄
  have ha : w - ((t' + 2*v*R.t:ℝ):ℂ) * Complex.I = w + (t:ℂ) * Complex.I := by
    rw [show t = -(t' + 2*v*R.t) from rfl, Complex.ofReal_neg,neg_mul,sub_eq_add_neg]
  unfold rowE Har.PsiO
  rw [ha, h₁,h₂,h₃,h₄]

theorem Off.terminal_germ (O : Off R E)
    (hF : HolExt ((e.toEnds L).h R.s R.c (R.t * Complex.I) L) (R.Q r) R.t E F)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (t' : ℝ) (ω : ℂ) (hx : x ∉ E) :
    endPsi R e L (R.Q r) ω t' u v =ᶠ[𝓝[≠] (x:ℂ)] fun w =>
      Har.PsiT ω F u v (w - (t':ℂ) * Complex.I) := by
  rw [endPsi_eq]
  filter_upwards [(O.near _ L r hF (show 0 < u by omega) (-t') hx).2,
    (O.near _ L r hF (show u < u+v by omega) (-t') hx).2] with w h₁ h₂
  have ha : w - (t':ℂ) * Complex.I = w + ((-t':ℝ):ℂ) * Complex.I := by
    rw [Complex.ofReal_neg,neg_mul,sub_eq_add_neg]
  unfold endE Har.PsiT
  rw [ha,h₁,h₂]

/-- Numerator and denominator at a common spectral parameter. -/
structure QuotientTerms (d : ℕ) where
  num : Fin d → ℂ → ℂ
  den : Fin d → ℂ → ℂ

namespace QuotientTerms
variable {d : ℕ}

def ratio (T : QuotientTerms d) (z : ℂ) : ℂ :=
  (∏ j, T.num j z) / (∏ j, T.den j z)

def ordinary (h : ℕ → ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (u v : ℕ) : QuotientTerms 3 :=
  ⟨![F v (u+v), F 0 (u+2*v), F (u+v+1) (u+2*v+1)],
   ![h (u+v), h (u+2*v), F 0 v]⟩

def terminal (ω : ℂ) (F : ℕ → ℕ → ℂ → ℂ) (u v : ℕ) : QuotientTerms 1 :=
  ⟨![fun z => ω * F 0 u z], ![F u (u+v)]⟩

@[simp] theorem ordinary_ratio (h : ℕ → ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (u v : ℕ) :
    (ordinary h F u v).ratio = Har.PsiO h F u v := by
  funext z
  simp [ordinary,ratio,Har.PsiO,Fin.prod_univ_three]

@[simp] theorem terminal_ratio (ω : ℂ) (F : ℕ → ℕ → ℂ → ℂ) (u v : ℕ) :
    (terminal ω F u v).ratio = Har.PsiT ω F u v := by
  funext z
  simp [terminal,ratio,Har.PsiT]

def ScaledAt (T W : QuotientTerms d) (z y : ℂ) : Prop :=
  ∃ w : ℂ, w ≠ 0 ∧ (∀ j, W.num j y = w * T.num j z) ∧
    ∀ j, W.den j y = w * T.den j z

theorem ScaledAt.ratio_eq {T W : QuotientTerms d} {z y : ℂ} (h : T.ScaledAt W z y) :
    T.ratio z = W.ratio y := by
  obtain ⟨w,hw,ha,hb⟩ := h
  simp only [ratio,ha,hb,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,mul_div_mul_left _ _ (pow_ne_zero _ hw)]

end QuotientTerms
#print axioms Off.ordinary_germ
#print axioms Off.terminal_germ
#print axioms QuotientTerms.ordinary_ratio
#print axioms QuotientTerms.terminal_ratio
#print axioms QuotientTerms.ScaledAt.ratio_eq
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
