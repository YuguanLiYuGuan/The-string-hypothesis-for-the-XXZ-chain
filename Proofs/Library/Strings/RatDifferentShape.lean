import StringsIX.RatDifferentEndpoint
import StringsIX.RatDifferentRow
import StringsIX.RatDifferentSpecialize

/-! The later and earlier rows are centered separately, then put
in a common complex coordinate δ. Their four endpoint factors are
written with indices 0, v, D, d. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}

structure Shape where
  u : ℕ
  v : ℕ
  hu : 0 < u
  hv : 0 < v
  phase : ℝ
  scale : ℂ
  hscale : scale ≠ 0

namespace Shape
open Impurity
variable {W : Q.Weights}

def D (s : Shape) := s.u+s.v
def d (s : Shape) := s.D+s.v
def center (s : Shape) (η : ℂ) := I*s.phase-s.d*η
theorem v_lt (s : Shape) : s.v < s.D := by unfold D; have := s.hu;omega
theorem D_lt (s : Shape) : s.D < s.d := by unfold d;have := s.hv;omega

def regular (s : Shape) (W : Q.Weights) (z : ℂ) :=
  clean W 0 z ∧ clean W s.v z ∧ clean W s.D z ∧ clean W s.d z

theorem regular_often (s : Shape) (hw : W.s W.η ≠ 0) :
    ∀ᶠ z in codiscrete ℂ, s.regular W z := by
  have h (k : ℤ) : ∀ᶠ z in codiscrete ℂ, clean W k z :=
    (endpoint_away hw (-(2*k*W.η))).mono fun z hz => by rwa [clean,sub_eq_add_neg]
  exact (h 0).and ((h s.v).and ((h s.D).and (h s.d)))

variable (s : Shape) (J : Impurity W.η)

def N (z : ℂ) := cross (J.F s.v s.D z) (J.Fb s.v s.D z) (J.F s.D s.d z) (J.Fb s.D s.d z)
    (J.F 0 s.d z) (J.Fb 0 s.d z) (J.F 0 s.v z) (J.Fb 0 s.v z) / s.scale

def R (z : ℂ) := J.F s.v s.D z * J.F s.D s.d z * (J.F 0 s.d z * J.F 0 s.v z)

def formula : J.RowFormula s.v s.D s.d (s.N J) (s.R J) where
  scale := s.scale
  denominator := Eventually.of_forall fun _ => rfl
  numerator := Eventually.of_forall fun _ => mul_div_cancel₀ _ s.hscale

def Realizes (T : ℝ → ℝ) :=
  ∀ x : ℝ, s.regular W ((x:ℂ)+s.center W.η) →
    s.N J ((x:ℂ)+s.center W.η) = T x * s.R J ((x:ℂ)+s.center W.η)

variable {s J}

theorem analytic (h : J.Endpoints) {z : ℂ} (hs : s.regular W z) :
    AnalyticAt ℂ (s.N J) z ∧ AnalyticAt ℂ (s.R J) z := by
  have h₁ := h.pair (show (s.v:ℤ) ≤ s.D by exact_mod_cast s.v_lt.le) hs.2.1 hs.2.2.1
  have h₂ := h.pair (show (s.D:ℤ) ≤ s.d by exact_mod_cast s.D_lt.le) hs.2.2.1 hs.2.2.2
  have h₃ := h.pair (show (0:ℤ) ≤ s.d by omega) hs.1 hs.2.2.2
  have h₄ := h.pair (show (0:ℤ) ≤ s.v by omega) hs.1 hs.2.1
  constructor
  · exact ((((h₁.2.mul h₂.1).sub (h₁.1.mul h₂.2)).mul (h₃.1.mul h₄.1)).add
      (((h₃.2.mul h₄.1).sub (h₃.1.mul h₄.2)).mul (h₁.1.mul h₂.1))).div
        analyticAt_const s.hscale
  exact (h₁.1.mul h₂.1).mul (h₃.1.mul h₄.1)

theorem shifted_nonzero (h : J.Endpoints) (hw : W.s W.η ≠ 0) (hs : s.regular W c) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), s.R J (z+c) ≠ 0 := by
  have hn (i j : ℕ) (hij : i < j) (hi : clean W i c) (hj : clean W j c) :
      ∀ᶠ z in 𝓝[≠] (0:ℂ), J.F i j (z+c) ≠ 0 := by
    have hf := (h.pair (show (i:ℤ) ≤ j by exact_mod_cast hij.le) hi hj).1
    have ha : AnalyticAt ℂ (fun z => J.F i j (z+c)) 0 :=
      (show AnalyticAt ℂ (J.F i j) (0+c) by simpa using hf).comp (f:=fun w => w+c) (x:=0)
        (analyticAt_id.add analyticAt_const)
    exact ha.meromorphicAt.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      ((h.global hw).nontrivial_shift hij c)
  filter_upwards [hn s.v s.D s.v_lt hs.2.1 hs.2.2.1,hn s.D s.d s.D_lt hs.2.2.1 hs.2.2.2,
    hn 0 s.d (s.hv.trans (s.v_lt.trans s.D_lt)) hs.1 hs.2.2.2,hn 0 s.v s.hv hs.1 hs.2.1]
    with z ha hb hx hy
  exact mul_ne_zero (mul_ne_zero ha hb) (mul_ne_zero hx hy)

theorem constant_nonzero (s : Shape) {t : ℝ} (h : J.Constant t) (ht : 0 ≤ t) (z : ℂ) :
    s.R J z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (h.nonzero ht s.v_lt z) (h.nonzero ht s.D_lt z))
    (mul_ne_zero (h.nonzero ht (s.hv.trans (s.v_lt.trans s.D_lt)) z) (h.nonzero ht s.hv z))

end Shape

#print axioms XXZ.AnnalsGibbs.Distinct.Shape.regular_often
#print axioms XXZ.AnnalsGibbs.Distinct.Shape.formula
#print axioms XXZ.AnnalsGibbs.Distinct.Shape.analytic
#print axioms XXZ.AnnalsGibbs.Distinct.Shape.shifted_nonzero
#print axioms XXZ.AnnalsGibbs.Distinct.Shape.constant_nonzero
end XXZ.AnnalsGibbs.Distinct
end
