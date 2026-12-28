import StringsIX.RatDifferentImpurity
import StringsIX.RatDifferentChain
import StringsIX.RatDifferentContinuation

/-! Differentiating the four-factor quotient F_{v,D} F_{0,d} /
(F_{D,d} F_{0,v}). Work with cross products before continuation. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {η : ℂ} {d v D : ℕ} {N R : ℂ → ℂ}

def cross (m m' n n' x x' y y' : ℂ) : ℂ :=
  (m'*n-m*n')*(x*y)+(x'*y-x*y')*(m*n)

theorem cross_eq (m m' n n' x x' y y' : ℂ) :
    cross m m' n n' x x' y y' =
      (m'*x+m*x')*(n*y) - (m*x)*(n'*y+n*y') := by
  unfold cross
  ring

theorem cross_scaled (m m' n n' x x' y y' C H : ℂ) (hm : m ≠ 0) (hn : n ≠ 0) :
    cross m m' n n' (C*x) (C*(x'+H*x)) (C*y) (C*(y'+H*y)) =
      (m*n*C^2)*(x'*y-x*y'+(m'/m-n'/n)*(x*y)) := by
  have he : m'*n - m*n' = m*n*(m'/m - n'/n) := by field_simp
  rw [cross,he]
  ring

theorem cross_div (m m' n n' x x' y y' : ℂ)
    (hm : m ≠ 0) (hn : n ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    cross m m' n n' x x' y y' =
      (x'/x-y'/y+(m'/m-n'/n))*(m*n*(x*y)) := by
  unfold cross
  field_simp
  ring

namespace Impurity
variable (I : Impurity η)

def offset (v D d : ℕ) (z : ℂ) :=
  I.Fb v D z / I.F v D z - I.Fb D d z / I.F D d z

theorem offset_meromorphic (hv : 0 < v) (hD : v < D) (hd : D < d) :
    MeromorphicAt (I.offset v D d) 0 :=
  ((I.analytic_b v D (by omega) (by omega) (by omega)).meromorphicAt.div
    (I.analytic v D (by omega) (by omega) (by omega)).meromorphicAt).sub
      ((I.analytic_b D d (by omega) (by omega) (by omega)).meromorphicAt.div
        (I.analytic D d (by omega) (by omega) (by omega)).meromorphicAt)

/-- N/R represents the new density. The scale is 4πgσ. -/
structure RowFormula (I : Impurity η) (v D d : ℕ) (N R : ℂ → ℂ) where
  scale : ℂ
  denominator : ∀ᶠ z in 𝓝[≠] (0:ℂ),
    R z = I.F v D z * I.F D d z * (I.F 0 d z * I.F 0 v z)
  numerator : ∀ᶠ z in 𝓝[≠] (0:ℂ),
    scale * N z = cross (I.F v D z) (I.Fb v D z) (I.F D d z) (I.Fb D d z)
      (I.F 0 d z) (I.Fb 0 d z) (I.F 0 v z) (I.Fb 0 v z)

/-- At a real point x, the first-row formula uses δ = x - η. -/
structure FirstRow (I : Impurity η) (f g : ℂ → ℂ) (hm : MeromorphicAt (f-g) 0) where
  U : Set ℂ
  connected : IsPreconnected U
  puncture : U ∈ 𝓝[≠] (0:ℂ)
  analytic : AnalyticOnNhd ℂ (I.form (f-g) hm 2).residual U
  x : ℝ
  density : ℝ → ℝ
  positive : 0 < density x
  scale : ℂ
  nonzero : scale ≠ 0
  mem : (x:ℂ)-η ∈ U
  left : I.F (-1) 2 ((x:ℂ)-η) ≠ 0
  right : I.F 1 2 ((x:ℂ)-η) ≠ 0
  equation : let z := (x:ℂ)-η
    I.Fb (-1) 2 z / I.F (-1) 2 z + f z - (I.Fb 1 2 z / I.F 1 2 z + g z) = scale * density x

variable {I} {hm : MeromorphicAt (f-g) 0}

def FirstRow.initial (h : I.FirstRow f g hm) : Form.Initial (I.form (f-g) hm 2) where
  domain := h.U
  connected := h.connected
  puncture := h.puncture
  analytic := h.analytic
  point := (h.x:ℂ)-η
  mem := h.mem
  density := h.density h.x
  positive := h.positive
  scale := I.F (-1) 2 ((h.x:ℂ)-η) * I.F 1 2 ((h.x:ℂ)-η) * h.scale
  nonzero := mul_ne_zero (mul_ne_zero h.left h.right) h.nonzero
  equation := by
    have he := h.equation
    have h₁ := h.left
    have h₂ := h.right
    dsimp only at he
    field_simp at he
    change (I.Fb (-1) 2 _ + (f _ - g _) * I.F (-1) 2 _) * I.F 1 2 _ -
      I.Fb 1 2 _ * I.F (-1) 2 _ = _
    linear_combination he

end Impurity

#print axioms XXZ.AnnalsGibbs.Distinct.cross_eq
#print axioms XXZ.AnnalsGibbs.Distinct.cross_scaled
#print axioms XXZ.AnnalsGibbs.Distinct.cross_div
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.offset_meromorphic
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.FirstRow.initial
end XXZ.AnnalsGibbs.Distinct
end
