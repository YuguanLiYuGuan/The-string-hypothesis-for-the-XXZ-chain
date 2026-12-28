import XXZ.PhaseFourGAngleLightLabels
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Step 70, step70_assignment.md §§4–5. For X(w)=sinh²(w/2)
the derivative at w is sinh(w)/2. Thus composition with a shift of
X preserves the multiplicity when sinh(w) is nonzero. Sum these
multiplicities over the components meeting the rectangle. -/
noncomputable section
open Metric Set Polynomial MeromorphicOn
open scoped Classical
namespace XXZ.Step70.Angles.Assignment.Discs

def coordinate (b : ℝ) (z : ℂ) := Complex.sinh ((z+b*Complex.I)/2)^2

theorem coordinate_analytic (b : ℝ) (z : ℂ) : AnalyticAt ℂ (coordinate b) z := by
  unfold coordinate
  fun_prop

theorem coordinate_deriv (b : ℝ) (z : ℂ) :
    deriv (coordinate b) z = Complex.sinh (z+b*Complex.I)/2 := by
  have hd := ((((hasDerivAt_id' z).add_const ((b:ℂ)*Complex.I)).div_const 2).csinh.pow 2).deriv
  have he := Complex.sinh_two_mul ((z+b*Complex.I)/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at he
  refine hd.trans ?_
  rw [he]
  norm_num
  ring

variable {p b l M r : ℝ} {ι : Type*} {F : Family p ι} {K : Set ℂ}
  {P : ℂ[X]} {q : ℂ → ℝ × AddCircle p}

theorem coordinate_order (P : ℂ[X]) (b : ℝ) (z : ℂ) (h : Complex.sinh (z+b*Complex.I) ≠ 0) :
    analyticOrderAt (fun y => P.eval (coordinate b y)) z =
      analyticOrderAt (fun w => P.eval w) (coordinate b z) :=
  analyticOrderAt_comp_of_deriv_ne_zero (f:=fun w => P.eval w) (coordinate_analytic b z)
    (by rw [coordinate_deriv];exact div_ne_zero h two_ne_zero)

theorem coordinate_divisor (z : ℂ) (hz : z ∈ K) (h : Complex.sinh (z+b*Complex.I) ≠ 0)
    (ha : AnalyticOnNhd ℂ (fun y => P.eval (coordinate b y)) K)
    (ho : ∀ x : ℂ, analyticOrderAt (fun w => P.eval w) x = (P.rootMultiplicity x : ℕ∞)) :
    divisor (fun y => P.eval (coordinate b y)) K z =
      (P.roots.count (coordinate b z) : ℤ) := by
  rw [ha.divisor_apply hz,coordinate_order P b z h,ho,Polynomial.count_roots]
  simp

namespace Family

structure Lifted (F : Family p ι) (P : ℂ[X]) (q : ℂ → ℝ × AddCircle p) : Prop where
  labels : ∀ g : ℝ × AddCircle p → ℕ,
    ((P.roots.bind fun y => {q y,-q y}).map g).sum = ∑ i ∈ F.small, g (F.atom i)
  points : ∀ (b : ℝ) (z y : ℂ),
    coordinate b z = y ↔ project (b:AddCircle p) z = q y ∨ project (b:AddCircle p) z = -q y
  order : ∀ x : ℂ, analyticOrderAt (fun w => P.eval w) x = (P.rootMultiplicity x : ℕ∞)
  analytic : ∀ b : ℝ, ∀ z : ℂ, AnalyticAt ℂ (fun y => P.eval (coordinate b y)) z
  regular : ∀ z : ℂ, z.re ≠ 0 → Complex.sinh z ≠ 0

variable (hf : F.Lifted P q)
include hf

theorem Lifted.at_point (z : ℂ) (hz : z ∈ K) (hx : z.re ≠ 0) (b : ℝ) :
    divisor (fun y => P.eval (coordinate b y)) K z =
      ((F.small.filter fun i => F.atom i = project (b:AddCircle p) z).card : ℤ) := by
  have he : project (b:AddCircle p) z ≠ -project (b:AddCircle p) z := by
    intro h
    apply hx
    have hr : z.re = -z.re := congrArg Prod.fst h
    linarith
  have hs := hf.regular (z+b*Complex.I) (by simpa using hx)
  have ha : AnalyticOnNhd ℂ (fun y => P.eval (coordinate b y)) K := fun w _ => hf.analytic b w
  rw [coordinate_divisor z hz hs ha hf.order,←count_pair P.roots q _ _ he (hf.points b z),
    count_labels _ _ _ hf.labels]

theorem Lifted.on_chosen (hv : F.Valid) (hs : F.short r) (hr : r ≤ p/8) (hl : r/4 < l)
    (M b : ℝ) :
    (∑ K ∈ F.chosen l M r,
      (∑ᶠ z, divisor (fun y => P.eval (coordinate b y)) K z).toNat) =
      ∑ K ∈ F.chosen l M r, (F.indicesAt (b:AddCircle p) K).card := by
  refine hv.sum_chosen hs hr (fun K _ => (divisor _ K).supportWithinDomain) ?_
  intro K hK z hz
  have hx : 0 < z.re := (sub_pos.mpr hl).trans_le (hs.location hK hz).1.1
  exact hf.at_point z hz hx.ne' b

theorem Lifted.bounds (hv : F.Valid) (hs : F.short r) (hr : r ≤ p/8) (hl : r/4 < l)
    {θ : AddCircle p} (ha : (b:AddCircle p) ∈ F.shifts) (ht : dist (b:AddCircle p) θ ≤ r/4)
    (M : ℝ) :
    let count := ∑ K ∈ F.chosen l M r,
      (∑ᶠ z, divisor (fun y => P.eval (coordinate b y)) K z).toNat
    (F.small.filter (fun i => F.atom i ∈ Ioo l M ×ˢ ball θ (r/4))).card ≤ count ∧
      count ≤ (F.small.filter (fun i => F.atom i ∈ Icc (l-r) (M+r) ×ˢ closedBall θ r)).card := by
  dsimp only
  rw [hf.on_chosen hv hs hr hl M b]
  exact hv.count_between hs hr ha ht l M

end Family
end XXZ.Step70.Angles.Assignment.Discs
end
