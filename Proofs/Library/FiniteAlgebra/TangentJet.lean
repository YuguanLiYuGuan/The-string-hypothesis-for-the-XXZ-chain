import XXZ.PhaseThreeTangentPair
import XXZ.PhaseThreePrimitiveRegular

/-! Difference quotients for Step 26 at a fixed real anchor. Jet and
its product and quotient rules are from FusionTwoLayerSecantRows.lean,
lines 67–93, Lean 4.19 project. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor.RowDiff
open FusionPhysicalFrozenRows Comparison

section
variable {S:Type*} {l:Filter S} {δ:S→ℂ}

/-- Values of two expressions at the same parameter and their divided difference. -/
structure Jet (l:Filter S) (δ a b:S→ℂ) (v w:ℂ):Prop where
  left : Tendsto a l (𝓝 v)
  right : Tendsto b l (𝓝 v)
  slope : Tendsto (fun t=>(a t-b t)/δ t) l (𝓝 w)

namespace Jet
variable {a b c d:S→ℂ} {v w u h:ℂ}
theorem diagonal (ha:Tendsto a l (𝓝 v)):Jet l δ a a v 0:=
  ⟨ha,ha,by simpa using (tendsto_const_nhds (f:=l) (x:=(0:ℂ)))⟩
theorem mul (x:Jet l δ a b v w) (y:Jet l δ c d u h):
    Jet l δ (fun t=>a t*c t) (fun t=>b t*d t) (v*u) (w*u+v*h):=by
  refine ⟨x.left.mul y.left,x.right.mul y.right,((x.slope.mul y.left).add (x.right.mul y.slope)).congr' ?_⟩
  filter_upwards with t
  ring
theorem div (x:Jet l δ a b v w) (y:Jet l δ c d u h) (hu:u≠0):
    Jet l δ (fun t=>a t/c t) (fun t=>b t/d t) (v/u) ((w*u-v*h)/(u*u)):=by
  refine ⟨x.left.div y.left hu,x.right.div y.right hu,
    (((x.slope.mul y.right).sub (x.right.mul y.slope)).div (y.left.mul y.right) (mul_ne_zero hu hu)).congr' ?_⟩
  filter_upwards [y.left.eventually_ne hu,y.right.eventually_ne hu] with t hc hd
  simp only [Pi.div_apply]
  by_cases e:δ t=0
  · simp [e]
  · field_simp [hc,hd,e]
    ring
theorem congr {a' b':S→ℂ} (x:Jet l δ a b v w) (ea:a=ᶠ[l]a') (eb:b=ᶠ[l]b'):
    Jet l δ a' b' v w:=⟨x.left.congr' ea,x.right.congr' eb,x.slope.congr' (by filter_upwards [ea,eb] with t h k; rw [h,k])⟩
end Jet
end

variable {n : ℕ} {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}
    {p p' : ℕ → Line n} {δ : ℕ → ℂ} {D : ℕ → Polynomial ℂ}

theorem Jet.neg {a b : ℕ → ℂ} {x y : ℂ} (h : Jet atTop δ a b x y) :
    Jet atTop δ (fun i => - a i) (fun i => - b i) (-x) (-y) := by
  refine ⟨h.left.neg,h.right.neg,h.slope.neg.congr' ?_⟩
  filter_upwards with t
  ring

theorem Jet.sum {a b : ℕ → ℕ → ℂ} {v w : ℕ → ℂ} (s : Finset ℕ)
    (h : ∀ i ∈ s, Jet atTop δ (a i) (b i) (v i) (w i)) :
    Jet atTop δ (fun t => ∑ i ∈ s, a i t) (fun t => ∑ i ∈ s, b i t)
      (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  refine ⟨tendsto_finsetSum s (fun i hi => (h i hi).left),
    tendsto_finsetSum s (fun i hi => (h i hi).right),
    (tendsto_finsetSum s (fun i hi => (h i hi).slope)).congr' ?_⟩
  filter_upwards with t
  rw [← Finset.sum_sub_distrib,Finset.sum_div]

theorem Pair.evaluations (h : Pair p p' f b δ D) (e : ℕ) :
    ∀ᶠ z in cofinite, Jet atTop δ (fun i => atShift (p i) f e z)
      (fun i => atShift (p' i) f e z) (layer f b e z) ((D e).eval z) := by
  filter_upwards [h.base e,h.diff e] with z hb hd
  refine ⟨hb,?_,hd⟩
  have hx := hb.sub (hd.mul h.scale_zero)
  rw [mul_zero,sub_zero] at hx
  apply hx.congr'
  filter_upwards [h.scale_ne] with i hi
  simp only [div_mul_cancel₀ _ hi,sub_sub_cancel]

theorem cofinite_inv : Tendsto (fun z : ℂ => z⁻¹) cofinite cofinite :=
  inv_injective.tendsto_cofinite

theorem Pair.nonzero (h : Pair p p' f b δ D) (nz : ∀ i, b i ≠ 0) (e : ℤ) :
    ∀ᶠ z in cofinite, ∀ᶠ i in atTop, (p i).baxter ((p i).q^e*z) ≠ 0 ∧
      (p' i).baxter ((p' i).q^e*z) ≠ 0 := by
  have aux (k : ℕ) : ∀ᶠ z in cofinite, ∀ᶠ i in atTop, (p i).baxter ((p i).q^(k:ℤ)*z) ≠ 0 ∧
      (p' i).baxter ((p' i).q^(k:ℤ)*z) ≠ 0 := by
    filter_upwards [h.evaluations k,Fused.admissible_cofinite b] with z hx hz
    have N : layer f b k z ≠ 0 := Fused.admissible_layer hz.1 nz _
    filter_upwards [hx.left.eventually_ne N,hx.right.eventually_ne N] with i hi hi'
    exact ⟨fun he => hi (by rw [atShift,he,zero_div]),fun he => hi' (by rw [atShift,he,zero_div])⟩
  by_cases he : 0 ≤ e
  · simpa only [Int.toNat_of_nonneg he] using aux e.toNat
  filter_upwards [cofinite_inv.eventually (aux (-e).toNat), eventually_cofinite_ne 0] with z hz hz0
  filter_upwards [hz] with i hi
  have nh (x : Line n) (h : x.baxter (x.q^((-e).toNat:ℤ)*z⁻¹) ≠ 0) :
      x.baxter (x.q^e*z) ≠ 0 := by
    rw [Fused.baxter_reciprocal x (mul_ne_zero (zpow_ne_zero _ x.q_ne) hz0),
      mul_inv_rev,mul_comm z⁻¹]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -e),zpow_neg] at h
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (zpow_ne_zero _ x.q_ne) hz0)) h
  exact ⟨nh _ hi.1,nh _ hi.2⟩

end XXZ.Step61.Fixed.Anchor.RowDiff
