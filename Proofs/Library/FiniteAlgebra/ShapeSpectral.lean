import XXZ.PhaseThreeShapeLoss
import XXZ.PhaseThreeWallMatchPhysical

/-! Step 42 (2). Extract the order from a nonzero normalized limit.
Only the leading terms along a sequence are needed. -/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.Step42.Shape

open Polynomial

namespace Sequence
variable (q : Sequence)

def unitPower (d : ℝ) (i : ℕ) : ℂ := (‖q.q i‖ ^ d : ℝ)

theorem unitPower_ne (d : ℝ) (i : ℕ) : q.unitPower d i ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (rpow_pos_of_pos (norm_pos_iff.mpr (q.ne i)) d).ne'

theorem unitPower_add (d e : ℝ) (i : ℕ) :
    q.unitPower (d+e) i = q.unitPower d i * q.unitPower e i := by
  rw [unitPower,unitPower,unitPower,rpow_add (norm_pos_iff.mpr (q.ne i)),Complex.ofReal_mul]

theorem unitPower_sum {ι : Type*} [Fintype ι] (d : ι → ℝ) (i : ℕ) :
    q.unitPower (∑ j, d j) i = ∏ j, q.unitPower (d j) i := by
  simp only [unitPower,rpow_sum_of_pos (norm_pos_iff.mpr (q.ne i)),Complex.ofReal_prod]

theorem unitPower_lim {a : ℝ} (ha : 0 < a) :
    Tendsto (q.unitPower a) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => ‖q.q i‖) atTop (𝓝 0) := by simpa using q.limit.norm
  simpa only [Complex.ofReal_zero] using!
    (ht.rpow_const_nhds_zero ha).ofReal

def Positive := ∀ i, (‖q.q i‖:ℂ) = q.q i

theorem unitPower_nat (hp : q.Positive) (m i : ℕ) : q.unitPower m i = q.q i ^ m := by
  rw [unitPower,rpow_natCast,Complex.ofReal_pow,hp i]

end Sequence

def Scaled (q : Sequence) (f : ℕ → ℂ) (a : ℝ) (c : ℂ) :=
  Tendsto (fun i => f i / q.unitPower a i) atTop (𝓝 c)

namespace Scaled

variable {q : Sequence} {f g : ℕ → ℂ} {a b : ℝ} {c d : ℂ}

theorem zero (q : Sequence) (ht : Tendsto f atTop (𝓝 c)) : Scaled q f 0 c := by
  simpa [Scaled,Sequence.unitPower] using ht

theorem congr (hf : Scaled q f a c) (he : f =ᶠ[atTop] g) : Scaled q g a c :=
  Tendsto.congr' (he.div (.refl _ _)) hf

theorem mul (hf : Scaled q f a c) (hg : Scaled q g b d) :
    Scaled q (fun i => f i*g i) (a+b) (c*d) := by
  apply (Tendsto.mul hf hg).congr'
  filter_upwards with i
  rw [q.unitPower_add,div_mul_div_comm]

theorem add (hf : Scaled q f a c) (hg : Scaled q g a d) :
    Scaled q (fun i => f i+g i) a (c+d) := by
  apply (Tendsto.add hf hg).congr'
  exact .of_forall fun i => (add_div _ _ _).symm

theorem prod {ι : Type*} [Fintype ι] {F : ι → ℕ → ℂ} {v : ι → ℝ} {C : ι → ℂ}
    (hf : ∀ j, Scaled q (F j) (v j) (C j)) :
    Scaled q (fun i => ∏ j, F j i) (∑ j, v j) (∏ j, C j) := by
  apply (tendsto_finsetProd univ (fun j _ => hf j)).congr'
  filter_upwards with i
  rw [q.unitPower_sum,prod_div_distrib]

theorem lower (hf : Scaled q f a c) (h : b < a) : Scaled q f b 0 := by
  have he := Tendsto.mul hf (q.unitPower_lim (sub_pos.mpr h))
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards with i
  have hm : q.unitPower (a-b) i * q.unitPower b i = q.unitPower a i := by
    rw [← q.unitPower_add,sub_add_cancel]
  rw [← hm]
  have hu := q.unitPower_ne (a-b) i
  have hv := q.unitPower_ne b i
  field_simp

theorem lim_zero (hf : Scaled q f a c) (ha : 0 < a) :
    Tendsto f atTop (𝓝 0) := by
  simpa [Scaled,Sequence.unitPower] using hf.lower ha

theorem le (hf : Scaled q f a c) (hg : Scaled q f b d) (hd : d ≠ 0) : a ≤ b := by
  by_contra! h
  exact hd (tendsto_nhds_unique hg (hf.lower h))

theorem bound (hf : Scaled q f a c) : Bound q f a := by
  have hu := Asymptotics.isBigO_const_of_tendsto hf (one_ne_zero : (1:ℝ) ≠ 0)
  have hb : Bound q (fun i => f i / q.unitPower a i) 0 := by
    simpa only [Bound,rpow_zero] using hu
  have hv : Bound q (q.unitPower a) a := by
    apply Asymptotics.IsBigO.of_bound'
    filter_upwards with i
    simp [Sequence.unitPower]
  apply (hb.bounded_mul hv).congr
  exact .of_forall fun i => div_mul_cancel₀ _ (q.unitPower_ne a i)

/-- Complex-coefficient version of Comparison.limit_trailing. -/
theorem polynomial (hp : q.Positive) (P : ℂ[X]) :
    Scaled q (fun i => P.eval (q.q i)) P.natTrailingDegree P.trailingCoeff := by
  have hd : X^P.natTrailingDegree ∣ P :=
    X_pow_dvd_iff.mpr fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h
  obtain ⟨R,hR⟩ := hd
  have ht : P.trailingCoeff = R.coeff 0 := by
    change P.coeff P.natTrailingDegree = _
    conv_lhs => lhs; rw [hR]
    simpa only [zero_add] using coeff_X_pow_mul R P.natTrailingDegree 0
  have h := (R.continuous.tendsto 0).comp q.limit
  rw [← coeff_zero_eq_eval_zero,← ht] at h
  apply h.congr'
  filter_upwards with i
  rw [Function.comp_apply,q.unitPower_nat hp]
  conv_rhs => lhs; rw [hR,eval_mul,eval_pow,eval_X]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (q.ne i))]

end Scaled
end XXZ.Step42.Shape

/-! The individual factors of the actual scalar transfer polynomials,
specialized at Y = 1-u q^h. Orders above H+1 may be truncated at H+1. -/

namespace XXZ.Step42.Shape

open Step33 Step37 Step61.Fixed.Comparison Matrix

def scalar {n : ℕ} (τ : Word n → ℕ → ℂ) (w : Word n) (t : ℂ) :=
  ∑ k ∈ range (2*(2*n)+1), t^k * τ w k

theorem Joint.diagonal {n : ℕ} {q : ℂ} {τ : Word n → ℕ → ℂ} (he : Joint q τ) (t : ℂ) :
    ∃ v : Module.Basis (Word n) ℂ (Word n → ℂ),
    LinearMap.toMatrix v v (Matrix.toLin'
      ((transferPoly n).map (tr_ev (q+q⁻¹) t))) = Matrix.diagonal (fun w => scalar τ w t) := by
  obtain ⟨v,hv⟩ := he
  refine ⟨v,?_⟩
  have hf (w : Word n) : (transferPoly n).map (tr_ev (q+q⁻¹) t) *ᵥ v w =
      scalar τ w t • v w := by
    simp only [← opC_sum,sum_mulVec,smul_mulVec,hv,smul_smul,← Finset.sum_smul,scalar]
  ext i j
  rw [LinearMap.toMatrix_apply,Matrix.toLin'_apply,hf,map_smul,Matrix.diagonal_apply]
  by_cases e : i = j <;> simp [e]

theorem Joint.det {n : ℕ} {q : ℂ} {τ : Word n → ℕ → ℂ} (he : Joint q τ) (t : ℂ) :
    ((transferPoly n).map (tr_ev (q+q⁻¹) t)).det = ∏ w, scalar τ w t := by
  obtain ⟨v,hv⟩ := he.diagonal t
  rw [← LinearMap.det_toLin',← LinearMap.det_toMatrix v,hv,Matrix.det_diagonal]

/-- Input on the roots along a positive real sequence. The factors
indexed by a approach one. Every remaining factor has a limit ≠ 1.
The number of roots at one and the layer masses are not prescribed. -/
structure Roots (n H : ℕ) where
  q : Sequence
  positive : q.Positive
  τ : ℕ → Word n → ℕ → ℂ
  joint : ∀ i, Joint (q.q i) (τ i)
  a : Word n → ℕ
  b : Word n → ℕ
  y : ∀ w, Fin (a w) → ℕ → ℂ
  z : ∀ w, Fin (b w) → ℕ → ℂ
  factor : ∀ w i Y, scalar (τ i) w (q.q i * Y) =
    (2 * ∏ j, (1 - z w j i * Y)) * ∏ j, (1 - y w j i * Y)
  z₀ : ∀ w, Fin (b w) → ℂ
  z_ne : ∀ w j, z₀ w j ≠ 1
  z_lim : ∀ w j, Tendsto (z w j) atTop (𝓝 (z₀ w j))
  v : ∀ w, Fin (a w) → ℝ
  range : ∀ w j, v w j ∈ Set.Ioc (0:ℝ) (H+1)
  c : ∀ w, Fin (a w) → ℂ
  leading : ∀ w j, Scaled q (fun i => 1-y w j i) (v w j) (c w j)
  c_ne : ∀ w j, v w j < H+1 → c w j ≠ 0

namespace Roots
variable {n H : ℕ} (r : Roots n H)

theorem y_lim (w : Word n) (j : Fin (r.a w)) :
    Tendsto (r.y w j) atTop (𝓝 1) := by
  have h := (r.leading w j).lim_zero (r.range w j).1
  simpa only [sub_sub_cancel,sub_zero] using h.const_sub 1

def coefficient (w : Word n) (j : Fin (r.a w)) (h : ℕ) (u : ℂ) :=
  if r.v w j < h then r.c w j else
    if (h:ℝ) < r.v w j then u else r.c w j + u

def power (w : Word n) (h : ℕ) := ∑ j, min (r.v w j) (h:ℝ)

def exponent (h : ℕ) := ∑ w, r.power w h

def initial (w : Word n) (h : ℕ) (u : ℂ) : ℂ :=
  (2 * ∏ j, (1-r.z₀ w j)) * ∏ j, r.coefficient w j h u

theorem factor_limit (w : Word n) (j : Fin (r.a w)) (h : ℕ) (u : ℂ) :
    Scaled r.q (fun i => 1-r.y w j i*(1-u*r.q.q i^h)) (min (r.v w j) (h:ℝ))
      (r.coefficient w j h u) := by
  have h₁ := r.leading w j
  have h₂ : Scaled r.q (fun i => r.y w j i * u * r.q.q i^h) h u := by
    have he := (r.y_lim w j).mul_const u
    rw [one_mul] at he
    apply he.congr'
    filter_upwards with i
    rw [r.q.unitPower_nat r.positive,mul_div_cancel_right₀ _ (pow_ne_zero _ (r.q.ne i))]
  have heq : (fun i => 1-r.y w j i*(1-u*r.q.q i^h)) =
      fun i => (1-r.y w j i) + r.y w j i * u * r.q.q i^h := by funext i; ring
  rw [heq,coefficient]
  rcases lt_trichotomy (r.v w j) (h:ℝ) with hl|hl|hl
  · rw [min_eq_left hl.le,ite_eq_left hl]
    simpa only [add_zero] using h₁.add (h₂.lower hl)
  · rw [min_eq_right hl.ge,ite_eq_right hl.not_lt,ite_eq_right hl.not_gt]
    rw [hl] at h₁
    exact h₁.add h₂
  rw [min_eq_right hl.le,ite_eq_right hl.not_gt,ite_eq_left hl]
  simpa only [zero_add] using (h₁.lower hl).add h₂

theorem row_limit (w : Word n) {h : ℕ} (hh : 0 < h) (u : ℂ) :
    Scaled r.q (fun i => scalar (r.τ i) w (r.q.q i*(1-u*r.q.q i^h)))
      (r.power w h) (r.initial w h u) := by
  have ht : Tendsto (fun i => 1-u*r.q.q i^h) atTop (𝓝 1) := by
    simpa [zero_pow hh.ne'] using ((r.q.limit.pow h).const_mul u).const_sub 1
  have hz : Tendsto (fun i => 2 * ∏ j, (1-r.z w j i * (1-u*r.q.q i^h))) atTop
      (𝓝 (2*∏ j, (1-r.z₀ w j))) := by
    apply Tendsto.const_mul
    refine tendsto_finsetProd _ fun j _ => ?_
    simpa only [mul_one] using ((r.z_lim w j).mul ht).const_sub 1
  have hy := Scaled.prod (r.factor_limit w · h u)
  have hu := (Scaled.zero r.q hz).mul hy
  rw [zero_add] at hu
  exact hu.congr (.of_forall fun i => (r.factor w i _).symm)

theorem det_limit {h : ℕ} (hh : 0 < h) (u : ℂ) :
    Scaled r.q (fun i => specialized n h u (r.q.q i))
      (r.exponent h) (∏ w, r.initial w h u) :=
  (Scaled.prod fun w => r.row_limit w hh u).congr
    (.of_forall fun i => ((r.joint i).det _).symm)

theorem generic {h : ℕ} (hh : h ≤ H+1) :
    ∃ u : ℂ, (∏ w, r.initial w h u) ≠ 0 := by
  let avoid (j : Σ w, Fin (r.a w)) := -r.c j.1 j.2
  obtain ⟨u,hu⟩ := (Set.infinite_univ.sdiff
    ((Set.finite_range avoid).insert 0)).nonempty
  have hn : u ≠ 0 := fun e => hu.2 (.inl e)
  refine ⟨u,prod_ne_zero_iff.mpr fun w _ => mul_ne_zero
    (mul_ne_zero two_ne_zero (prod_ne_zero_iff.mpr fun j _ =>
      sub_ne_zero.mpr (r.z_ne w j).symm)) ?_⟩
  refine prod_ne_zero_iff.mpr fun j _ => ?_
  unfold coefficient
  split
  · next hv => exact r.c_ne w j (hv.trans_le (by exact_mod_cast hh))
  split
  · exact hn
  intro hz
  exact hu.2 (.inr ⟨⟨w,j⟩,(eq_neg_of_add_eq_zero_right hz).symm⟩)

end Roots
end XXZ.Step42.Shape

/-! The minimum over u in PhaseThreeValuationPrefix is the sum of
the individual truncated orders. This also handles the top layer
when its leading coefficient at the chosen cutoff vanishes. -/

namespace XXZ.Step42.Shape

open Polynomial Step33 Step22

namespace Roots
variable {n H : ℕ} (r : Roots n H)

theorem depth_eq {h : ℕ} (hh : 0 < h) (hH : h ≤ H+1) :
    r.exponent h = depth n h := by
  obtain ⟨u,hu⟩ := r.generic hH
  obtain ⟨P,hP⟩ := WallMatch.half_factor h n u
  let Q := X ^ WallMatch.orderBound h (2*n) n * P
  have hq (q : ℂ) (hq : q ≠ 0) : specialized n h u q = Q.eval q := by
    rw [specialized,hP q hq]
    simp only [Q,eval_mul,eval_pow,eval_X]
  have ht := (r.det_limit hh u).congr (.of_forall fun i => hq _ (r.q.ne i))
  have hn : Q ≠ 0 := by
    intro hz
    apply hu
    have hk : Scaled r.q (fun i => Q.eval (r.q.q i)) (r.exponent h) 0 := by
      simp [Scaled,hz]
    exact tendsto_nhds_unique ht hk
  have hm : Q.natTrailingDegree ∈ orders n h := ⟨u,Q,hn,rfl,hq⟩
  apply le_antisymm
  · have hd : depth n h ∈ orders n h := Nat.sInf_mem ⟨_,hm⟩
    obtain ⟨b,A,hA,hA',he⟩ := hd
    rw [← hA']
    have hl := (r.det_limit hh b).congr (.of_forall fun i => he _ (r.q.ne i))
    exact hl.le (Scaled.polynomial r.positive A) (trailingCoeff_ne_zero.mpr hA)
  exact (Nat.cast_le.mpr (Nat.sInf_le hm)).trans
    ((Scaled.polynomial r.positive Q).le ht hu)

def slice (w : Word n) (k : ℕ) (j : Fin (r.a w)) : ℝ :=
  min (r.v w j) (k+2:ℝ) - min (r.v w j) (k+1:ℝ)

theorem slice_range (w : Word n) (k : ℕ) (j : Fin (r.a w)) :
    r.slice w k j ∈ Set.Icc (0:ℝ) 1 := by
  rw [Set.mem_Icc,slice]
  rcases le_total (r.v w j) (k+1:ℝ) with h|h
  · rw [min_eq_left h,min_eq_left (by linarith only [h])]
    norm_num
  rw [min_eq_right h]
  rcases le_total (r.v w j) (k+2:ℝ) with h'|h'
  · rw [min_eq_left h']
    constructor <;> linarith
  rw [min_eq_right h']
  constructor <;> linarith

/-- The coordinate used in Step 42 §3 is s(s−1−q²), with
s=y+q²/y. The factor multiplying y−1 tends to one. -/
def x (w : Word n) (j : Fin (r.a w)) (i : ℕ) : ℂ :=
  let s := r.y w j i + r.q.q i^2 / r.y w j i
  s * (s-1-r.q.q i^2)

theorem scaled_x (w : Word n) (j : Fin (r.a w)) :
    Scaled r.q (r.x w j) (r.v w j) (-r.c w j) := by
  let t (i : ℕ) := r.q.q i^2 / r.y w j i
  have hy := r.y_lim w j
  have hz : Tendsto t atTop (𝓝 0) := by
    simpa using! (r.q.limit.pow 2).div hy one_ne_zero
  have hu : Tendsto (fun i => -((r.y w j i+t i)*(1-t i))) atTop (𝓝 (-1)) := by
    simpa using ((hy.add hz).mul (hz.const_sub 1)).neg
  have h := (Scaled.zero r.q hu).mul (r.leading w j)
  rw [zero_add,neg_one_mul] at h
  apply h.congr
  filter_upwards [hy.eventually_ne one_ne_zero] with i hi
  unfold x t
  field_simp
  ring

end Roots
end XXZ.Step42.Shape
