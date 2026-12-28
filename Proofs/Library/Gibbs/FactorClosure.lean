import AnnalsGibbs.FactorPhysical
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.BigOperators.Fin

/-! The periodic projective closure in §2. Use the fundamental theorem of
algebra and the coefficient equivalence of mathlib4 v4.36.0 (Apache 2.0).
We allow an arbitrary nonzero overall scalar and use the ordinary
topology on the finite coefficient space. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
open Complex Filter Polynomial Matrix
open scoped Topology
set_option maxHeartbeats 1100000
variable {M : ℕ}

theorem finite_root {x : ℂ} (hp : x ≠ 1) (hm : x ≠ -1) :
    ∃ u : ℂ, cosh u ≠ 0 ∧ sinh u = x * cosh u := by
  have ha : 1+x ≠ 0 := by intro e; apply hm; linear_combination e
  have hb : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  let u := log ((1+x)/(1-x)) / 2
  have he : exp u * exp u = (1+x)/(1-x) := by
    rw [← exp_add,show u+u = log ((1+x)/(1-x)) by unfold u;ring,exp_log (div_ne_zero ha hb)]
  have h' : exp u * (1-x) = exp (-u) * (1+x) := by
    rw [exp_neg,← mul_right_inj' (exp_ne_zero u),← mul_assoc,he,div_mul_cancel₀ _ hb,
      ← mul_assoc,mul_inv_cancel₀ (exp_ne_zero _),one_mul]
  rw [← cosh_add_sinh,← cosh_sub_sinh] at h'
  have h : sinh u = x * cosh u := by linear_combination h' / 2
  refine ⟨u,?_,h⟩
  intro hh
  apply exp_ne_zero u
  rw [← cosh_add_sinh,h,hh,mul_zero,add_zero]

theorem enumerate (s : Multiset ℂ) (hs : s.card = M) :
    ∃ x : Fin M → ℂ, ∀ z : ℂ, (s.map (z - ·)).prod = ∏ i, (z - x i) := by
  subst M
  induction s using Quot.inductionOn with
  | _ l =>
    refine ⟨l.get,fun z => ?_⟩
    change (l.map (z - ·)).prod = ∏ i, (z - l.get i)
    rw [← Fin.prod_ofFn,← List.ofFn_get l]
    simp

theorem roots_coeff (q : Fin (M+1) → ℂ) (h : q (Fin.last M) ≠ 0) :
    ∃ x : Fin M → ℂ, ∀ z : ℂ, (∑ j, q j * z^j.val) =
      q (Fin.last M) * ∏ i, (z - x i) := by
  let p := (degreeLTEquiv ℂ (M+1)).symm q
  have hq := (degreeLTEquiv ℂ (M+1)).apply_symm_apply q
  have hcoef : p.val.coeff M = q (Fin.last M) := congrFun hq (Fin.last M)
  have hd : p.val.natDegree = M := by
    have hu := mem_degreeLT.mp p.property
    have hn : p.val ≠ 0 := fun e => h (hcoef.symm.trans (by rw [e,coeff_zero]))
    exact le_antisymm (Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hn).mpr hu))
      (le_natDegree_of_ne_zero (by rwa [hcoef]))
  have hs := IsAlgClosed.splits p.val
  obtain ⟨x,hx⟩ := enumerate p.val.roots (hs.natDegree_eq_card_roots.symm.trans hd)
  refine ⟨x,fun z => ?_⟩
  have he : p.val.eval z = ∑ j, q j * z^j.val := by
    rw [eval_eq_sum_degreeLTEquiv p.property]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * z^j.val) (congrFun hq j)
  rw [← he,hs.eval_eq_prod_roots,hx,leadingCoeff,hd,hcoef]

def finiteProducts (M : ℕ) : Set (Fin (M+1) → ℂ) :=
  {q | ∃ (c : ℂ) (_ : c ≠ 0) (v : Fin M → ℂ), ∀ w : ℂ,
    (∑ j, (sinh (w/2)^j.val * cosh (w/2)^(M-j.val)) * q j) =
      c * ∏ i, sinh (w/2 - v i)}

theorem regular_products (q : Fin (M+1) → ℂ) (h : q (Fin.last M) ≠ 0)
    (hp : (∑ j, q j * (1:ℂ)^j.val) ≠ 0) (hm : (∑ j, q j * (-1:ℂ)^j.val) ≠ 0) :
    q ∈ finiteProducts M := by
  obtain ⟨x,hx⟩ := roots_coeff q h
  rw [hx] at hp hm
  have hreg (i : Fin M) : x i ≠ 1 ∧ x i ≠ -1 := by
    constructor
    · intro hi
      exact hp (by rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),mul_zero])
    · intro hi
      exact hm (by rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),mul_zero])
  choose v hv he using fun i => finite_root (hreg i).1 (hreg i).2
  have hden : (∏ i, cosh (v i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hv i
  refine ⟨q (Fin.last M) / ∏ i, cosh (v i),div_ne_zero h hden,v,fun w => ?_⟩
  let X := sinh (w/2)
  let Y := cosh (w/2)
  have homog (y : ℂ) (hy : y ≠ 0) :
      (∑ j, X^j.val * y^(M-j.val) * q j) = q (Fin.last M) * ∏ i, (X-y*x i) := by
    calc
      _ = (∑ j, q j * (X/y)^j.val) * y^M := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [div_pow,pow_sub₀ _ hy (show j.val ≤ M by omega)]
        ring
      _ = _ := by
        rw [hx, mul_assoc, show y^M = ∏ _i : Fin M, y by simp,← Finset.prod_mul_distrib]
        congr 1
        exact Finset.prod_congr rfl fun i _ => by field_simp
  have hz : (∑ j, X^j.val * Y^(M-j.val) * q j) = q (Fin.last M) * ∏ i, (X-Y*x i) := by
    by_cases hy : Y = 0
    · rw [hy]
      have ht : Continuous (fun y : ℂ => ∑ j, X^j.val * y^(M-j.val) * q j) := by fun_prop
      have ht' : Continuous (fun y : ℂ => q (Fin.last M) * ∏ i, (X-y*x i)) := by fun_prop
      exact tendsto_nhds_unique_of_eventuallyEq
        (ht.continuousAt.continuousWithinAt (s:={0}ᶜ) (x:=0))
        (ht'.continuousAt.continuousWithinAt (s:={0}ᶜ) (x:=0))
        (by filter_upwards [self_mem_nhdsWithin] with y h; exact homog y h)
    exact homog Y hy
  rw [hz]
  have hf (i : Fin M) : sinh (w/2 - v i) = cosh (v i) * (X-Y*x i) := by
    rw [sinh_sub,he]
    dsimp only [X,Y]
    ring
  simp_rw [hf]
  rw [Finset.prod_mul_distrib,← mul_assoc,div_mul_cancel₀ _ hden]

theorem perturbed_ne (a b : ℂ) (hb : b ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), a + t*b ≠ 0 := by
  by_cases e : a = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [e,zero_add]
    exact mul_ne_zero ht hb
  have h : ContinuousAt (fun t : ℂ => a + t*b) 0 := by fun_prop
  exact (h.eventually_ne (y:=0) (by simpa)).filter_mono nhdsWithin_le_nhds

theorem projective_closure (q : Fin (M+1) → ℂ) : q ∈ closure (finiteProducts M) := by
  let f := fun (t : ℂ) (j : Fin (M+1)) => q j + if j = Fin.last M then t else 0
  have hlim : Tendsto f (𝓝[≠] 0) (𝓝 q) := by
    have h : Continuous f := by
      apply continuous_pi
      intro j
      dsimp only [f]
      split <;> fun_prop
    have h0 : f 0 = q := by ext; simp [f]
    exact h0 ▸ (show Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) from h.continuousAt.continuousWithinAt)
  have hn (x : ℂ) (hx : x ≠ 0) :
      ∀ᶠ t in 𝓝[≠] (0:ℂ), (∑ j, f t j * x^j.val) ≠ 0 := by
    filter_upwards [perturbed_ne (∑ j, q j * x^j.val) (x^M) (pow_ne_zero _ hx)] with t ht
    simp [f,add_mul,ite_mul,Finset.sum_add_distrib]; exact ht
  apply mem_closure_of_tendsto hlim
  filter_upwards [perturbed_ne (q (Fin.last M)) 1 one_ne_zero,hn 1 one_ne_zero,
    hn (-1) (by norm_num)] with t ht hp hm
  exact regular_products _ (by simpa [f] using ht) hp hm

variable {L : ℕ} {l : List (Fin L)}

theorem periodic_projective (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (t φ : ℝ) {τ : ℂ → ℂ} {w : Sector L M → ℂ} (hw : w ≠ 0)
    (hv : ∀ u, transfer M l (I * (t:ℂ)) 0 (twist φ) u *ᵥ w = τ u • w) :
    ∃ q, q ≠ 0 ∧ q ∈ closure (finiteProducts M) ∧
      (Q.periodic L M sinh cosh τ (I * (t:ℂ)) (twist φ)).RealSolution q := by
  obtain ⟨q,hq⟩ := physical_periodic hl hall t φ hw hv
  refine ⟨q,?_,projective_closure q,hq⟩
  intro e
  apply hq.1
  funext w'
  simp [Q.Equation.eval,e]

theorem branch_projective (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    {t φ : ℝ → ℝ} {s : ℝ} {τ : ℝ → ℂ → ℂ}
    (ht : AnalyticAt ℝ t s) (hφ : AnalyticAt ℝ φ s)
    (hloc : ∀ᶠ r in 𝓝 s, ∃ w : Sector L M → ℂ, w ≠ 0 ∧
      ∀ u, transfer M l (I * (t r:ℂ)) 0 (twist (φ r)) u *ᵥ w = τ r u • w)
    (hev : ∀ᶠ r in 𝓝 s, ∀ u, AnalyticAt ℝ (fun z => τ z u) r) :
    ∃ (j : Fin (M+1)) (q : ℝ → Fin (M+1) → ℂ), ∀ᶠ r in 𝓝 s,
      AnalyticAt ℝ q r ∧ q r j = 1 ∧ q r ∈ closure (finiteProducts M) ∧
      (Q.periodic L M sinh cosh (τ r) (I * (t r:ℂ)) (twist (φ r))).RealSolution (q r) := by
  obtain ⟨j,q,hq⟩ := branch_periodic hl hall ht hφ hloc hev
  exact ⟨j,q,hq.mono fun r h => ⟨h.1,h.2.1,projective_closure _,h.2.2⟩⟩

#print axioms periodic_projective
#print axioms branch_projective
#print axioms perturbed_ne
#print axioms projective_closure
#print axioms regular_products
#print axioms finite_root
#print axioms enumerate
#print axioms roots_coeff
end XXZ.AnnalsGibbs.Q.Generic.ABA
end
