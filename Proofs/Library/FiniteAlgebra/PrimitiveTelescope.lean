import XXZ.PhaseThreePrimitiveLimit
import Mathlib.Analysis.Analytic.Polynomial

/-! Adapted from the Lean 4.19 file XXZ/WronskianFusionEndpoint.lean,
lines 3–188. Only the size-independent evaluation of the finite
Wronskian sum is used. The concrete companion is obtained separately
from the coefficients of Step37.FcWronskian.T. -/

noncomputable section
open Polynomial Finset Filter
open scoped Topology
namespace XXZ.WronskianFusionEndpoint

def ClearedWronskian (L : ℕ) (q : ℂ) (A P : ℂ[X]) : Prop :=
  ∀ x : ℂ, 2*(x-1)^(2*L+1) =
    (x+1)*(P.eval (q⁻¹*x)*A.eval (q*x)-P.eval (q*x)*A.eval (q⁻¹*x)) +
    2*(x-1)*A.eval (q⁻¹*x)*A.eval (q*x)

def expIndex (h i : ℕ) : ℤ := 2*((i:ℤ)-h)
def probe (q : ℂ) (e : ℤ) (Y : ℂ) : ℂ := q^e*Y
def oddProbe (q : ℂ) (h i : ℕ) (Y : ℂ) : ℂ := probe q (expIndex h i-1) Y
def bare (q : ℂ) (e : ℤ) (Y : ℂ) : ℂ := 2*(probe q e Y-1)/(probe q e Y+1)

def row (L : ℕ) (q : ℂ) (A : ℂ[X]) (h i : ℕ) (Y : ℂ) : ℂ :=
  2*(probe q (expIndex h i) Y-1)^(2*L+1) /
   ((probe q (expIndex h i) Y+1)*A.eval (oddProbe q h i Y)*A.eval (oddProbe q h (i+1) Y))

def ordinary (q : ℂ) (A : ℂ[X]) (h : ℕ) (Y : ℂ) : Prop :=
  (∀ i ∈ range (2*h+1), probe q (expIndex h i) Y+1 ≠ 0) ∧
  (∀ i ∈ range (2*h+2), A.eval (oddProbe q h i Y) ≠ 0)

def fusionSum (L : ℕ) (q : ℂ) (A : ℂ[X]) (h : ℕ) (Y : ℂ) : ℂ :=
  (Y+1)*A.eval (oddProbe q h 0 Y)*A.eval (oddProbe q h (2*h+1) Y)*
    ∑ i ∈ range (2*h+1), row L q A h i Y

def extension (q : ℂ) (A P : ℂ[X]) (h : ℕ) (Y : ℂ) : ℂ :=
  (Y+1)*(P.eval (oddProbe q h 0 Y)*A.eval (oddProbe q h (2*h+1) Y)-
    P.eval (oddProbe q h (2*h+1) Y)*A.eval (oddProbe q h 0 Y)) +
  A.eval (oddProbe q h 0 Y)*A.eval (oddProbe q h (2*h+1) Y)*
    (2*(Y-1)+(Y+1)*∑ i ∈ (range (2*h+1)).erase h, bare q (expIndex h i) Y)

private theorem row_eq {L h i : ℕ} {q Y : ℂ} {A P : ℂ[X]}
    (hw : ClearedWronskian L q A P) (hq : q≠0) (ho : ordinary q A h Y)
    (hi : i ∈ range (2*h+1)) :
    row L q A h i Y =
      P.eval (oddProbe q h i Y)/A.eval (oddProbe q h i Y) -
      P.eval (oddProbe q h (i+1) Y)/A.eval (oddProbe q h (i+1) Y) +
      bare q (expIndex h i) Y := by
  have hl : q⁻¹*probe q (expIndex h i) Y = oddProbe q h i Y := by
    simp only [probe,oddProbe,zpow_sub₀ hq,zpow_one,div_eq_mul_inv]; ring
  have hr : q*probe q (expIndex h i) Y = oddProbe q h (i+1) Y := by
    rw [oddProbe, show expIndex h (i+1)-1=expIndex h i+1 by unfold expIndex; omega]
    simp only [probe,zpow_add₀ hq,zpow_one]; ring
  have hh := hw (probe q (expIndex h i) Y)
  rw [hl,hr] at hh
  have hit := mem_range.mp hi
  have h₁ := ho.2 i (mem_range.mpr (by omega))
  have h₂ := ho.2 (i+1) (mem_range.mpr (by omega))
  unfold row bare
  rw [hh]
  field_simp [h₁,h₂,ho.1 i hi]

private theorem telescope (f : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ range n, (f i-f (i+1))=f 0-f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; abel

theorem fusionSum_eq_extension {L : ℕ} {q : ℂ} {A P : ℂ[X]}
    (hw : ClearedWronskian L q A P) (hq : q≠0) (h : ℕ) {Y : ℂ}
    (ho : ordinary q A h Y) : fusionSum L q A h Y=extension q A P h Y := by
  let f (i : ℕ) := P.eval (oddProbe q h i Y)/A.eval (oddProbe q h i Y)
  have hh : h ∈ range (2*h+1) := mem_range.mpr (by omega)
  have h₀ : probe q (expIndex h h) Y=Y := by simp [probe,expIndex]
  have hn := ho.1 h hh
  rw [h₀] at hn
  have allRows : (∑ i ∈ range (2*h+1), row L q A h i Y) =
      (f 0-f (2*h+1)) + ∑ i ∈ range (2*h+1), bare q (expIndex h i) Y := by
    rw [←telescope f (2*h+1), ←sum_add_distrib]
    exact sum_congr rfl (fun i hi => row_eq hw hq ho hi)
  have split := sum_erase_add _ (fun i => bare q (expIndex h i) Y) hh
  have central : bare q (expIndex h h) Y=2*(Y-1)/(Y+1) := by rw [bare,h₀]
  have h₁ := ho.2 0 (mem_range.mpr (by omega))
  have h₂ := ho.2 (2*h+1) (mem_range.mpr (by omega))
  unfold fusionSum extension
  rw [allRows,←split,central]
  dsimp only [f]
  field_simp [hn,h₁,h₂]
  ring

theorem extension_analyticAt {q : ℂ} (hq : ‖q‖<1)
    (A P : ℂ[X]) (h : ℕ) : AnalyticAt ℂ (extension q A P h) (-1) := by
  have poly (P : ℂ[X]) (i : ℕ) :
      AnalyticAt ℂ (fun Y => P.eval (oddProbe q h i Y)) (-1) := by
    apply Differentiable.analyticAt
    apply P.differentiable.comp
    unfold oddProbe probe
    fun_prop
  have frac (i : ℕ) (hi : i ∈ (range (2*h+1)).erase h) :
      AnalyticAt ℂ (bare q (expIndex h i)) (-1) := by
    have nz : probe q (expIndex h i) (-1)+1≠0 := by
      simp only [probe,mul_neg_one]
      intro eqn
      have eq' : q^(expIndex h i)=1 := by linear_combination -eqn
      have hn := congrArg norm eq'
      rw [norm_zpow,norm_one] at hn
      have ez := (zpow_eq_one_iff_right₀ (norm_nonneg q) hq.ne).mp hn
      have en := (mem_erase.mp hi).1
      unfold expIndex at ez
      omega
    unfold bare
    apply AnalyticAt.div (f := fun Y => 2*(probe q (expIndex h i) Y-1))
      (g := fun Y => probe q (expIndex h i) Y+1) _ _ nz
    all_goals unfold probe; fun_prop
  have base : AnalyticAt ℂ (fun Y : ℂ => Y+1) (-1) := by fun_prop
  have bh : AnalyticAt ℂ (fun Y : ℂ => 2*(Y-1)) (-1) := by fun_prop
  have hf : AnalyticAt ℂ
      (fun Y => ∑ i ∈ (range (2*h+1)).erase h, bare q (expIndex h i) Y) (-1) := by
    simpa only [← Finset.sum_apply] using ((range (2*h+1)).erase h).analyticAt_sum frac
  exact (base.mul (((poly P 0).mul (poly A (2*h+1))).sub
    ((poly P (2*h+1)).mul (poly A 0)))).add
    (((poly A 0).mul (poly A (2*h+1))).mul
      (bh.add (base.mul hf)))

theorem extension_endpoint_product (q : ℂ) (A P : ℂ[X]) (h : ℕ) :
    extension q A P h (-1) =
    -4*A.eval (-(q^(-(2*(h:ℤ)+1))))*A.eval (-(q^(2*(h:ℤ)+1))) := by
  have e₁ : expIndex h 0-1= -(2*(h:ℤ)+1) := by unfold expIndex; omega
  have e₂ : expIndex h (2*h+1)-1= 2*(h:ℤ)+1 := by unfold expIndex; omega
  simp [extension,oddProbe,probe,e₁,e₂]
  ring

/-- The actual reciprocal polynomial convention has even degree 2n. -/
theorem extension_endpoint {q : ℂ} (hq : q≠0) {n : ℕ} {A : ℂ[X]}
    (recip : ∀ x : ℂ, x≠0 → A.eval x=x^(2*n)*A.eval x⁻¹)
    (P : ℂ[X]) (h : ℕ) :
    extension q A P h (-1) =
      -4*(q^(-(2*(h:ℤ)+1)))^(2*n)*(A.eval (-(q^(2*(h:ℤ)+1))))^2 := by
  rw [extension_endpoint_product]
  let k : ℤ := 2*(h:ℤ)+1
  change -4*A.eval (-(q^(-k)))*A.eval (-(q^k))=
    -4*(q^(-k))^(2*n)*(A.eval (-(q^k)))^2
  have hx := recip (-(q^(-k))) (neg_ne_zero.mpr (zpow_ne_zero _ hq))
  have inv : (-(q^(-k)))⁻¹= -(q^k) := by simp [zpow_neg]
  rw [inv, pow_mul, neg_sq,←pow_mul] at hx
  rw [hx]
  ring

private theorem eventually_regular (A : ℂ[X]) (hA : A≠0) {c : ℂ} (hc : c≠0) :
    ∀ᶠ Y : ℂ in 𝓝[≠] (-1), A.eval (c*Y) ≠ 0 := by
  have cof : 𝓝[≠] (-1:ℂ) ≤ cofinite := by
    apply le_cofinite_iff_eventually_ne.mpr
    intro x
    by_cases he : (-1:ℂ)=x
    · subst x
      exact self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin he
  have inj : Function.Injective (fun Y : ℂ => c*Y) := fun _ _ e => mul_left_cancel₀ hc e
  have bad := (Polynomial.finite_setOfPred_isRoot hA).preimage inj.injOn
  exact (bad.eventually_cofinite_notMem).filter_mono cof

theorem eventually_ordinary {q : ℂ} (hq : q≠0) {A : ℂ[X]} (hA : A≠0) (h : ℕ) :
    ∀ᶠ Y : ℂ in 𝓝[≠] (-1), ordinary q A h Y := by
  have hs : ∀ᶠ Y : ℂ in 𝓝[≠] (-1), ∀ i ∈ range (2*h+1),
      probe q (expIndex h i) Y+1≠0 := by
    apply (eventually_all_finset _).mpr
    intro i _
    have poly : (X+1 : ℂ[X])≠0 := by
      intro he
      have h0 := congrArg (eval 0) he
      norm_num at h0
    simpa only [probe,eval_add,eval_X,eval_one] using
      eventually_regular (X+1) poly (zpow_ne_zero (expIndex h i) hq)
  have ht : ∀ᶠ Y : ℂ in 𝓝[≠] (-1), ∀ i ∈ range (2*h+2),
      A.eval (oddProbe q h i Y) ≠ 0 := by
    apply (eventually_all_finset _).mpr
    intro i _
    exact eventually_regular A hA (zpow_ne_zero (expIndex h i-1) hq)
  exact hs.and ht

/-- The original rational sum has the stated punctured limit even if
one or both endpoint Baxter evaluations vanish. -/
theorem tendsto_fusionSum {q : ℂ} {n : ℕ} {A P : ℂ[X]} (hq : q≠0)
    (hs : ‖q‖<1) (hA : A≠0) (hw : ClearedWronskian (2*n) q A P)
    (recip : ∀ x : ℂ, x≠0 → A.eval x=x^(2*n)*A.eval x⁻¹) (h : ℕ) :
    Tendsto (fusionSum (2*n) q A h) (𝓝[≠] (-1))
      (𝓝 (-4*(q^(-(2*(h:ℤ)+1)))^(2*n)*(A.eval (-(q^(2*(h:ℤ)+1))))^2)) := by
  rw [←extension_endpoint hq recip P]
  apply (extension_analyticAt hs A P h).continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [eventually_ordinary hq hA h] with Y hY
  exact (fusionSum_eq_extension hw hq h hY).symm

end XXZ.WronskianFusionEndpoint
