import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-! Lemma 2.1. Analytic choice for the finite homogeneous linear system
obtained by clearing denominators and equating coefficients in TQ.
A pivot need only be nonzero as a germ. It is never inverted.
The common zero of the resulting vector is removed using
Mathlib's vector-valued isolated zeros theorem. -/
noncomputable section
open Filter Matrix
open scoped Topology Classical ComplexConjugate
namespace XXZ.AnnalsGibbs.Q

variable {I J : Type} [Fintype J] {x : ℝ} {A : ℝ → Matrix I J ℂ}

theorem analytic_row (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) x)
    {v : ℝ → J → ℂ} (hv : AnalyticAt ℝ v x) (i : I) :
    AnalyticAt ℝ (fun t => (A t *ᵥ v t) i) x := by
  have hc (j : J) : AnalyticAt ℝ (fun t => v t j) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℂ) j).analyticAt _).comp hv
  exact Finset.analyticAt_fun_sum (f := fun j t => A t i j * v t j)
    Finset.univ (fun j _ => (hA i j).mul (hc j))

/-- For the processed rows, construct an analytic linear map into their
common kernel. On the full kernel the map acts by a nonzero scalar
away from the centre. -/
theorem eliminate (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) x) (s : Finset I) :
    ∃ L : ℝ → (J → ℂ) →ₗ[ℂ] (J → ℂ),
      (∀ v, AnalyticAt ℝ (fun t => L t v) x) ∧
      (∀ᶠ t in 𝓝 x, ∀ v, ∀ i ∈ s, (A t *ᵥ L t v) i = 0) ∧
      (∀ᶠ t in 𝓝[≠] x, ∃ c : ℂ, c ≠ 0 ∧ ∀ v, A t *ᵥ v = 0 → L t v = c • v) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => LinearMap.id, fun _ => analyticAt_const, ?_, ?_⟩
    · exact .of_forall (by simp)
    · exact .of_forall fun _ => ⟨1,one_ne_zero,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨L,hL,hker,hfix⟩ := ih
    let b : ℝ → (J → ℂ) →ₗ[ℂ] ℂ := fun t =>
      (LinearMap.proj i).comp ((A t).mulVecLin.comp (L t))
    have hb (v : J → ℂ) : AnalyticAt ℝ (fun t => b t v) x := analytic_row hA (hL v) i
    by_cases hz : ∀ᶠ t in 𝓝 x, b t = 0
    · refine ⟨L,hL,?_,hfix⟩
      filter_upwards [hz,hker] with t ht hk v k hk'
      rcases Finset.mem_insert.mp hk' with rfl|hm
      · exact show b t v = 0 by rw [ht]; rfl
      · exact hk v k hm
    obtain ⟨u,hu⟩ : ∃ u, ¬ ∀ᶠ t in 𝓝 x, b t u = 0 := by
      by_contra! he
      apply hz
      have ha : ∀ᶠ t in 𝓝 x, ∀ j, b t (Pi.basisFun ℂ J j) = 0 :=
        eventually_all.mpr fun _ => he _
      exact ha.mono fun t ht => (Pi.basisFun ℂ J).ext ht
    have hp := (hb u).eventually_eq_zero_or_eventually_ne_zero.resolve_left hu
    let K := fun t => b t u • L t - (b t).smulRight (L t u)
    refine ⟨K,fun v => ((hb u).smul (hL v)).sub ((hb v).smul (hL u)),?_,?_⟩
    · filter_upwards [hker] with t ht v k hk
      change (A t *ᵥ (b t u • L t v - b t v • L t u)) k = 0
      rw [mulVec_sub,mulVec_smul,mulVec_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply]
      rcases Finset.mem_insert.mp hk with rfl|hm
      · exact sub_eq_zero.mpr (mul_comm (b t u) (b t v))
      · rw [ht _ _ hm,ht _ _ hm,smul_zero,smul_zero,sub_self]
    · filter_upwards [hp,hfix] with t ht hf
      obtain ⟨c,hc,he⟩ := hf
      refine ⟨b t u * c,mul_ne_zero ht hc,fun v hv => ?_⟩
      have hzero : b t v = 0 := by
        change (A t *ᵥ L t v) i = 0
        rw [he v hv,mulVec_smul,hv,smul_zero]; rfl
      change b t u • L t v - b t v • L t u = _
      rw [he v hv,hzero,zero_smul,sub_zero,mul_smul]

variable [Fintype I]

/-- The kernel may jump in dimension at the centre. Existence of a
nonzero pointwise solution is only needed off the centre. -/
theorem analytic_kernel (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) x)
    (h : ∀ᶠ t in 𝓝[≠] x, ∃ v, v ≠ 0 ∧ A t *ᵥ v = 0) :
    ∃ q : ℝ → J → ℂ, AnalyticAt ℝ q x ∧ q x ≠ 0 ∧
      ∀ᶠ t in 𝓝 x, A t *ᵥ q t = 0 := by
  obtain ⟨L,hL,hker,hfix⟩ := eliminate hA Finset.univ
  obtain ⟨u,hu⟩ : ∃ u, ¬ ∀ᶠ t in 𝓝 x, L t u = 0 := by
    by_contra! he
    have ha : ∀ᶠ t in 𝓝 x, ∀ j, L t (Pi.basisFun ℂ J j) = 0 :=
      eventually_all.mpr fun _ => he _
    obtain ⟨t,⟨⟨c,hc,hf⟩,v,hv,heq⟩,ht⟩ :=
      ((hfix.and h).and (ha.filter_mono nhdsWithin_le_nhds)).exists
    have hz : L t = 0 := (Pi.basisFun ℂ J).ext ht
    have hn := hf v heq
    rw [hz, LinearMap.zero_apply] at hn
    exact (smul_ne_zero hc hv) hn.symm
  obtain ⟨n,q,hq,hx,he⟩ := (hL u).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hu
  refine ⟨q,hq,hx,?_⟩
  have ha (i : I) : ∀ᶠ t in 𝓝 x, (A t *ᵥ q t) i = 0 := by
    apply (analytic_row hA hq i).frequently_zero_iff_eventually_zero.mp
    apply Eventually.frequently
    filter_upwards [hker.filter_mono nhdsWithin_le_nhds,
      he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht heq hne
    have hf := ht u i (Finset.mem_univ _)
    rw [heq,mulVec_smul,Pi.smul_apply] at hf
    exact (smul_eq_zero_iff_right (pow_ne_zero n (sub_ne_zero.mpr hne))).mp hf
  exact (eventually_all.mpr ha).mono fun t ht => funext ht

end XXZ.AnnalsGibbs.Q
