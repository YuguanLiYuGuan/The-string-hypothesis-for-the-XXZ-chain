import AnnalsGibbs.QIndependent
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Order.IntermediateValue

/-! Elimination for all spectral evaluations, with no prescribed
interpolation degree. For a fixed parameter, finitely many evaluations
suffice by finite dimensionality of the space of coefficient vectors.
Along a branch we instead eliminate over analytic germs. -/
noncomputable section
open Matrix Filter
open scoped Topology Classical
namespace XXZ.AnnalsGibbs.Q

variable {I J : Type} [Fintype J] [DecidableEq J]

/-- The set of equations may now be infinite. -/
theorem kernel_of_all_minors {C : Matrix I J ℂ} (h : MinorsVanish C) :
    ∃ q, q ≠ 0 ∧ C *ᵥ q = 0 := by
  obtain ⟨f,hf,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range C)
  choose r hr using hf
  have hh : MinorsVanish (C.submatrix r id) := fun p => h (r ∘ p)
  obtain ⟨q,hq,hk⟩ := kernel_of_minors hh
  refine ⟨q,hq,funext fun i => ?_⟩
  have hm : C i ∈ Submodule.span ℂ (Set.range f) := by
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self i)
  apply Submodule.span_induction (p := fun v _ => v ⬝ᵥ q = 0) _ _ _ _ hm
  · rintro _ ⟨k,rfl⟩
    rw [← hr k]
    exact congrFun hk k
  · exact zero_dotProduct q
  · intro a b _ _ ha hb
    rw [add_dotProduct,ha,hb,add_zero]
  · intro a v _ hv
    rw [smul_dotProduct,hv,smul_zero]

variable {A : ℝ → Matrix I J ℂ} {x : ℝ}

omit [DecidableEq J] in
theorem kernel_germ (ha : ∀ i j, AnalyticAt ℝ (fun t => A t i j) x)
    (h : ∀ᶠ t in 𝓝[≠] x, ∃ q, q ≠ 0 ∧ A t *ᵥ q = 0)
    (s : Finset J) (L : ℝ → (J → ℂ) →ₗ[ℂ] (J → ℂ))
    (hL : ∀ v, AnalyticAt ℝ (fun t => L t v) x)
    (hz : ∀ j ∉ s, ∀ t, L t (Pi.basisFun ℂ J j) = 0)
    (hfix : ∀ᶠ t in 𝓝[≠] x, ∃ c : ℂ, c ≠ 0 ∧ ∀ v, A t *ᵥ v = 0 → L t v = c • v) :
    ∃ q : ℝ → J → ℂ, AnalyticAt ℝ q x ∧ q x ≠ 0 ∧
      ∀ i, ∀ᶠ t in 𝓝 x, (A t *ᵥ q t) i = 0 := by
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    let e := Pi.basisFun ℂ J
    by_cases h0 : ∀ i j, ∀ᶠ t in 𝓝 x, (A t *ᵥ L t (e j)) i = 0
    · obtain ⟨j,hj⟩ : ∃ j, ¬ ∀ᶠ t in 𝓝 x, L t (e j) = 0 := by
        by_contra! he
        obtain ⟨t,⟨⟨c,hc,hf⟩,v,hv,heq⟩,ht⟩ :=
          ((hfix.and h).and ((eventually_all.mpr he).filter_mono nhdsWithin_le_nhds)).exists
        have hzero : L t = 0 := e.ext ht
        have hn := hf v heq
        rw [hzero,LinearMap.zero_apply] at hn
        exact (smul_ne_zero hc hv) hn.symm
      obtain ⟨n,q,hq,hx,he⟩ := (hL (e j)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hj
      refine ⟨q,hq,hx,fun i => (analytic_row ha hq i).frequently_zero_iff_eventually_zero.mp
        (Eventually.frequently ?_)⟩
      filter_upwards [(h0 i j).filter_mono nhdsWithin_le_nhds,
        he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht heq hne
      rw [heq,mulVec_smul,Pi.smul_apply] at ht
      exact (smul_eq_zero_iff_right (pow_ne_zero n (sub_ne_zero.mpr hne))).mp ht
    rw [not_forall] at h0
    obtain ⟨i,hi⟩ := h0
    rw [not_forall] at hi
    obtain ⟨j,hj⟩ := hi
    have hjs : j ∈ s := by
      by_contra hn
      apply hj
      exact .of_forall fun t => by rw [show L t (e j) = 0 from hz j hn t,mulVec_zero]; rfl
    let b : ℝ → (J → ℂ) →ₗ[ℂ] ℂ := fun t =>
      (LinearMap.proj i).comp ((A t).mulVecLin.comp (L t))
    have hb (v : J → ℂ) : AnalyticAt ℝ (fun t => b t v) x := analytic_row ha (hL v) i
    have hp := (hb (e j)).eventually_eq_zero_or_eventually_ne_zero.resolve_left hj
    let K := fun t => b t (e j) • L t - (b t).smulRight (L t (e j))
    apply ih (s.erase j) (Finset.erase_ssubset hjs) K
      (fun v => ((hb (e j)).smul (hL v)).sub ((hb v).smul (hL (e j))))
    · intro k hk t
      change b t (e j) • L t (e k) - b t (e k) • L t (e j) = 0
      by_cases hkj : k = j
      · rw [hkj,sub_self]
      have hke : L t (e k) = 0 := hz k (fun hks => hk (Finset.mem_erase.mpr ⟨hkj,hks⟩)) t
      have hbe : b t (e k) = 0 := by
        change (A t *ᵥ L t (e k)) i = 0
        rw [hke,mulVec_zero]; rfl
      rw [hke,hbe,smul_zero,zero_smul,sub_self]
    · filter_upwards [hp,hfix] with t ht hf
      obtain ⟨c,hc,he⟩ := hf
      refine ⟨b t (e j) * c,mul_ne_zero ht hc,fun v hv => ?_⟩
      have hzero : b t v = 0 := by
        change (A t *ᵥ L t v) i = 0
        rw [he v hv,mulVec_smul,hv,smul_zero]; rfl
      change b t (e j) • L t v - b t v • L t (e j) = _
      rw [he v hv,hzero,zero_smul,sub_zero,mul_smul]

/-- Uniqueness of analytic continuation makes the neighbourhood
independent of the spectral evaluation. -/
theorem analytic_kernel_all
    (ha : ∀ᶠ t in 𝓝 x, ∀ i j, AnalyticAt ℝ (fun z => A z i j) t)
    (h : ∀ᶠ t in 𝓝[≠] x, MinorsVanish (A t)) :
    ∃ q : ℝ → J → ℂ, AnalyticAt ℝ q x ∧ q x ≠ 0 ∧
      ∀ᶠ t in 𝓝 x, A t *ᵥ q t = 0 := by
  obtain ⟨q,hq,hx,he⟩ := kernel_germ ha.self_of_nhds (h.mono fun _ => kernel_of_all_minors)
    Finset.univ (fun _ => LinearMap.id) (fun _ => analyticAt_const) (by simp)
    (.of_forall fun _ => ⟨1,one_ne_zero,by simp⟩)
  refine ⟨q,hq,hx,?_⟩
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ha.and hq.eventually_analyticAt)
  filter_upwards [Ioo_mem_nhds hab.1 hab.2] with t ht
  funext i
  have hu : AnalyticOnNhd ℝ (fun z => (A z *ᵥ q z) i) (Set.Ioo a b) :=
    fun z hz => analytic_row (hs hz).1 (hs hz).2 i
  exact hu.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hab (he i) ht

end XXZ.AnnalsGibbs.Q
