import AFYTailLocal

/-! Theorem 6.3(3). Conditional on the bound for positions near the excluded
points and at infinity, the interval counts give weak convergence on the
whole real domain of representatives.

The target tail estimate follows from inner regularity, using
MeasurableSet.exists_isCompact_sdiff_lt in mathlib v4.36.0 (Apache 2.0),
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Regular.lean#L843.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory XXZ.StringsIX.GridIX
open scoped Topology ENNReal
set_option autoImplicit false

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {R : Regime} {e : Bdry} {A : ∀ n, Ω n → Set ℝ} {T : ℝ → ℝ}

theorem available_inner_ae (R : Regime) (e : Bdry) :
    R.inner e =ᵐ[volume] R.centres e := by
  have hsub : R.inner e ⊆ R.centres e := fun _ hx => hx.1
  refine ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr hsub, measure_empty], ?_⟩
  apply measure_mono_null _ ((countable_range (fun k : ℤ => (k : ℝ) * R.p.re / 2)).measure_zero volume)
  intro x hx
  by_contra hn
  exact hx.2 ⟨hx.1, fun k he => hn ⟨k, by linarith⟩⟩

theorem HasDensity.available_finite (h : HasDensity R P e A T) (ho : IsOpen (R.inner e))
    (ht : EndpointTight R P e A) :
    ∀ᶠ p : Sigma Ω in Raw.likely P, (A p.1 p.2 ∩ R.centres e).Finite := by
  obtain ⟨K, hc, hk, hs⟩ := ht 1 one_pos
  have hf : ∀ᶠ p : Sigma Ω in Raw.likely P, (A p.1 p.2 ∩ K).Finite := by
    apply IsCompact.induction_on (p := fun S =>
      ∀ᶠ p : Sigma Ω in Raw.likely P, (A p.1 p.2 ∩ S).Finite) hc
    · simp
    · intro S U hsu hu
      exact hu.mono fun p hp => hp.subset (fun _ hx => ⟨hx.1, hsu hx.2⟩)
    · intro S U hs' hu
      filter_upwards [hs', hu] with p hp hq
      rw [inter_union_distrib_left]
      exact hp.union hq
    · intro x hx
      obtain ⟨a,b,hab,hn,hi⟩ := exists_Icc_mem_subset_of_mem_nhds (ho.mem_nhds (hk hx))
      exact ⟨Icc a b, mem_nhdsWithin_of_mem_nhds hn, h.finite (hab.1.trans hab.2) hi⟩
  filter_upwards [hs, hf] with p hp hq
  refine (hp.1.union hq).subset ?_
  intro x hx
  by_cases hxK : x ∈ K
  · exact Or.inr ⟨hx.1, hxK⟩
  · exact Or.inl ⟨hx, hxK⟩

namespace Available

theorem cdf (h : HasDensity R P e A T) (hi : IntegrableOn T (R.centres e))
    (hp : 0 ≤ᵐ[volume.restrict (R.centres e)] T) (ho : IsOpen (R.inner e))
    (ht : EndpointTight R P e A) (J : Set ℝ) (hm : MeasurableSet J)
    (hj : ∀ a b, ∃ c d, J ∩ Icc a b = Icc c d) :
    Tendsto (fun p => (availableMeasure R e A p J : ℝ)) (Raw.likely P)
      (𝓝 (availableLimit R e T hi hp J : ℝ)) := by
  let ν := (availableLimit R e T hi hp : Measure ℝ)
  have he : ν.real (J ∩ R.inner e) = ν.real J := by
    dsimp only [ν]
    rw [availableLimit_apply hi hp (hm.inter ho.measurableSet), availableLimit_apply hi hp hm,
      inter_assoc, inter_eq_self_of_subset_left (show R.inner e ⊆ R.centres e from fun _ hx => hx.1)]
    exact setIntegral_congr_set (ae_eq_set_inter .rfl (available_inner_ae R e))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨K, hc, hk, hs⟩ := ht (ε / 3) he3
  obtain ⟨B, hb, hb', hbν⟩ := ho.measurableSet.exists_isCompact_sdiff_lt
    (measure_ne_top ν _) (ENNReal.ofReal_pos.mpr he3).ne'
  obtain ⟨S, hsub, hsu, hms, _, hlocal⟩ :=
    cover h hi hp ho (hc.union hb') (union_subset hk hb) J hj
  have hsc : S ⊆ R.centres e := fun _ hx => (hsu hx).1
  have htarget : ν.real (J ∩ S) ≤ ν.real J ∧ ν.real J ≤ ν.real (J ∩ S) + ε/3 := by
    refine ⟨measureReal_mono inter_subset_left, ?_⟩
    have hdiff : ν.real ((J ∩ R.inner e) \ S) < ε/3 :=
      lt_of_le_of_lt (measureReal_mono (s₂ := R.inner e \ B)
        (fun _ hx => ⟨hx.1.2, fun hy => hx.2 (hsub (Or.inr hy))⟩))
        (ENNReal.toReal_lt_of_lt_ofReal hbν)
    have he' := measureReal_inter_add_sdiff (μ := ν) (s := J ∩ R.inner e) hms
    rw [inter_assoc, inter_eq_self_of_subset_right hsu, he] at he'
    linarith
  filter_upwards [hs, h.available_finite ho ht, (Metric.tendsto_nhds.mp hlocal.2) _ he3]
    with p htail hfin hnear
  let Z := A p.1 p.2 ∩ R.centres e
  let N : ℝ := ((e.r * (p.1+2) : ℕ) : ℝ)
  have hN : 0 < N := by cases e <;> simp only [N, Bdry.r] <;> positivity
  have hsmall : (((J ∩ Z) \ S).ncard : ℝ) / N ≤ ε / 3 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hN.le) htail.2
    exact_mod_cast ncard_le_ncard (s := (J ∩ Z) \ S) (t := Z \ K)
      (fun _ hx => ⟨hx.1.2, fun hy => hx.2 (hsub (Or.inl hy))⟩) htail.1
  have h0 : 0 ≤ (((J ∩ Z) \ S).ncard : ℝ) / N := by positivity
  have ha : J ∩ Z ∩ S = A p.1 p.2 ∩ (J ∩ S) := by
    ext x
    exact ⟨fun h' => ⟨h'.1.2.1,h'.1.1,h'.2⟩, fun h' => ⟨⟨h'.2.1,h'.1,hsc h'.2.2⟩,h'.2.2⟩⟩
  have hc' := ncard_inter_add_ncard_sdiff_eq_ncard (J ∩ Z) S (hfin.subset inter_subset_right)
  rw [ha] at hc'
  change dist (↑(availableMeasure R e A p J) : ℝ) (ν.real J) < ε
  rw [availableMeasure, counting_apply hfin hN]
  change dist (((J ∩ Z).ncard : ℝ) / N) (ν.real J) < ε
  rw [← hc', Nat.cast_add, add_div, Real.dist_eq, abs_lt]
  change dist (((A p.1 p.2 ∩ (J ∩ S)).ncard : ℝ) / N) (ν.real (J ∩ S)) < ε / 3 at hnear
  rw [Real.dist_eq, abs_lt] at hnear
  constructor <;> linarith

end Available

/-- Weak convergence with the actual normalization, on the full real domain
of representatives. The limiting density need not have total mass one. -/
theorem HasDensity.weak_available (h : HasDensity R P e A T) (hi : IntegrableOn T (R.centres e))
    (hp : 0 ≤ᵐ[volume.restrict (R.centres e)] T) (ho : IsOpen (R.inner e))
    (ht : EndpointTight R P e A) :
    Tendsto (availableMeasure R e A) (Raw.likely P) (𝓝 (availableLimit R e T hi hp)) := by
  have H (x : ℝ) := Available.cdf h hi hp ho ht (Iic x) measurableSet_Iic
    (fun a b => ⟨a, min x b, by ext; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto⟩)
  apply weak_any_filter
  · rw [← NNReal.tendsto_coe]
    exact Available.cdf h hi hp ho ht univ MeasurableSet.univ (fun a b => ⟨a,b,univ_inter _⟩)
  intro x y
  rcases le_total x y with hxy | hxy
  · rw [← NNReal.tendsto_coe, position_diff _ hxy]
    exact ((H y).sub (H x)).congr fun i => (position_diff _ hxy).symm
  · simp only [Ioc_eq_empty_of_le hxy]
    simp
    exact tendsto_const_nhds

/-- Each bounded continuous real test, without any periodicity requirement
for the real representatives of a circular domain. -/
theorem HasDensity.available_tests (h : HasDensity R P e A T) (hi : IntegrableOn T (R.centres e))
    (hp : 0 ≤ᵐ[volume.restrict (R.centres e)] T) (ho : IsOpen (R.inner e))
    (ht : EndpointTight R P e A) (g : ℝ → ℝ) (hg : Continuous g)
    (hb : ∃ C, ∀ x, |g x| ≤ C) :
    Tendsto (fun p => ∫ x, g x ∂(availableMeasure R e A p : Measure ℝ))
      (Raw.likely P) (𝓝 (∫ x in R.centres e, g x * T x)) := by
  obtain ⟨C,hC⟩ := hb
  rw [← availableLimit_integral hi hp]
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (h.weak_available hi hp ho ht)
    (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC)

/-- For a prescribed finite collection of tests, finiteness and all the
error bounds hold on the same event of probability tending to one. -/
theorem HasDensity.available_simultaneous (h : HasDensity R P e A T)
    (hi : IntegrableOn T (R.centres e)) (hp : 0 ≤ᵐ[volume.restrict (R.centres e)] T)
    (ho : IsOpen (R.inner e)) (ht : EndpointTight R P e A)
    {ι : Type*} [Finite ι] (g : ι → BoundedContinuousFunction ℝ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ¬ ((A n ω ∩ R.centres e).Finite ∧ ∀ i,
      |(∫ x, g i x ∂(availableMeasure R e A ⟨n,ω⟩ : Measure ℝ)) -
        ∫ x in R.centres e, g i x * T x| < ε)}) atTop (𝓝 0) := by
  change ∀ᶠ p : Sigma Ω in Raw.likely P, (A p.1 p.2 ∩ R.centres e).Finite ∧ ∀ i : ι,
    |(∫ x, g i x ∂(availableMeasure R e A p : Measure ℝ)) -
      ∫ x in R.centres e, g i x * T x| < ε
  refine (h.available_finite ho ht).and ?_
  apply eventually_all.mpr
  intro i
  have hc := h.available_tests hi hp ho ht (g i) (g i).continuous
    ⟨‖g i‖, fun x => (g i).norm_coe_le_norm x⟩
  simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hc) ε hε

#print axioms HasDensity.available_finite
#print axioms HasDensity.weak_available
#print axioms HasDensity.available_tests
#print axioms HasDensity.available_simultaneous
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
