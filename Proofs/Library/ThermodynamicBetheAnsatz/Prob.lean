import AnnalsGibbs.ClaudeTBACore

/-!
Section 5.1 (09_segments.tex, 32–46): from convergence in measure for the product of the sampling law and area to
deterministic sequences of samples, for the comparison of Section 5.2.

Let a family of events B_L be excluded along every deterministic choice of samples whose potentials converge almost
everywhere to a potential with the property of Lemma 5.2.  Then P_L(B_L) → 0 as soon as (3.15) holds in measure for the
product of P_L and area.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open Seg

theorem prob_core' {ι : Type*} [Countable ι] [Nonempty ι] {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)]
    [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (P L)]
    {a : ι → ∀ L, Ω L → ℝ≥0∞} (ha : ∀ i, Tendsto (fun L => ∫⁻ ω, a i L ω ∂P L) atTop (𝓝 0))
    (hf : ∀ i L ω, a i L ω ≠ ⊤) {B : ∀ L, Set (Ω L)}
    (hB : ∀ (φ : ℕ → ℕ) (ω : ∀ k, Ω (φ k)), StrictMono φ → (∀ i, ∑' k, a i (φ k) (ω k) ≠ ⊤) → ∃ k, ω k ∉ B (φ k)) :
    Tendsto (fun L => P L (B L)) atTop (𝓝 0) := by
  obtain ⟨g, hg⟩ := exists_surjective_nat ι
  refine prob_core P (a := fun n => a (g n)) (fun n => ha (g n)) (fun n => hf (g n)) fun φ ω hφ h => hB φ ω hφ fun i => ?_
  obtain ⟨n, rfl⟩ := hg i
  exact h n

/-- A subsequence along which countably many sequences b_i → 0 are summable from the i-th term on. -/
theorem extract_tail {b : ℕ → ℕ → ℝ≥0∞} (hb : ∀ i, Tendsto (b i) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∑' k, b i (φ (k + i)) ≠ ⊤ := by
  have h1 : ∀ n : ℕ, ∀ᶠ k in atTop, ∀ i ≤ n, b i k ≤ 2⁻¹ ^ n := fun n =>
    (Set.finite_Iic n).eventually_all.2 fun i _ => (ENNReal.tendsto_nhds_zero.1 (hb i)) _ (ENNReal.pow_pos (by simp) n)
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_eventually h1
  refine ⟨φ, hφ, fun i => tsum_ne_top_of_le (i := 0) (fun k => ?_) fun k _ => ?_⟩
  · exact ne_top_of_le_ne_top (ENNReal.pow_ne_top (by simp)) (h2 (k+i) i (by omega))
  · exact (h2 (k+i) i (by omega)).trans (pow_le_pow_right_of_le_one' (by simp) (by omega))

/-- Convergence in L¹ on countably many sets gives convergence almost everywhere along a subsequence. -/
theorem ae_subseq {X : Type*} [MeasurableSpace X] {lam : ℕ → Measure X} {g : ℕ → X → ℝ} {g₀ : X → ℝ} (hg : ∀ k, Measurable (g k))
    (hg₀ : Measurable g₀) (h : ∀ i, Tendsto (fun k => ∫⁻ x, ENNReal.ofReal |g k x - g₀ x| ∂lam i) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∀ᵐ x ∂lam i, Tendsto (fun k => g (φ k) x) atTop (𝓝 (g₀ x)) := by
  obtain ⟨φ, hφ, h1⟩ := extract_tail h
  refine ⟨φ, hφ, fun i => ?_⟩
  have h2 := ae_of_sum (lam := lam i) (g := fun k x => ENNReal.ofReal |g (φ (k+i)) x - g₀ x|)
    (fun k => ((continuous_abs.measurable.comp ((hg _).sub hg₀)).ennreal_ofReal).aemeasurable) (h1 i)
  filter_upwards [h2] with x hx
  rw [← tendsto_add_atTop_iff_nat i, tendsto_iff_dist_tendsto_zero]
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx
  refine h3.congr fun k => ?_
  simp only [Function.comp]
  rw [ENNReal.toReal_ofReal (abs_nonneg _), Real.dist_eq]

/-- The compact boxes exhausting the strip |u| < t. -/
def Kbox (t : ℝ) (n : ℕ) : Set (ℝ × ℝ) := Icc (-(n:ℝ)) n ×ˢ Icc (-(t * (n / (n+1)))) (t * (n / (n+1)))

theorem Kbox_compact (t : ℝ) (n : ℕ) : IsCompact (Kbox t n) := isCompact_Icc.prod isCompact_Icc

theorem Kbox_lt {t : ℝ} (ht : 0 < t) {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ Kbox t n) : |p.2| < t := by
  have h1 := abs_le.2 hp.2
  refine h1.trans_lt ?_
  have : (n:ℝ) / (n+1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  nlinarith

theorem Kbox_mem {t : ℝ} (ht : 0 < t) {p : ℝ × ℝ} (hp : |p.2| < t) : ∀ᶠ n : ℕ in atTop, p ∈ Kbox t n := by
  have h1 : Tendsto (fun n : ℕ => t * ((n:ℝ) / (n+1))) atTop (𝓝 (t * 1)) := (tendsto_natCast_div_add_atTop (1:ℝ)).const_mul t
  rw [mul_one] at h1
  filter_upwards [h1.eventually (lt_mem_nhds hp), eventually_ge_atTop ⌈|p.1|⌉₊] with n h2 h3
  exact ⟨abs_le.1 (Nat.ceil_le.1 h3), abs_le.1 h2.le⟩

section Main
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {Γ : Axis.Chars X μ} (h : Axis.Heights M Γ)
  {mX : Measure ℝ} [SFinite mX] [IsFiniteMeasureOnCompacts (mX.prod (volume : Measure ℝ))] {pr : ℝ → X} {sec : X → ℝ}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

/-- The failure set of (3.15) at length L in the set K, with tolerance ε. -/
def Fail (I : ℕ → X → ℝ → ℝ) (pr : ℝ → X) (N : ℝ) (F : ℕ → ℕ → ℂ → ℂ) (i j : ℕ) (K : Set (ℝ × ℝ)) (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ K ∧ ¬ (F i j (wL (p.1, p.2 - (i+j)*h.t)) ≠ 0 ∧
    |lg N (F i j (wL (p.1, p.2 - (i+j)*h.t))) - (h.U (pr p.1) (p.2 + ((i:ℝ) - j)*h.t) + I (j-i) (pr p.1) p.2)| < ε)}

/-- (3.15) in measure for the product of the law and area: for all i < j, every compact subset K of the strip |y| < t
and every ε > 0, the mean area of the set of x + iy in K at which F_ij vanishes or its normalized logarithm differs from
𝓗(x, y + (i-j)t) + I_{j-i}(x,y) by at least ε tends to zero.  The spectral parameter is w = x + i(y - (i+j)t), so that
x + iy is the midpoint of the segment (i,j). -/
def LimitAB (I : ℕ → X → ℝ → ℝ) (pr : ℝ → X) (mX : Measure ℝ) (N : ℕ → ℝ) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) : Prop :=
  ∀ i j : ℕ, i < j → ∀ K : Set (ℝ × ℝ), IsCompact K → (∀ p ∈ K, |p.2| < h.t) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L => ∫⁻ ω, (mX.prod volume) (Fail h I pr (N L) (F L ω) i j K ε) ∂P L) atTop (𝓝 0)

theorem prob_main {H : ℕ → X → ℝ} {I : ℕ → X → ℝ → ℝ} (hH : ∀ n, BM (H (n+1))) (hp : ∀ n x, 0 < H (n+1) x)
    (hI : h.Momentum H I) (hK : ∀ y x, h.Ki (-y) x = -h.Ki y x) (hU : ∀ x u, h.U x (-u) = h.U x u)
    (hsec : QuasiMeasurePreserving sec μ mX) (hps : ∀ x, pr (sec x) = x)
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {e : ℕ → ℕ → ℂ → ℂ}
    (hE : ∀ l : ℕ, ∀ᵐ p ∂(mX.prod volume), (∀ k, e k l (wL p) ≠ 0) ∧
      Tendsto (fun k => lg (N k) (e k l (wL p))) atTop (𝓝 (h.U (pr p.1) (p.2 + 2*l*h.t))))
    {Q : ∀ L, Ω L → ℂ → ℂ} {Vr : ∀ L, Ω L → X → ℝ → ℝ} {κr : ∀ L, Ω L → ℝ}
    (hQ : ∀ L ω, ∀ᵐ p ∂(mX.prod volume), Q L ω (wL p) ≠ 0 ∧ lg (N L) (Q L ω (wL p)) = Vr L ω (pr p.1) p.2 + κr L ω)
    (hF : LimitAB h P I pr mX N fun L ω i j => fused (e L) (Q L ω) h.t i j)
    {mass : ∀ L, Ω L → ℝ} {ν : ℝ} (hmass : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |mass L ω - ν|}) atTop (𝓝 0))
    {B : ∀ L, Set (Ω L)}
    (hcomp : ∀ (φ : ℕ → ℕ) (ω : ∀ k, Ω (φ k)), StrictMono φ → Tendsto (fun k => mass (φ k) (ω k)) atTop (𝓝 ν) →
      ∃ (ψ : ℕ → ℕ) (V₀ : X → ℝ → ℝ), StrictMono ψ ∧ (∀ x u, V₀ x (-u) = V₀ x u) ∧
        (∀ᵐ p ∂(mX.prod volume), Tendsto (fun k => Vr (φ (ψ k)) (ω (ψ k)) (pr p.1) p.2) atTop (𝓝 (V₀ (pr p.1) p.2))) ∧
        ((∀ᵐ q ∂(μ.prod (volume.restrict (Ioo (0:ℝ) h.t))), h.Propagates V₀ I q.1 q.2) →
          ∃ k, ω (ψ k) ∉ B (φ (ψ k)))) :
    Tendsto (fun L => P L (B L)) atTop (𝓝 0) := by
  classical
  have ht := h.t_pos
  let a : (ℕ × ℕ × ℕ) ⊕ ℕ → ∀ L, Ω L → ℝ≥0∞ := Sum.elim
    (fun s L ω => if s.1 < s.2.1 then
      (mX.prod volume) (Fail h I pr (N L) (fun i j => fused (e L) (Q L ω) h.t i j) s.1 s.2.1 (Kbox h.t s.2.2) (1/((s.2.2:ℝ)+1))) else 0)
    (fun n L ω => {ω | 1/((n:ℝ)+1) ≤ |mass L ω - ν|}.indicator 1 ω)
  have ha : ∀ i, Tendsto (fun L => ∫⁻ ω, a i L ω ∂P L) atTop (𝓝 0) := by
    rintro (⟨i, j, n⟩ | n)
    · by_cases hij : i < j
      · have h1 := hF i j hij (Kbox h.t n) (Kbox_compact _ _) (fun p hp => Kbox_lt ht hp) (1/((n:ℝ)+1)) (by positivity)
        refine h1.congr fun L => ?_
        simp only [a, Sum.elim_inl, ite_eq_left hij]
      · refine tendsto_const_nhds.congr fun L => ?_
        simp only [a, Sum.elim_inl, ite_eq_right hij, lintegral_zero]
    · refine (hmass (1/((n:ℝ)+1)) (by positivity)).congr fun L => ?_
      simp only [a, Sum.elim_inr]
      rw [lintegral_indicator_one (MeasurableSet.of_discrete)]
  have hf : ∀ i L ω, a i L ω ≠ ⊤ := by
    rintro (⟨i, j, n⟩ | n) L ω
    · simp only [a, Sum.elim_inl]
      split_ifs
      · refine ne_top_of_le_ne_top (Kbox_compact h.t n).measure_lt_top.ne (measure_mono fun p hp => hp.1)
      · simp
    · simp only [a, Sum.elim_inr]
      by_cases hω : ω ∈ {ω | 1/((n:ℝ)+1) ≤ |mass L ω - ν|}
      · rw [indicator_of_mem hω]; simp
      · rw [indicator_of_notMem hω]; simp
  refine prob_core' P ha hf fun φ ω hφ hsum => ?_
  -- the masses converge
  have hm : Tendsto (fun k => mass (φ k) (ω k)) atTop (𝓝 ν) := by
    rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hsum (.inr n))
    have h2 := h1.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ≥0∞) < 1))
    obtain ⟨k₀, h3⟩ := eventually_atTop.1 h2
    refine ⟨k₀, fun k hk => ?_⟩
    have h4 := h3 k (by omega)
    rw [Real.dist_eq]
    refine lt_trans (not_le.1 fun h5 => ?_) hn
    simp only [a, Sum.elim_inr] at h4
    rw [indicator_of_mem (by exact h5)] at h4
    exact lt_irrefl _ h4
  obtain ⟨ψ, V₀, hψ, hVe, hV, hfin⟩ := hcomp φ ω hφ hm
  -- (3.15) almost everywhere along the sequence
  have hF' : ∀ i j : ℕ, i < j → ∀ᵐ p ∂(mX.prod volume), |p.2| < h.t →
      (∀ᶠ k in atTop, fused (e (φ k)) (Q (φ k) (ω k)) h.t i j (wL (p.1, p.2 - (i+j)*h.t)) ≠ 0) ∧
      Tendsto (fun k => lg (N (φ k)) (fused (e (φ k)) (Q (φ k) (ω k)) h.t i j (wL (p.1, p.2 - (i+j)*h.t)))) atTop
        (𝓝 (h.U (pr p.1) (p.2 + ((i:ℝ) - j)*h.t) + I (j-i) (pr p.1) p.2)) := by
    intro i j hij
    have h1 : ∀ᵐ p ∂(mX.prod volume), ∀ n : ℕ, ∀ᶠ k in atTop,
        p ∉ Fail h I pr (N (φ k)) (fun i j => fused (e (φ k)) (Q (φ k) (ω k)) h.t i j) i j (Kbox h.t n) (1/((n:ℝ)+1)) := by
      refine ae_all_iff.2 fun n => ae_eventually_notMem ?_
      have h2 := hsum (.inl (i, j, n))
      simp only [a, Sum.elim_inl, ite_eq_left hij] at h2
      exact h2
    filter_upwards [h1] with p hp hpt
    have h2 : ∀ᶠ n : ℕ in atTop, ∀ᶠ k in atTop, fused (e (φ k)) (Q (φ k) (ω k)) h.t i j (wL (p.1, p.2 - (i+j)*h.t)) ≠ 0 ∧
        |lg (N (φ k)) (fused (e (φ k)) (Q (φ k) (ω k)) h.t i j (wL (p.1, p.2 - (i+j)*h.t))) -
          (h.U (pr p.1) (p.2 + ((i:ℝ) - j)*h.t) + I (j-i) (pr p.1) p.2)| < 1/((n:ℝ)+1) := by
      filter_upwards [Kbox_mem ht hpt] with n hn
      filter_upwards [hp n] with k hk
      by_contra h3
      exact hk ⟨hn, h3⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨n, hn⟩ := h2.exists
      exact hn.mono fun k hk => hk.1
    · rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨n, h3, h4⟩ := (h2.and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))).exists
      filter_upwards [h3] with k hk
      rw [Real.dist_eq]
      exact hk.2.trans h4
  have hψ' := hψ.tendsto_atTop
  have hφψ := (hφ.comp hψ).tendsto_atTop
  refine (hfin ?_).imp' ψ fun k hk => hk
  refine propagates_ae h hH hp hI hK hU hVe hsec hps (segLimits_ae h (N := fun k => N (φ (ψ k))) (κ := fun k => κr (φ (ψ k)) (ω (ψ k)))
    (e := fun k => e (φ (ψ k))) (Q := fun k => Q (φ (ψ k)) (ω (ψ k))) (Vk := fun k => Vr (φ (ψ k)) (ω (ψ k)))
    (hN.comp hφψ) (fun l => ?_) (fun k => hQ _ _) hV fun i j hij => ?_)
  · filter_upwards [hE l] with p hp using ⟨fun k => hp.1 _, hp.2.comp hφψ⟩
  · filter_upwards [hF' i j hij] with p hp hpt using ⟨hψ'.eventually (hp hpt).1, (hp hpt).2.comp hψ'⟩

end Main

#print axioms ae_subseq
#print axioms prob_main

end XXZ.AnnalsGibbs.TBA.Lim
