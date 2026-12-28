import Bridge.StepsSeq
import AnnalsGibbs.ClaudeTBAPeriod
import AnnalsGibbs.ClaudeTBAGapC31
import AnnalsGibbs.ClaudeTBACheckE

/-!
Section 5.1 for the finite chains with Δ = cos πα, 0 < α ≤ 1/2 (09_segments.tex:1-19, 29-75, 97-145, 149-167).

The samples of the length L are the vectors i of an orthonormal basis V_L of joint eigenvectors in the sector N = m_L with the
Gibbs law e^{-bE}, m_L/L → ν ∈ (0,1), p_z(b,z) = ν - 1/2, and r_L(i) are the roots of the Baxter polynomial with the losses of
degree.  The chains are periodic with a twist or open with two end fields, and b is an arbitrary real number.

The row j of the table of Section 4.3 has the lengths u_j, v_j, the width c_j and the sign σ_j; D = D_j = u_j + v_j, a = πα, and
`len α` is the number of the rows, ∞ for irrational α.  A strict segment (i,k) of length at least two has the length D_j of a row,
and its midpoint is x + i(φ_D + y) with |y| < πc_j (`Ang.strict_hT`).  The translation w → w + 2iη gives i = 0, so the statements
are for the segment (0,D) at w = x + i(φ_D + y) - Dη.  V_L is the potential (5.1) of the measure μ_L = (rL)⁻¹ Σ_k δ_{w_k}.

* `rate_pos_plane`, `xi_small_plane`, `xi_plane`: Lemma 5.1.
* `exists_weak`: subsequences along which the measures μ_L converge weakly and the potentials V_L converge almost everywhere.
* `diff_plane`: (5.3) in probability for the potentials V_L, for all rows at irrational and at rational angles.
* `weak_plane`: (5.3) for all weak limits of μ_L along almost every sequence of samples.
* `count_plane`, `area_plane`, `exc_plane`: the exceptional segments at an irrational angle.
* `cycle_plane`: Z_{0s} and W_{0s} for the full period at a rational angle.

Convergence is in measure for the product of the sampling law and area on compact sets, as fixed in 09_segments.tex:32-34.  There
is no premise on the chain.  Not stated for the chains: the convergence in W^{1,p}_loc and Δ_wV = 2πμ of (5.2),
09_segments.tex:20-28, which `grad_line` and `grad_circ` give for arbitrary measures.  (5.4) is in `StepsChildren.lean`, and the
strict segments of a period, 09_segments.tex:145-148, are in `StepsAnglePeriod.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang
open Axis (Cyl VC)
open scoped LogQuad
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed)
open Gibbs.Bond (pressure)

/-- The functions I_{D_j} of (3.16), (4.28) exist for all real b, z and all rows j. -/
theorem data_plane {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α →
    DataRow α b z j (JD α (hE (len α) α b z) j) := fun _ h2 h3 =>
  have h4 := Ang.exists_I (isLen_len h0 h1) b z h2 h3
  ⟨h4.1, h4.2.1, h4.2.2⟩

/-- If the means of functions f_L ≥ 0 tend to zero, they are at least δ > 0 with probability tending to zero. -/
theorem prob_of_mean {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
    {f : ∀ L, Ω L → ℝ≥0∞} (h : Tendsto (fun L => ∫⁻ ω, f L ω ∂P L) atTop (𝓝 0)) {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδ' : δ ≠ ⊤) :
    Tendsto (fun L => P L {ω | δ ≤ f L ω}) atTop (𝓝 0) := by
  have h2 := ENNReal.Tendsto.div_const h (.inr hδ)
  rw [ENNReal.zero_div] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun L => zero_le) fun L =>
    meas_ge_le_lintegral_div Measurable.of_discrete.aemeasurable hδ hδ'

/-- From a rate to one exponent.  Let R > 0 almost everywhere on a compact set K.  If, for every ε > 0, the mean area of the
points of K with the property D_L(ω) or e^{-N(R-ε)} ≤ X_L(ω) tends to zero, then for every δ > 0 there is γ > 0 such that the area
of the points of K with D_L(ω) or e^{-γN} ≤ X_L(ω) is less than δ with probability tending to one. -/
theorem exp_of_rate {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) {R : ℝ × ℝ → ℝ} (hR : Measurable R) (hpos : ∀ᵐ p : ℝ × ℝ, p ∈ K → 0 < R p) {N : ℕ → ℝ}
    (hN : ∀ L, 0 ≤ N L) {D : ∀ L, Ω L → ℝ × ℝ → Prop} {X : ∀ L, Ω L → ℝ × ℝ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ∫⁻ ω, volume {p ∈ K | D L ω p ∨ Real.exp (-N L * (R p - ε)) ≤ X L ω p} ∂P L)
      atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ Tendsto (fun L => P L {ω | ENNReal.ofReal δ ≤
      volume {p ∈ K | D L ω p ∨ Real.exp (-(γ * N L)) ≤ X L ω p}}) atTop (𝓝 0) := by
  have hδ2 : 0 < ENNReal.ofReal (δ/2) := ENNReal.ofReal_pos.2 (by linarith)
  have h2 := XiP.vol_zero hK (S := fun n : ℕ => {p ∈ K | R p ≤ 2 * (1/((n:ℝ)+1))})
    (fun n => hK.measurableSet.inter (measurableSet_le hR measurable_const)) (fun n p hp => hp.1) (hpos.mono fun p hp hpK => by
      have h3 : 0 < R p / 2 := half_pos (hp hpK)
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h3)] with n hn h4
      exact absurd h4.2 (not_le.2 (by linarith)))
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds hδ2)).exists
  have hγ : 0 < 1/((n:ℝ)+1) := by positivity
  refine ⟨1/((n:ℝ)+1), hγ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (prob_of_mean (h _ hγ) hδ2.ne' ENNReal.ofReal_ne_top) (fun L => zero_le) fun L => measure_mono fun ω hω => ?_⟩
  generalize 1/((n:ℝ)+1) = γ at *
  by_contra h3
  rw [mem_ofPred_eq, not_le] at h3
  rw [mem_ofPred_eq] at hω
  refine absurd hω (not_le.2 ?_)
  calc _ ≤ volume {p ∈ K | R p ≤ 2 * γ} + volume {p ∈ K | D L ω p ∨ Real.exp (-N L * (R p - γ)) ≤ X L ω p} := by
        refine (measure_mono fun p hp => ?_).trans (measure_union_le _ _)
        by_cases h5 : R p ≤ 2 * γ
        · exact Or.inl ⟨hp.1, h5⟩
        · refine Or.inr ⟨hp.1, hp.2.imp id fun h6 => le_trans (Real.exp_le_exp.2 ?_) h6⟩
          nlinarith [mul_nonneg (hN L) (by linarith : 0 ≤ R p - 2 * γ)]
    _ < ENNReal.ofReal (δ/2) + ENNReal.ofReal (δ/2) := ENNReal.add_lt_add hn h3
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

/-- A finite measure on the cylinder with its two ends is determined by its image on the sphere. -/
theorem sph_injective {μ μ' : Measure Cyl} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] (h : sph μ = sph μ') : μ = μ' := by
  have h1 : μ.map zeta = μ'.map zeta := congrArg (fun ρ : FiniteMeasure (OnePoint ℂ) => (ρ : Measure (OnePoint ℂ))) h
  have h2 := congrArg (Measure.comap zeta) h1
  rwa [Raw.zeta_embedding.comap_map, Raw.zeta_embedding.comap_map] at h2

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
  (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)

set_option quotPrecheck false in
/-- The edge factors h_l of (eq:edge) at the length L. -/
local notation "𝐡[" L "]" => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L
set_option quotPrecheck false in
/-- The number rL. -/
local notation "𝐍[" L "]" => (((ends per a g).r * L : ℕ) : ℝ)

/-! ### Lemma 5.1 -/

omit [∀ L, Nonempty (Sector L (m L))] in
/-- **The rate of Lemma 5.1 is positive** at almost every point of the strip |y| < πc_j, for all real b, z and all rows j.  It is
the smaller of the exponents of |a_L|⁻¹ and |a_R|⁻¹ for the children longer than one, given by the limits (3.15). -/
theorem rate_pos_plane (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α j).c → 0 < rate α (hE (len α) α b z) j p := by
  obtain ⟨ν, m, hν, hν', hm, hn, hz⟩ := AxPass.exists_density b z (Real.cos (π*α))
  have : ∀ L, Nonempty (Sector L (m L)) := fun L => Q.Generic.sector_index_nonempty (hm L)
  choose V f hV using fun L => exists_joint false L (m L) (π*α) 0 0
  choose q hF using fun L => (hV L).fixed
  obtain ⟨r, hr⟩ := exists_roots hF
  have hI := data_plane h0 h1 b z
  exact rate_pos (gibbs false (π*α) 0 0 V b) (isLen_len h0 h1) b z (fun j h2 h3 => (hI j h2 h3).harm)
    (fun j h2 h3 => (hI j h2 h3).zero) (fun j h2 h3 => (hI j h2 h3).normal) (ends false 0 0) r (conj_plane hF hr)
    (num hn _ _) (lim_plane hF hr h0 h1 hm hν hν' hn hz hI) hj hj2

include hF hr h0 h1 hm hν hν' hn hz in
/-- **Lemma 5.1 with the rate** (09_segments.tex:97-141): for every row j and a compact subset K of the strip |y| < πc_j the mean
over the samples of the area of the points of K at which a denominator of ξ, a_L, a_R vanishes or
|ξ| + |a_L| + |a_R| ≥ e^{-rL(rate - ε)} tends to zero.  ξ, a_L, a_R belong to the segment (0,D_j) split at its interior
maximum. -/
theorem xi_small_plane {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : ∀ p ∈ K, |p.2| < π * (row α j).c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => ∫⁻ i, volume {p ∈ K | xiDen 𝐡[L] (Qplane (r L i)) α j p = 0 ∨
      Real.exp (-𝐍[L] * (rate α (hE (len α) α b z) j p - ε)) ≤ xiSum 𝐡[L] (Qplane (r L i)) α j p}
        ∂gibbs per (π*α) a g V b L) atTop (𝓝 0) :=
  have hI := data_plane h0 h1 b z
  xi_small _ (isLen_len h0 h1) b z (fun j h2 h3 => (hI j h2 h3).harm) (fun j h2 h3 => (hI j h2 h3).zero)
    (fun j h2 h3 => (hI j h2 h3).normal) (ends per a g) r (conj_plane hF hr) (num hn _ _)
    (lim_plane hF hr h0 h1 hm hν hν' hn hz hI) hj hj2 hK hKs hε

include hF hr h0 h1 hm hν hν' hn hz in
/-- **Lemma 5.1** (09_segments.tex:97-101): for every strict comparison, |ξ| + |a_L| + |a_R| is exponentially small with
probability tending to one.  For every row j, a compact subset K of the strip |y| < πc_j and δ > 0 there is γ > 0 such that, with
probability tending to one, |ξ| + |a_L| + |a_R| < e^{-γrL} on K outside a set of area less than δ. -/
theorem xi_plane {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : ∀ p ∈ K, |p.2| < π * (row α j).c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ Tendsto (fun L => gibbs per (π*α) a g V b L {i | ENNReal.ofReal δ ≤
      volume {p ∈ K | xiDen 𝐡[L] (Qplane (r L i)) α j p = 0 ∨
        Real.exp (-(γ * 𝐍[L])) ≤ xiSum 𝐡[L] (Qplane (r L i)) α j p}}) atTop (𝓝 0) :=
  exp_of_rate hK (XiP.rate_meas α (hE (len α) α b z) j) ((rate_pos_plane h0 h1 b z hj hj2).mono fun p hp hpK => hp (hKs p hpK))
    (fun _ => Nat.cast_nonneg _) (fun _ hε => xi_small_plane hF hr h0 h1 hm hν hν' hn hz hj hj2 hK hKs hε) hδ

/-! ### (5.3) -/

include hF hr h0 h1 hm hν hν' hn hz in
/-- **(5.3) in probability** (09_segments.tex:70-75), for all rows j at irrational and at rational angles: with D = D_j and the
potential V_L of the roots, the mean over the samples of the area of the points of a compact subset K of the strip |y| < πc_j at
which |V_L(φ_D+y+(D-1)a, x) - V_L(φ_D+y-(D-1)a, x) - I_D(x,y)| ≥ ε tends to zero.  I_D is the function of (3.16). -/
theorem diff_plane {I : ℕ → ℝ → ℝ → ℝ} (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I j)) {j : ℕ} (hj : 1 ≤ j)
    (hj2 : (j:ℕ∞) ≤ len α) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : ∀ p ∈ K, |p.2| < π * (row α j).c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => ∫⁻ i, volume {p ∈ K | ε ≤
      |VC (rootM ((ends per a g).r * L) (cylP ∘ r L i))
          ((Ang.phD α j + p.2 + ((row α j).u + (row α j).v - 1) * (π*α) : ℝ) : Circ) p.1 -
        VC (rootM ((ends per a g).r * L) (cylP ∘ r L i))
          ((Ang.phD α j + p.2 - ((row α j).u + (row α j).v - 1) * (π*α) : ℝ) : Circ) p.1 - I j p.1 p.2|}
      ∂gibbs per (π*α) a g V b L) atTop (𝓝 0) :=
  diff_prob _ (isLen_len h0 h1) b z (fun j h2 h3 => (hI j h2 h3).harm) (fun j h2 h3 => (hI j h2 h3).zero)
    (fun j h2 h3 => (hI j h2 h3).normal) (ends per a g) r (conj_plane hF hr) (num hn _ _)
    (lim_plane hF hr h0 h1 hm hν hν' hn hz hI) hj hj2 hK hKs hε

include hF hr hn in
/-- **Weak limits exist** (09_segments.tex:1-5): every sequence of samples has a subsequence along which the root measures
converge weakly on the cylinder with its two ends and their potentials converge almost everywhere; the limit is invariant under
conjugation and has mass ν. -/
theorem exists_weak {φ : ℕ → ℕ} (hφ : StrictMono φ) (ω : ∀ k, Sector (φ k) (m (φ k))) :
    ∃ (χ : ℕ → ℕ) (μ : Measure Cyl) (_ : IsFiniteMeasure μ), StrictMono χ ∧
      Tendsto (fun k => sph (rootM ((ends per a g).r * φ (χ k)) (cylP ∘ r (φ (χ k)) (ω (χ k))))) atTop (𝓝 (sph μ)) ∧
      μ.map reflCyl = μ ∧ μ.real univ = ν ∧ ∀ᵐ c ∂((volume : Measure Circ).prod (volume : Measure ℝ)), Tendsto
        (fun k => VC (rootM ((ends per a g).r * φ (χ k)) (cylP ∘ r (φ (χ k)) (ω (χ k)))) c.1 c.2) atTop (𝓝 (VC μ c.1 c.2)) := by
  refine comp_plane (m := fun k => rootM ((ends per a g).r * φ k) (cylP ∘ r (φ k) (ω k))) (fun k => ?_) ?_
  · obtain ⟨σ, hσ⟩ := conj_plane hF hr (φ k) (ω k)
    exact rootM_refl _ _ hσ
  · have hr0 : (((ends per a g).r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (ends per a g).r_pos.ne'
    refine (hn.comp hφ.tendsto_atTop).congr fun k => ?_
    rw [rootM_univ, Function.comp_apply]
    push_cast
    rw [mul_div_mul_left _ _ hr0]

include hF hr h0 h1 hm hν hν' hn hz in
/-- (5.3) for one sequence of samples: if (3.15) holds along it at almost every point and in all rows, then every weak limit μ of
its root measures on the cylinder with its two ends is invariant under conjugation, has mass ν and satisfies (5.3) in all rows. -/
theorem diff_of_limits {I : ℕ → ℝ → ℝ → ℝ} (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I j)) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (ω : ∀ k, Sector (φ k) (m (φ k)))
    (h : ∀ᵐ p : ℝ × ℝ, ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → |p.2| < π * (row α j).c →
      ((∀ᶠ k in atTop, fused 𝐡[φ k] (Qplane (r (φ k) (ω k))) (π*α) 0 ((row α j).u + (row α j).v) (wP α j p) ≠ 0) ∧
        Tendsto (fun k => lg 𝐍[φ k] (fused 𝐡[φ k] (Qplane (r (φ k) (ω k))) (π*α) 0 ((row α j).u + (row α j).v) (wP α j p)))
          atTop (𝓝 (edgeH α 0 (wP α j p) + I j p.1 p.2))) ∧
      ((∀ᶠ k in atTop, fused 𝐡[φ k] (Qplane (r (φ k) (ω k))) (π*α) 1 ((row α j).u + (row α j).v + 1) (wP α j p) ≠ 0) ∧
        Tendsto (fun k => lg 𝐍[φ k] (fused 𝐡[φ k] (Qplane (r (φ k) (ω k))) (π*α) 1 ((row α j).u + (row α j).v + 1) (wP α j p)))
          atTop (𝓝 (edgeH α ((row α j).u + (row α j).v) (wP α j p) - I j p.1 p.2))))
    {μ : Measure Cyl} [IsFiniteMeasure μ]
    (hμ : Tendsto (fun k => sph (rootM ((ends per a g).r * φ k) (cylP ∘ r (φ k) (ω k)))) atTop (𝓝 (sph μ))) :
    μ.map reflCyl = μ ∧ μ.real univ = ν ∧ Diff (len α) α I μ := by
  have hL := isLen_len h0 h1
  have hprim := eq_prim hL b z (fun j h2 h3 => (hI j h2 h3).harm) (fun j h2 h3 => (hI j h2 h3).zero)
    fun j h2 h3 => (hI j h2 h3).normal
  have hJD : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → ∀ x y, |y| < π * (row α j).c → I j x y = JD α (hE (len α) α b z) j x y :=
    fun j h2 h3 x y hy => prim_unique hprim (eq_prim_J hL b z) h2 h3 x hy
  obtain ⟨χ, m₀, hm₀, hχ, h4, h5, h6, h7⟩ := exists_weak hF hr hn hφ ω
  obtain rfl : m₀ = μ := sph_injective (tendsto_nhds_unique h4 (hμ.comp hχ.tendsto_atTop))
  refine ⟨h5, h6, fun j hj hj2 => ?_⟩
  have hφ' : Tendsto (fun k => φ (χ k)) atTop atTop := (hφ.comp hχ).tendsto_atTop
  have h8 := ptL_ae (α := α) (H := hE (len α) α b z) hJD (N := fun k => 𝐍[φ (χ k)])
    ((tendsto_natCast_atTop_atTop.comp (ends per a g).tendsto_rL).comp hφ')
    (e := fun k => 𝐡[φ (χ k)]) (k := fun _ => Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (ends per a g))
    (fun k => Edge.edgeP (ends per a g) (π*α) (φ (χ k)))
    (fun l => (Edge.lim (ends per a g) α l).mono fun p hp => ⟨fun k => hp.1 _, hp.2.comp hφ'⟩)
    (fun i => (Edge.fac_ae (ends per a g) _ i).mono fun p hp =>
      ⟨fun _ => hp, (edge_fixed (ends per a g).tendsto_rL _).comp hφ'⟩)
    (Q := fun k => Qplane (r (φ (χ k)) (ω (χ k))))
    (Vk := fun k x u => VC (rootM ((ends per a g).r * φ (χ k)) (cylP ∘ r (φ (χ k)) (ω (χ k)))) ((u : ℝ) : Circ) x)
    (V₀ := fun x u => VC m₀ ((u : ℝ) : Circ) x) (κ := fun k => κplane ((ends per a g).r * φ (χ k)) (r (φ (χ k)) (ω (χ k))))
    (fun k => (ae_not_rootP _).mono fun p hp => Qplane_lg_wL _ _ hp) (fun k => Qplane_per _) (ae_cover h7)
    (fun j hj hj2 => h.mono fun p hp hy => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp j hj hj2 hy
      exact ⟨⟨hχ.tendsto_atTop.eventually a1, a2.comp hχ.tendsto_atTop⟩, hχ.tendsto_atTop.eventually a3,
        a4.comp hχ.tendsto_atTop⟩)
  have h9 := XiP.ED_ae (gibbs per (π*α) a g V b) hL b z (fun j h2 h3 => (hI j h2 h3).harm) (fun j h2 h3 => (hI j h2 h3).zero)
    (fun j h2 h3 => (hI j h2 h3).normal) (ends per a g) r (conj_plane hF hr) (num hn _ _)
    (lim_plane hF hr h0 h1 hm hν hν' hn hz hI) hj hj2 (fun k => φ (χ k)) (fun k => ω (χ k)) m₀ h8
  filter_upwards [h9] with p hp hy
  have h10 := hp hy
  unfold ED at h10
  rw [XiP.VP_diff] at h10
  rw [hJD j hj hj2 p.1 p.2 hy]
  linarith

include hF hr h0 h1 hm hν hν' hn hz in
/-- **(5.3) for the weak limits of the root measures** (09_segments.tex:1-5, 32-45, 70-75, 143-167), at irrational and at rational
angles.  Every subsequence φ of the lengths has a further one ψ such that, for almost every sequence of samples in the product of
the sample spaces, every weak limit μ of the measures μ_L on the cylinder with its two ends, along any further subsequence χ, is
invariant under conjugation, has mass ν and satisfies, for every row j, D = D_j, at almost every (x,y) with |y| < πc_j,
V(φ_D+y+(D-1)a, x) - V(φ_D+y-(D-1)a, x) = I_D(x,y), where V is the potential (5.1) of μ and I_D the function of (3.16). -/
theorem weak_plane {I : ℕ → ℝ → ℝ → ℝ} (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I j)) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbs per (π*α) a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cylP ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        μ.map reflCyl = μ ∧ μ.real univ = ν ∧
        ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α j).c →
          VC μ ((Ang.phD α j + p.2 + ((row α j).u + (row α j).v - 1) * (π*α) : ℝ) : Circ) p.1 -
            VC μ ((Ang.phD α j + p.2 - ((row α j).u + (row α j).v - 1) * (π*α) : ℝ) : Circ) p.1 = I j p.1 p.2 := by
  obtain ⟨ψ, hψ, h2⟩ := seq_plane hF hr h0 h1 hm hν hν' hn hz hI hφ
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [h2] with ω hω χ μ _ hχ hμ
  exact diff_of_limits hF hr h0 h1 hm hν hν' hn hz hI ((hφ.comp hψ).comp hχ) (fun k => ω (χ k))
    (hω.mono fun p hp j hj hj2 hy => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp j hj hj2 hy
      exact ⟨⟨hχ.tendsto_atTop.eventually a1, a2.comp hχ.tendsto_atTop⟩, hχ.tendsto_atTop.eventually a3,
        a4.comp hχ.tendsto_atTop⟩) hμ

/-! ### Irrational angles: the exceptional segments -/

section Irrational
variable (hi : Irrational α)

include hF hr h0 h1 hm hν hν' hn hz hi in
/-- **The count of the exceptional segments** (09_segments.tex:150-163) at an irrational angle.  Let χ_L(x,s) indicate that the
segment of length D that starts at the height π + s is strict with |Z - 1| + |W - 1| > e^{-√(rL)}.  For all D and n, a compact set
K and ε > 0 the area of the points of K with Σ_{l<n} E_M χ_L(x, s+2la) ≥ 1 + ε tends to zero. -/
theorem count_plane (D n : ℕ) {K : Set (ℝ × ℝ)} (hK : IsCompact K) {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε' : ε ≠ ⊤) :
    Tendsto (fun L => volume {p ∈ K | 1 + ε ≤ ∑ l ∈ Finset.range n, gibbs per (π*α) a g V b L {i | (p.1, p.2 + l * (2 * (π*α))) ∈
      excS 𝐡[L] (Qplane (r L i)) α D (Real.exp (-√𝐍[L]))}}) atTop (𝓝 0) := by
  have e1 := (len_eq_top_iff h0 h1).2 hi
  have hI := data_plane h0 h1 b z
  have h3 := lim_plane hF hr h0 h1 hm hν hν' hn hz hI
  simp only [e1] at hI h3
  exact mean_count (gibbs per (π*α) a g V b) (inf_of_irrational h0 h1 hi) b z (fun j h2 h3 => (hI j h2 h3).harm)
    (fun j h2 h3 => (hI j h2 h3).zero) (fun j h2 h3 => (hI j h2 h3).normal) (ends per a g) r (conj_plane hF hr) (num hn _ _)
    h3 D n hK hε hε'

include hF hr h0 h1 hm hν hν' hn hz hi in
/-- **∫ E_M χ_L → 0** (09_segments.tex:164-167) at an irrational angle: with χ_L as in `count_plane`, for every length D, a set B
of finite measure on the line and one period (t,t+2π] of the height, the mean over the samples of the area of the set χ_L = 1 in
B × (t,t+2π] tends to zero. -/
theorem area_plane {B : Set ℝ} (hB : MeasurableSet B) (hB' : volume B ≠ ⊤) (D : ℕ) (t : ℝ) :
    Tendsto (fun L => ∫⁻ i, volume (excS 𝐡[L] (Qplane (r L i)) α D (Real.exp (-√𝐍[L])) ∩ B ×ˢ Ioc t (t + 2*π))
      ∂gibbs per (π*α) a g V b L) atTop (𝓝 0) := by
  have e1 := (len_eq_top_iff h0 h1).2 hi
  have hI := data_plane h0 h1 b z
  have h3 := lim_plane hF hr h0 h1 hm hν hν' hn hz hI
  simp only [e1] at hI h3
  exact excS_prob (gibbs per (π*α) a g V b) (inf_of_irrational h0 h1 hi) b z (fun j h2 h3 => (hI j h2 h3).harm)
    (fun j h2 h3 => (hI j h2 h3).zero) (fun j h2 h3 => (hI j h2 h3).normal) (ends per a g) r (conj_plane hF hr) (num hn _ _)
    h3 hB hB' D t

include hF hr h0 h1 hm hν hν' hn hz hi in
/-- **Z_{0D} → 1 and W_{0D} → 1 at an irrational angle** (09_segments.tex:150-167): for every row j, D = D_j, and a compact subset
K of the strip |y| < πc_j, the mean over the samples of the area of the points of K with |Z_{0D} - 1| + |W_{0D} - 1| > e^{-√(rL)}
tends to zero. -/
theorem exc_plane {j : ℕ} (hj : 1 ≤ j) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : ∀ p ∈ K, |p.2| < π * (row α j).c) :
    Tendsto (fun L => ∫⁻ i, volume {p ∈ K | Real.exp (-√𝐍[L]) <
      devP 𝐡[L] (Qplane (r L i)) (π*α) ((row α j).u + (row α j).v) (wP α j p)} ∂gibbs per (π*α) a g V b L) atTop (𝓝 0) := by
  have e1 := (len_eq_top_iff h0 h1).2 hi
  have hI := data_plane h0 h1 b z
  have h3 := lim_plane hF hr h0 h1 hm hν hν' hn hz hI
  simp only [e1] at hI h3
  exact exc_prob (gibbs per (π*α) a g V b) (inf_of_irrational h0 h1 hi) b z (fun j h2 h3 => (hI j h2 h3).harm)
    (fun j h2 h3 => (hI j h2 h3).zero) (fun j h2 h3 => (hI j h2 h3).normal) (ends per a g) r (conj_plane hF hr) (num hn _ _)
    h3 hj hK hKs
end Irrational

/-! ### Rational angles: the full period -/

include hF hr h0 h1 hm hν hν' hn hz in
/-- **Z_{0s} and W_{0s} are exponentially close to one at α = p/s** (09_segments.tex:143-145).  The table of α has J rows,
s = D_J, and the period starts at the edge closest to π, w = x + i(π+y) with |y| < π/s = πc_J.  For a compact subset K of this
strip and δ > 0 there is γ > 0 such that, with probability tending to one, |Z_{0s} - 1| + |W_{0s} - 1| < e^{-γrL} on K outside a
set of area less than δ. -/
theorem cycle_plane {J : ℕ} (hJ : Complete α J) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : ∀ p ∈ K, |p.2| < π * (row α J).c)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ Tendsto (fun L => gibbs per (π*α) a g V b L {i | ENNReal.ofReal δ ≤
      volume {p ∈ K | cycDen 𝐡[L] (Qplane (r L i)) α ((row α J).u + (row α J).v) p = 0 ∨
        Real.exp (-(γ * 𝐍[L])) ≤ cycSum 𝐡[L] (Qplane (r L i)) α ((row α J).u + (row α J).v) p}}) atTop (𝓝 0) := by
  have e1 := hJ.isLen.eq_len
  have hI := data_plane h0 h1 b z
  have h3 := lim_plane hF hr h0 h1 hm hν hν' hn hz hI
  simp only [← e1] at hI h3
  have h4 := cycRate_ae (gibbs per (π*α) a g V b) hJ b z (fun j h2 h3 => (hI j h2 h3).harm) (fun j h2 h3 => (hI j h2 h3).zero)
    (fun j h2 h3 => (hI j h2 h3).normal) (ends per a g) r (conj_plane hF hr) (num hn _ _) h3
  exact exp_of_rate hK (cycRate_meas α (hE J α b z) J) (h4.mono fun p hp hpK => hp (hKs p hpK)) (fun _ => Nat.cast_nonneg _)
    (fun _ hε => cyc_small (gibbs per (π*α) a g V b) hJ b z (fun j h2 h3 => (hI j h2 h3).harm) (fun j h2 h3 => (hI j h2 h3).zero)
      (fun j h2 h3 => (hI j h2 h3).normal) (ends per a g) r (conj_plane hF hr) (num hn _ _) h3 hK hKs hε) hδ

#print axioms rate_pos_plane
#print axioms xi_small_plane
#print axioms xi_plane
#print axioms diff_plane
#print axioms exists_weak
#print axioms diff_of_limits
#print axioms weak_plane
#print axioms count_plane
#print axioms area_plane
#print axioms exc_plane
#print axioms cycle_plane
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
