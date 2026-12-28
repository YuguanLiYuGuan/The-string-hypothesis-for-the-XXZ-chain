import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import StringsIX.ThermoPress

/-! The free-end pressure at fixed real parameters, thermal/03_gibbs.tex:27–90.
The transfer identity, eigenvectors and positivity at the ends are explicit
inputs. Compactness of the square permits a gap test on eigenvectors alone.
The norm estimate uses Mathlib's Gelfand formula in a complex Banach algebra. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open XXZ.AnnalsGibbs.Gibbs XXZ.AnnalsGibbs.Gibbs.Bond Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {T : E →L[ℂ] E} {u r : E} {φ ℓ : E →L[ℂ] ℂ} {Λ : ℝ}

/-- Compactness of the square suffices. A nonzero spectral point μ gives
an eigenvector at μ or −μ, which is enough to control its modulus. -/
theorem eigenvector_of_compact_square [CompleteSpace E]
    (hc : IsCompactOperator (T ^ 2 : E →L[ℂ] E)) {μ : ℂ} (hm : μ ∈ spectrum ℂ T) (hμ : μ ≠ 0) :
    ∃ η : ℂ, ‖η‖ = ‖μ‖ ∧ ∃ x : E, x ≠ 0 ∧ T x = η • x := by
  have h2 : μ ^ 2 ∈ spectrum ℂ (T ^ 2) := by
    rw [spectrum.map_pow]
    exact ⟨μ,hm,rfl⟩
  obtain ⟨x,hx⟩ := ((hc.hasEigenvalue_iff_mem_spectrum (pow_ne_zero 2 hμ)).mpr
    h2).exists_hasEigenvector
  have he : T (T x) = μ ^ 2 • x := by
    rw [← mul_apply_eq_comp, ← pow_two]
    exact hx.apply_eq_smul
  by_cases hz : T x + μ • x = 0
  · exact ⟨-μ, norm_neg _, x, hx.2, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hz⟩
  · refine ⟨μ,rfl,T x + μ • x,hz,?_⟩
    rw [map_add, map_smul, he, smul_add, smul_smul, ← pow_two, add_comm]

/-- Also applies to a twisted operator once the strict eigenvalue bound
has been proved for it. -/
theorem gap_of_compact_square [CompleteSpace E] [Nontrivial E]
    (hc : IsCompactOperator (T ^ 2 : E →L[ℂ] E)) (hΛ : 0 < Λ)
    (he : ∀ μ : ℂ, ∀ x : E, x ≠ 0 → T x = μ • x → ‖μ‖ < Λ) :
    spectralRadius ℂ T < ENNReal.ofReal Λ := by
  obtain ⟨μ, hm, hμ⟩ := spectrum.exists_nnNorm_eq_spectralRadius T
  rw [← hμ, ENNReal.coe_nnreal_eq, ENNReal.ofReal_lt_ofReal_iff hΛ]
  change ‖μ‖ < Λ
  by_cases hz : μ = 0
  · rwa [hz, norm_zero]
  obtain ⟨η,hη,x,hx,he'⟩ := eigenvector_of_compact_square hc hm hz
  rw [← hη]
  exact he η x hx he'

/-- With φ u = 1 the rank-one projection sends x to φ(x) u. -/
def reduced (T : E →L[ℂ] E) (Λ : ℝ) (u : E) (φ : E →L[ℂ] ℂ) : E →L[ℂ] E :=
  T - (Λ : ℂ) • φ.smulRight u

theorem reduced_apply (hr : T u = (Λ : ℂ) • u) (φ : E →L[ℂ] ℂ) (x : E) :
    reduced T Λ u φ x = T (x - φ x • u) := by
  rw [map_sub, map_smul, hr, smul_comm (φ x)]
  rfl

theorem reduced_kernel (hl : ∀ x, φ (T x) = (Λ : ℂ) * φ x)
    (hn : φ u = 1) (x : E) : φ (reduced T Λ u φ x) = 0 := by
  change φ (T x - (Λ : ℂ) • φ x • u) = 0
  rw [map_sub, hl, map_smul, map_smul, hn, smul_eq_mul, smul_eq_mul, mul_one, sub_self]

theorem reduced_compact_square (hr : T u = (Λ : ℂ) • u)
    (hl : ∀ x, φ (T x) = (Λ : ℂ) * φ x) (hn : φ u = 1)
    (hc : IsCompactOperator (T ^ 2 : E →L[ℂ] E)) : IsCompactOperator ((reduced T Λ u φ) ^ 2 : E →L[ℂ] E) := by
  have h : (reduced T Λ u φ) ^ 2 = T ^ 2 * (1 - φ.smulRight u) := by
    ext x
    rw [pow_two, mul_apply_eq_comp, reduced_apply hr, reduced_kernel hl hn,
      zero_smul, sub_zero, reduced_apply hr, pow_two]
    rfl
  rw [h]
  exact hc.comp_clm (1 - φ.smulRight u)

/-- If an eigenvector with modulus at least Λ cannot pair to zero with φ,
the reduced operator has spectral radius strictly below Λ. -/
theorem reduced_gap [CompleteSpace E] (hΛ : 0 < Λ) (hr : T u = (Λ : ℂ) • u)
    (hl : ∀ x, φ (T x) = (Λ : ℂ) * φ x) (hn : φ u = 1)
    (hc : IsCompactOperator (T ^ 2 : E →L[ℂ] E))
    (hp : ∀ μ : ℂ, ∀ x : E, x ≠ 0 → T x = μ • x → Λ ≤ ‖μ‖ → φ x ≠ 0) :
    spectralRadius ℂ (reduced T Λ u φ) < ENNReal.ofReal Λ := by
  let : Nontrivial E := ⟨⟨u, 0, fun h => by simp [h] at hn⟩⟩
  apply gap_of_compact_square (reduced_compact_square hr hl hn hc) hΛ
  intro μ x hx he
  by_contra! h
  have hμ : μ ≠ 0 := norm_pos_iff.mp (hΛ.trans_le h)
  have hz := reduced_kernel hl hn x
  rw [he, map_smul, smul_eq_mul] at hz
  have hx' := (mul_eq_zero.mp hz).resolve_left hμ
  rw [reduced_apply hr, hx', zero_smul, sub_zero] at he
  exact hp μ x hx he h hx'

/-- The choice r − φ(r)u also covers n = 0, i.e. a single site. -/
theorem transfer_power_split (hr : T u = (Λ : ℂ) • u)
    (hl : ∀ x, φ (T x) = (Λ : ℂ) * φ x) (hn : φ u = 1) (r : E) (n : ℕ) :
    (T ^ n) r = (Λ : ℂ) ^ n • φ r • u + (reduced T Λ u φ ^ n) (r - φ r • u) := by
  have hk (k : ℕ) : φ ((reduced T Λ u φ ^ k) (r - φ r • u)) = 0 := by
    cases k with
    | zero => simp [hn]
    | succ m =>
      rw [pow_succ', mul_apply_eq_comp]
      exact reduced_kernel hl hn _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' T, mul_apply_eq_comp, ih, map_add, map_smul, map_smul,
      hr, smul_comm (φ r), smul_smul, ← pow_succ, pow_succ' (reduced T Λ u φ),
      mul_apply_eq_comp, reduced_apply hr, hk, zero_smul, sub_zero]

/-- The left eigenequation identifies every eigenvalue whose eigenvector
pairs nontrivially with φ. Subtracting the component along u gives uniqueness. -/
theorem transfer_eigenline (hr : T u = (Λ : ℂ) • u)
    (hl : ∀ x, φ (T x) = (Λ : ℂ) * φ x) (hn : φ u = 1)
    (hp : ∀ μ : ℂ, ∀ x : E, x ≠ 0 → T x = μ • x → Λ ≤ ‖μ‖ → φ x ≠ 0)
    {μ : ℂ} {x : E} (hx : x ≠ 0) (he : T x = μ • x) (hm : Λ ≤ ‖μ‖) :
    μ = (Λ : ℂ) ∧ x = φ x • u := by
  have hμ : μ = (Λ : ℂ) := by
    apply mul_right_cancel₀ (hp μ x hx he hm)
    rw [← hl, he, map_smul, smul_eq_mul]
  refine ⟨hμ, sub_eq_zero.mp ?_⟩
  by_contra hy
  have hy' : T (x - φ x • u) = μ • (x - φ x • u) := by
    rw [map_sub, he, map_smul, hr, hμ, smul_sub, smul_comm (φ x)]
  apply hp μ _ hy hy' hm
  rw [map_sub, map_smul, hn, smul_eq_mul, mul_one, sub_self]

/-- The same pairing precludes a length-two Jordan chain at Λ. -/
theorem transfer_no_chain (hl : ∀ x, φ (T x) = (Λ : ℂ) * φ x)
    (hp : ∀ μ : ℂ, ∀ x : E, x ≠ 0 → T x = μ • x → Λ ≤ ‖μ‖ → φ x ≠ 0)
    {x y : E} (hx : x ≠ 0) (he : T x = (Λ : ℂ) • x)
    (hy : T y = (Λ : ℂ) • y + x) : False := by
  apply hp _ x hx he (by rw [Complex.norm_real]; exact Real.le_norm_self _)
  have h := hl y
  rw [hy, map_add, map_smul, smul_eq_mul] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

/-- Under the pairing condition the positive eigenvalue is the full
spectral radius, including possible spectral points outside the point spectrum. -/
theorem transfer_spectral_radius [CompleteSpace E] (hΛ : 0 < Λ)
    (hr : T u = (Λ : ℂ) • u) (hl : ∀ x, φ (T x) = (Λ : ℂ) * φ x) (hn : φ u = 1)
    (hc : IsCompactOperator (T ^ 2 : E →L[ℂ] E))
    (hp : ∀ μ : ℂ, ∀ x : E, x ≠ 0 → T x = μ • x → Λ ≤ ‖μ‖ → φ x ≠ 0) :
    spectralRadius ℂ T = ENNReal.ofReal Λ := by
  have hu : u ≠ 0 := fun h => by simp [h] at hn
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun μ hm => ?_
    rw [ENNReal.coe_nnreal_eq]
    apply ENNReal.ofReal_le_ofReal
    change ‖μ‖ ≤ Λ
    by_contra! h
    obtain ⟨η,hη,x,hx,he⟩ := eigenvector_of_compact_square hc hm (norm_pos_iff.mp (hΛ.trans h))
    rw [← hη] at h
    rw [(transfer_eigenline hr hl hn hp hx he h.le).1, Complex.norm_real,
      Real.norm_of_nonneg hΛ.le] at h
    exact (lt_irrefl _) h
  · have hv : Module.End.HasEigenvector (T : Module.End ℂ E) (Λ : ℂ) u :=
      ⟨Module.End.mem_eigenspace_iff.mpr hr, hu⟩
    have hm : (Λ : ℂ) ∈ spectrum ℂ T := by
      rw [ContinuousLinearMap.spectrum_eq]
      exact (Module.End.hasEigenvalue_of_hasEigenvector hv).mem_spectrum
    refine le_iSup₂_of_le (Λ : ℂ) hm ?_
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hΛ.le]

/-- Uniform in the length n, with Λ fixed. -/
theorem boundary_decay [CompleteSpace E] (N : E →L[ℂ] E)
    (ℓ : E →L[ℂ] ℂ) (v : E) (hΛ : 0 < Λ)
    (hg : spectralRadius ℂ N < ENNReal.ofReal Λ) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
      ∀ n : ℕ, ‖ℓ ((N ^ n) v)‖ / Λ ^ (n+1) ≤ C * q ^ (n+1) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_lt_ofReal_iff hΛ] at hg
  obtain ⟨s,hs,hs'⟩ := exists_between hg
  have hs0 := (gelfandRadius_nonneg N).trans_lt hs
  obtain ⟨M,hM,hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt N hs
  refine ⟨(‖ℓ‖ * M * ‖v‖ + 1) / s, s / Λ, by positivity,
    div_pos hs0 hΛ, (div_lt_one hΛ).mpr hs', fun n => ?_⟩
  have hl : ‖ℓ ((N ^ n) v)‖ ≤ ‖ℓ‖ * (M * s ^ n * ‖v‖) :=
    (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((N ^ n).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hpow n) (norm_nonneg _)))
      (norm_nonneg _))
  calc
    _ ≤ (‖ℓ‖ * M * ‖v‖ + 1) * s ^ n / Λ ^ (n+1) := by
      refine div_le_div_of_nonneg_right (hl.trans ?_) (by positivity)
      rw [add_mul, one_mul]
      exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
    _ = _ := by rw [div_pow, pow_succ s]; field_simp

variable {b Δ z : ℝ}

/-- The transfer representation of the actual free-end trace, with
n = L − 1. This is a hypothesis about the XXZ model. -/
def FreeTrace (b Δ z : ℝ) (T : E →L[ℂ] E) (ℓ : E →L[ℂ] ℂ) (r : E) : Prop :=
  ∀ n : ℕ, (partition (freeExponent b z Δ (n+1)) : ℂ) =
    (Real.exp (-z * ((n+1 : ℕ) : ℝ) / 2) : ℂ) * ℓ ((T ^ n) r)

def scaledPartition (b Δ z Λ : ℝ) (L : ℕ) : ℝ :=
  partition (freeExponent b z Δ L) / Real.exp (L * (Real.log Λ - z/2))

/-- L sites but only L − 1 transfers, hence the extra 1/Λ. -/
theorem scaled_partition_eq (hZ : FreeTrace b Δ z T ℓ r) (hΛ : 0 < Λ)
    (hr : T u = (Λ : ℂ) • u) (hl : ∀ x, φ (T x) = (Λ : ℂ) * φ x)
    (hn : φ u = 1) (n : ℕ) :
    (scaledPartition b Δ z Λ (n+1) : ℂ) - φ r * ℓ u / Λ =
      ℓ ((reduced T Λ u φ ^ n) (r - φ r • u)) / (Λ : ℂ) ^ (n+1) := by
  have hp : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ.ne'
  have he : (Real.exp (-z * ((n+1 : ℕ) : ℝ) / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [scaledPartition, show ((n+1 : ℕ) : ℝ) * (Real.log Λ - z/2) =
      -z * ((n+1 : ℕ) : ℝ) / 2 + ((n+1 : ℕ) : ℝ) * Real.log Λ by ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log hΛ, Complex.ofReal_div, hZ n,
    Complex.ofReal_mul, Complex.ofReal_pow, transfer_power_split hr hl hn,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, pow_succ]
  field_simp
  ring

/-- From the spectral radius estimate to an exponentially small relative
error, with the physical volume L in the exponent. -/
theorem scaled_partition_error [CompleteSpace E] (hZ : FreeTrace b Δ z T ℓ r)
    (hΛ : 0 < Λ) (hr : T u = (Λ : ℂ) • u)
    (hl : ∀ x, φ (T x) = (Λ : ℂ) * φ x) (hn : φ u = 1)
    (hg : spectralRadius ℂ (reduced T Λ u φ) < ENNReal.ofReal Λ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ L : ℕ, 0 < L →
      ‖(scaledPartition b Δ z Λ L : ℂ) - φ r * ℓ u / Λ‖ ≤ C * Real.exp (-γ * L) := by
  obtain ⟨C,q,hC,hq,hq',h⟩ := boundary_decay _ ℓ (r - φ r • u) hΛ hg
  refine ⟨C,-Real.log q,hC,neg_pos.mpr (Real.log_neg hq hq'),fun L hL => ?_⟩
  cases L with
  | zero => exact False.elim (lt_irrefl _ hL)
  | succ n =>
    rw [scaled_partition_eq hZ hΛ hr hl hn n, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hΛ.le, neg_neg, mul_comm (Real.log q), Real.exp_nat_mul,
      Real.exp_log hq]
    exact h n

/-- Positivity is deduced from the physical trace and nonvanishing, without
an order on the complex Banach space. -/
theorem positive_amplitude {a : ℂ} {C γ : ℝ} (ha : a ≠ 0) (hγ : 0 < γ)
    (he : ∀ L : ℕ, 0 < L →
      ‖(scaledPartition b Δ z Λ L : ℂ) - a‖ ≤ C * Real.exp (-γ * L)) :
    ∃ A : ℝ, 0 < A ∧ (A : ℂ) = a ∧ Tendsto (scaledPartition b Δ z Λ) atTop (𝓝 A) := by
  have ht : Tendsto (fun L : ℕ => (scaledPartition b Δ z Λ L : ℂ)) atTop (𝓝 a) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h₀ : Tendsto (fun L : ℕ => C * Real.exp (-γ * L)) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-γ)).le
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ))).const_mul C
      simpa only [mul_zero, mul_comm (-γ), Real.exp_nat_mul] using h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀
    · exact .of_forall fun _ => norm_nonneg _
    · exact (eventually_gt_atTop 0).mono he
  have hr : Tendsto (scaledPartition b Δ z Λ) atTop (𝓝 a.re) :=
    (Complex.continuous_re.tendsto _).comp ht
  have hc : (a.re : ℂ) = a :=
    tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp hr) ht
  have hp : 0 ≤ a.re := ge_of_tendsto' hr fun L =>
    (div_pos (partition_pos (free_self b z Δ L)) (Real.exp_pos _)).le
  exact ⟨a.re, hp.lt_of_ne (fun h => ha (by rw [← hc, ← h, Complex.ofReal_zero])),hc,hr⟩

/-- The logarithm of the scaled partition function is bounded at infinity,
so its contribution per site vanishes. -/
theorem pressure_of_scaled_partition {A : ℝ} (hA : 0 < A)
    (h : Tendsto (scaledPartition b Δ z Λ) atTop (𝓝 A)) :
    pressure b Δ z = Real.log Λ - z/2 := by
  have hz : Tendsto (fun L : ℕ => Real.log (scaledPartition b Δ z Λ L) / L)
      atTop (𝓝 0) := (h.log hA.ne').div_atTop tendsto_natCast_atTop_atTop
  have ht := hz.add_const (Real.log Λ - z/2)
  rw [zero_add] at ht
  refine tendsto_nhds_unique (free_pressure b Δ z) (ht.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [freeLog, scaledPartition, Real.log_div (partition_pos (free_self _ _ _ _)).ne'
    (Real.exp_pos _).ne', Real.log_exp, sub_div, mul_div_cancel_left₀ _ hne, sub_add_cancel]

/-- At fixed real parameters the finite-length estimate, positive coefficient
and all boundary pressures follow from the free-end trace identity and the
stated spectral hypotheses. -/
theorem pressure_of_transfer [CompleteSpace E] (hZ : FreeTrace b Δ z T ℓ r)
    (hΛ : 0 < Λ) (hr : T u = (Λ : ℂ) • u)
    (hl : ∀ x, φ (T x) = (Λ : ℂ) * φ x) (hn : φ u = 1)
    (hc : IsCompactOperator (T ^ 2 : E →L[ℂ] E))
    (hp : ∀ μ : ℂ, ∀ x : E, x ≠ 0 → T x = μ • x → Λ ≤ ‖μ‖ → φ x ≠ 0)
    (hℓ : ℓ u ≠ 0) (hφ : φ r ≠ 0) :
    pressure b Δ z = Real.log Λ - z/2 ∧
    (∃ A C γ : ℝ, 0 < A ∧ (A : ℂ) = φ r * ℓ u / Λ ∧ 0 < C ∧ 0 < γ ∧
      ∀ L : ℕ, 0 < L → |scaledPartition b Δ z Λ L - A| ≤ C * Real.exp (-γ * L)) ∧
    ∀ (gL gR θ : ℝ) (periodic : Bool),
      Tendsto (fun L : ℕ => Real.log (partition (exponent b z Δ gL gR θ periodic L)) / L)
        atTop (𝓝 (Real.log Λ - z/2)) := by
  have hg := reduced_gap hΛ hr hl hn hc hp
  obtain ⟨C,γ,hC,hγ,he⟩ := scaled_partition_error hZ hΛ hr hl hn hg
  have hne : φ r * ℓ u / Λ ≠ 0 :=
    div_ne_zero (mul_ne_zero hφ hℓ) (Complex.ofReal_ne_zero.mpr hΛ.ne')
  obtain ⟨A,hA,hcA,ht⟩ := positive_amplitude hne hγ he
  have hf := pressure_of_scaled_partition hA ht
  refine ⟨hf, ⟨A,C,γ,hA,hcA,hC,hγ,fun L hL => ?_⟩, fun gL gR θ periodic => ?_⟩
  · have hu := he L hL
    rwa [← hcA, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hu
  · rw [← hf]
    exact pressure_xxz b Δ z gL gR θ periodic

end XXZ.AnnalsGibbs.Original
end
