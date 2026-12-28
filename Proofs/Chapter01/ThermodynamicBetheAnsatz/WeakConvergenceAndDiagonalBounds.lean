import AnnalsGibbs.ClaudeTBAFrac
import AnnalsGibbs.ClaudeTBASecD
import AnnalsGibbs.ClaudeTBAResp

/-!
Infinite temperature (01_introduction.tex, lines 52-72, 78-81, 241-247).

At b = 0 the Gibbs law gives the vector i of a joint eigenbasis the weight e^{z(M_i - L/2)}.  For z = 0 it is the uniform law on
the 2^L vectors.  A sector has C(L,m) vectors, so N is binomial with the parameters L and 1/2, and the sector with two down spins
has probability C(L,2)/2^L → 0.  The partition function is (2 cosh(z/2))^L, hence P = p holds at b = 0 without any premise.

𝒢_L(ε) consists of the vectors for which, after omitting at most εL physical roots, the rest form disjoint strings with maximum
deviation at most e^{-√L}, measured by the distance in the rapidity plane.  The distance on X × Z used here is the larger of the
distances of the two coordinates.  `Good` requires it to be at most e^{-√L}/√2, so that the distance in the plane is at most
e^{-√L}.  From the conclusions of Theorem A(ii) and of Theorem 6.1 with h_L = √L + (log 2)/2 we obtain ε_L ↓ 0 with
|𝒢_L(ε_L)|/2^L → 1.  The restriction to vectors with at least L/3 minority spins keeps the limit, and in each of these vectors the
strings contain at least the fraction 1 - 3ε_L of the min(N, L-N) roots.

The last section contains the remark on weak convergence: moving all points by 1/L does not change the weak limit of the empirical
distributions, but 1/L > e^{-√L} for large L.
-/

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Real ENNReal Matrix BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Chain

/-! ### The number of vectors of a sector -/

section Sector
variable {n : ℕ} {A : Matrix (Conf n) (Conf n) ℂ} (B : EigBasis A)

/-- C(n,m) configurations have m down spins. -/
theorem card_cnt (m : ℕ) : (Finset.univ.filter fun σ : Conf n => cnt σ = m).card = n.choose m := by
  have h1 : (Finset.univ.filter fun σ : Conf n => cnt σ = m).card =
      (Finset.powersetCard m (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun σ _ => Finset.univ.filter fun i => σ i = true) (fun σ hσ => ?_) (fun σ _ τ _ h => ?_)
      fun s hs => ⟨fun i => decide (i ∈ s), ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      rw [← (Finset.mem_filter.1 hσ).2, Finset.card_filter]
      rfl
    · funext i
      have h2 := Finset.ext_iff.1 h i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
      exact Bool.eq_iff_iff.2 h2
    · have h3 := (Finset.mem_powersetCard.1 hs).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← h3]
      unfold cnt
      simp
    · ext i; simp
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- C(n,m) vectors of a joint eigenbasis have N = m. -/
theorem card_sec (m : ℕ) : (sec B m).card = n.choose m := by
  have h := secTr_eq B 0 m
  unfold secTr secZ wsum at h
  simp only [Complex.ofReal_zero, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_apply_eq, Finset.sum_const, nsmul_eq_mul,
    mul_one, zero_mul, Real.exp_zero, Complex.natCast_re] at h
  have h1 : (sec B m).card = (Finset.univ.filter fun σ : Conf n => cnt σ = m).card := by exact_mod_cast h.symm
  rw [h1, card_cnt]

theorem wt_zero (i : Conf n) : B.wt 0 0 i = 1 := by simp [EigBasis.wt]

/-- At b = z = 0 all 2^n vectors have the same probability. -/
theorem law_zero (S : Set (Conf n)) : (B.law 0 0).real S = (S.ncard : ℝ) / 2^n := by
  classical
  have h1 : Fintype.card (Conf n) = 2^n := by simp [Conf]
  rw [law_real B 0 0 S]
  simp only [wt_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, h1, Nat.cast_pow, Nat.cast_ofNat]
  rw [ncard_eq_toFinset_card', toFinset_card, Fintype.card_subtype]

/-- **N is binomial** with the parameters n and 1/2 under the uniform law. -/
theorem binomial (m : ℕ) : (B.law 0 0).real {i | B.M i = m} = (n.choose m : ℝ) / 2^n := by
  rw [law_zero, ← card_sec B m]
  congr 2
  rw [← ncard_coe_finset]
  congr 1
  ext i
  simp [mem_sec]

/-- Σ_i e^{z(M_i - n/2)} = (2 cosh(z/2))^n. -/
theorem sum_wt (z : ℝ) : ∑ i, B.wt 0 z i = (2 * Real.cosh (z/2))^n := by
  have h1 : ∑ i, B.wt 0 z i = ∑ m ∈ Finset.range (n+1), ∑ i ∈ Finset.univ.filter (fun i => B.M i = m), B.wt 0 z i :=
    (Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_range.2 (Nat.lt_succ_of_le (M_le B i))) _).symm
  have h2 : 2 * Real.cosh (z/2) = Real.exp (z/2) + Real.exp (-(z/2)) := by rw [Real.cosh_eq]; ring
  rw [h1, h2, add_pow]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h3 : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have h4 : ∀ i ∈ Finset.univ.filter (fun i => B.M i = m), B.wt 0 z i = Real.exp (z/2) ^ m * Real.exp (-(z/2)) ^ (n - m) := by
    intro i hi
    rw [EigBasis.wt, (Finset.mem_filter.1 hi).2, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast [Nat.cast_sub h3]
    ring
  rw [Finset.sum_congr rfl h4, Finset.sum_const, nsmul_eq_mul, ← card_sec B m, mul_comm]
  rfl

end Sector

/-- The sector with two down spins has probability C(L,2)/2^L → 0 at infinite temperature. -/
theorem two_down {A : ∀ L, Matrix (Conf L) (Conf L) ℂ} (B : ∀ L, EigBasis (A L)) :
    (∀ L, ((B L).law 0 0).real {i | (B L).M i = 2} = (L.choose 2 : ℝ) / 2^L) ∧
      Tendsto (fun L => ((B L).law 0 0).real {i | (B L).M i = 2}) atTop (𝓝 0) := by
  refine ⟨fun L => binomial (B L) 2, ?_⟩
  simp only [fun L => binomial (B L) 2]
  have h1 : Tendsto (fun L : ℕ => (L:ℝ)^2 / 2^L) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num)
  refine squeeze_zero (fun L => by positivity) (fun L => ?_) h1
  have h2 : (L.choose 2 : ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow L 2
  gcongr

/-! ### b = 0: the pressure and the number of down spins -/

/-- **P = p at b = 0.**  L⁻¹ log Z_L(0,z) = log(2 cosh(z/2)) for every length, coupling and boundary term. -/
theorem freeE_zero (J h hL hR φ : ℝ) (per : Bool) (Δ z : ℝ) (n : ℕ) :
    freeE J h hL hR φ per Δ 0 z n = Real.log (2 * Real.cosh (z/2)) := by
  obtain ⟨B⟩ := exists_eigBasis (bH_herm J h hL hR Δ φ per n) (bH_cons J h hL hR Δ φ per n)
  unfold freeE
  rw [Zp_eq B, sum_wt, Real.log_pow, mul_div_cancel_left₀ _ (by positivity)]

/-- P = p at b = 0 for 0 < α ≤ 1/2, Δ = cos πα. -/
theorem pressure_zero_easyPlane (J h hL hR φ : ℝ) (per : Bool) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (z : ℝ) :
    Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) 0 z) atTop (𝓝 (Plane.Pr α 0 z)) := by
  rw [Plane.Pr_zero h0 h1]
  exact tendsto_const_nhds.congr fun n => (freeE_zero J h hL hR φ per _ z n).symm

/-- The function (4.8) at b = 0 is log(2 cosh(z/2)), for Δ = 1 and for Δ > 1. -/
theorem pressure_zero_model {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (M : Model X μ) {z : ℝ} {l : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g 0 z l) :
    pressureTBA μ M.S.s M.a M.g 0 l = Real.log (2 * Real.cosh (z/2)) := by
  rw [← M.P_zero z]
  unfold pressureTBA conv
  rw [← M.S.cv_eq_convolution, ← M.S.cv_eq_convolution, Model.P, Model.eStar]
  congr 2
  ext x
  rw [M.nonlinear_unique hl le_rfl x]
  rfl

/-- P = p at b = 0 and Δ = 1. -/
theorem pressure_zero_isotropic (J h hL hR φ : ℝ) (per : Bool) {z : ℝ} {l : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 0 z l) :
    Tendsto (freeE J h hL hR φ per 1 0 z) atTop
      (𝓝 (pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 0 l)) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl ⊢
  rw [show pressureTBA volume lineModel.S.s (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 0 l = Real.log (2 * Real.cosh (z/2)) from
    pressure_zero_model lineModel hl]
  exact tendsto_const_nhds.congr fun n => (freeE_zero J h hL hR φ per _ z n).symm

/-- P = p at b = 0 for Δ > 1. -/
theorem pressure_zero_easyAxis (J h hL hR φ : ℝ) (per : Bool) {Δ : ℝ} (hΔ : 1 < Δ) {z : ℝ} {l : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) 0 z l) :
    Tendsto (freeE J h hL hR φ per Δ 0 z) atTop
      (𝓝 (pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) 0 l)) := by
  rw [show pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) 0 l =
    Real.log (2 * Real.cosh (z/2)) from pressure_zero_model (circleModel Δ hΔ) hl]
  exact tendsto_const_nhds.congr fun n => (freeE_zero J h hL hR φ per _ z n).symm

/-- **The number of down spins at b = 0.**  Under the weights e^{z(M_i - L/2)} the fraction N/L lies within ε of
(1 + tanh(z/2))/2 outside an event of probability 2e^{-cL}. -/
theorem hot_concentration {A : ∀ L, Matrix (Conf L) (Conf L) ℂ} (B : ∀ L, EigBasis (A L)) (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop,
      ((B L).law 0 z).real {i | ε ≤ |((B L).M i : ℝ) / L - (1 + Real.tanh (z/2)) / 2|} ≤ 2 * Real.exp (-(c * L)) := by
  have hℓ : ∀ᶠ L : ℕ in atTop, (0:ℝ) < L := (eventually_gt_atTop 0).mono fun L h => by exact_mod_cast h
  have hp : ∀ x : ℝ, 0 < 2 * Real.cosh x := fun x => mul_pos two_pos (Real.cosh_pos x)
  have h1 : ∀ δ, Tendsto (fun L : ℕ => Real.log (∫ i, Real.exp (δ * (((B L).M i : ℝ) - (L:ℝ)/2)) ∂((B L).law 0 z)) / (L:ℝ)) atTop
      (𝓝 (Real.log (2 * Real.cosh ((z+δ)/2)) - Real.log (2 * Real.cosh (z/2)))) := fun δ => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hℓ] with L hL
    rw [(B L).mgf_M, sum_wt, sum_wt, Real.log_div (pow_pos (hp _) _).ne' (pow_pos (hp _) _).ne', Real.log_pow, Real.log_pow,
      ← mul_sub, mul_div_cancel_left₀ _ hL.ne']
  have d1 : HasDerivAt (fun δ => Real.log (2 * Real.cosh ((z+δ)/2)) - Real.log (2 * Real.cosh (z/2)))
      (Real.tanh (z/2) / 2) 0 := by
    have h3 : HasDerivAt (fun δ : ℝ => (z+δ)/2) (1/2) 0 := ((hasDerivAt_id (0:ℝ)).const_add z).div_const 2
    have h4 := ((h3.cosh.const_mul 2).log (hp _).ne').sub_const (Real.log (2 * Real.cosh (z/2)))
    refine h4.congr_deriv ?_
    rw [add_zero, Real.tanh_eq_sinh_div_cosh]
    have := (Real.cosh_pos (z/2)).ne'
    field_simp
  obtain ⟨c, hc, g⟩ := concentration (fun L => (B L).law 0 z) hℓ (fun L i => ((B L).M i : ℝ) - (L:ℝ)/2)
    (fun L δ => Integrable.of_finite) h1 d1 hε
  refine ⟨c, hc, ?_⟩
  filter_upwards [g, hℓ] with L h2 hL
  refine le_trans (le_of_eq ?_) h2
  congr 1
  ext i
  change ε ≤ |_| ↔ ε ≤ |_|
  rw [show ((B L).M i : ℝ) / L - (1 + Real.tanh (z/2)) / 2 = (((B L).M i : ℝ) - (L:ℝ)/2) / L - Real.tanh (z/2) / 2 by
    field_simp
    ring]

/-- Under the uniform law the probability of fewer than L/3 minority spins tends to zero. -/
theorem minority {A : ∀ L, Matrix (Conf L) (Conf L) ℂ} (B : ∀ L, EigBasis (A L)) :
    Tendsto (fun L => ((B L).law 0 0).real {i | ¬ (L:ℝ)/3 ≤ ((min ((B L).M i) (L - (B L).M i) : ℕ) : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := hot_concentration B 0 (ε := 1/6) (by norm_num)
  have h1 : Tendsto (fun L : ℕ => 2 * Real.exp (-(c * L))) atTop (𝓝 0) := by
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul 2
    simpa using h2
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h1
  filter_upwards [h, eventually_gt_atTop 0] with L h3 hL
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  refine (measureReal_mono fun i hi => ?_).trans h3
  change ¬ _ at hi
  change (1/6:ℝ) ≤ |((B L).M i : ℝ) / L - (1 + Real.tanh (0/2)) / 2|
  by_contra h4
  rw [not_le, zero_div, Real.tanh_zero, add_zero, abs_lt] at h4
  obtain ⟨h5, h6⟩ := h4
  refine hi ?_
  have h7 : (1:ℝ)/3 * L ≤ (B L).M i := by rw [← le_div_iff₀ hL']; linarith
  have h8 : ((B L).M i : ℝ) ≤ 2/3 * L := by rw [← div_le_iff₀ hL']; linarith
  rw [Nat.cast_min, Nat.cast_sub (M_le (B L) i)]
  exact le_min (by linarith) (by linarith)

/-! ### The sets 𝒢_L(ε) -/

section Good
open Asg
variable {X Z ι : Type*} [MetricSpace X] [MetricSpace Z] {r : ℕ} {len : ι → ℕ} {hgt : ι → ℕ → Z} {G : Set X}

/-- A subset of 𝒢_L(ε).  M = n/r is the number of the physical roots.  After omitting at most εL of them the others form disjoint
strings with a maximum deviation at most e^{-√L}/√2 in each coordinate, hence at most e^{-√L} in the rapidity plane.  Omitted are
the roots outside the strings, those on dividing lines and those at infinity included. -/
def Good (r : ℕ) (len : ι → ℕ) (hgt : ι → ℕ → Z) (G : Set X) (L : ℕ) {n : ℕ} (w : Fin n → Option (X × Z)) (ε : ℝ) : Prop :=
  ∃ S : Strings len X n, S.Near hgt G w (Real.exp (-√L) / √2) ∧ (n : ℝ) / r - S.size ≤ ε * L

theorem Good.mono {L n : ℕ} {w : Fin n → Option (X × Z)} {ε ε' : ℝ} (h : Good r len hgt G L w ε) (hε : ε ≤ ε') :
    Good r len hgt G L w ε' :=
  let ⟨S, h1, h2⟩ := h; ⟨S, h1, h2.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))⟩

/-- The strings contain at least the fraction 1 - 3ε of the M physical roots if M ≥ L/3. -/
theorem Good.fraction {L n : ℕ} {w : Fin n → Option (X × Z)} {ε : ℝ} (h : Good r len hgt G L w ε) (hε : 0 ≤ ε)
    (hM : (L:ℝ)/3 ≤ (n:ℝ)/r) :
    ∃ S : Strings len X n, S.Near hgt G w (Real.exp (-√L) / √2) ∧ (1 - 3*ε) * ((n:ℝ)/r) ≤ S.size := by
  obtain ⟨S, h1, h2⟩ := h
  exact ⟨S, h1, by nlinarith⟩

/-- A family of events that increase with ε and have probability tending to one for every ε > 0 contains a sequence ε_L ↓ 0 with
probability tending to one. -/
theorem antitone_diagonal {u : ℝ → ℕ → ℝ≥0∞} (hu : ∀ L, Antitone fun ε => u ε L)
    (h : ∀ ε, 0 < ε → Tendsto (u ε) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ L, 0 < ε L) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto (fun L => u (ε L) L) atTop (𝓝 0) := by
  obtain ⟨κ, h1, h2⟩ := diagonal (u := fun k => u (1/((k:ℝ)+1))) fun k => h _ (by positivity)
  set κ' : ℕ → ℕ := fun L => sInf (κ '' Ici L) with hκ
  have hne : ∀ L, (κ '' Ici L).Nonempty := fun L => ⟨κ L, L, mem_Ici.2 le_rfl, rfl⟩
  have h3 : ∀ L, κ' L ≤ κ L := fun L => Nat.sInf_le ⟨L, mem_Ici.2 le_rfl, rfl⟩
  have h4 : Monotone κ' := fun L L' hL => by
    obtain ⟨m, hm, e⟩ := Nat.sInf_mem (hne L')
    change sInf _ ≤ sInf _
    rw [← e]
    exact Nat.sInf_le ⟨m, mem_Ici.2 (hL.trans (mem_Ici.1 hm)), rfl⟩
  have h5 : Tendsto κ' atTop atTop := tendsto_atTop.2 fun K => by
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (tendsto_atTop.1 h1 K)
    filter_upwards [eventually_ge_atTop L₀] with L hL
    obtain ⟨m, hm, e⟩ := Nat.sInf_mem (hne L)
    change K ≤ sInf _
    rw [← e]
    exact hL₀ m (hL.trans (mem_Ici.1 hm))
  have h6 : ∀ {a b : ℕ}, a ≤ b → 1/((b:ℝ)+1) ≤ 1/((a:ℝ)+1) := fun {a b} hab =>
    one_div_le_one_div_of_le (by positivity) (by have : (a:ℝ) ≤ b := by exact_mod_cast hab
                                                 linarith)
  exact ⟨fun L => 1/((κ' L:ℝ)+1), fun L L' hL => h6 (h4 hL), fun L => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp h5,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun L => hu L (h6 (h3 L))⟩

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} [MeasurableSpace X] {P : ∀ L, Measure (Ω L)}
  {lam : Measure X} {ρ : ι → X → ℝ} {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {S : ∀ L ω, Strings len X (n L ω)}

/-- **The probability of 𝒢_L(ε).**  The strings of Theorem A(ii) with the deviation e^{-h_L}, h_L = √L + (log 2)/2, of
Theorem 6.1.  At most the fraction (r-1)/r of the lifted roots lies over the exterior of G: there are none for periodic ends
(r = 1), and at most one half are the reflected roots for open ends (r = 2). -/
theorem good_prob (hr : 0 < r) (hs : ∀ L ω, r * hits (w L ω) ((closure G)ᶜ ×ˢ univ) ≤ (r-1) * n L ω)
    (h : CoveredBy P r lam len hgt ρ G w S)
    (hacc : Tendsto (fun L => P L {ω | ¬ (S L ω).Near hgt G (w L ω) (Real.exp (-√L) / √2)}) atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ Good r len hgt G L (w L ω) ε}) atTop (𝓝 0)) ∧
    ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ L, 0 < ε L) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun L => P L {ω | ¬ Good r len hgt G L (w L ω) (ε L)}) atTop (𝓝 0) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have key : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ Good r len hgt G L (w L ω) ε}) atTop (𝓝 0) := fun ε hε => by
    have h1 := hacc.add (h.rest ε hε)
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hL' : (0:ℝ) < L := by exact_mod_cast hL
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra h2
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at h2
    refine hω ⟨S L ω, h2.1, ?_⟩
    have h3 := Strings.count h2.1
    have h4 := h2.2
    rw [div_lt_iff₀ hL'] at h4
    have h5 : ((((S L ω).rest G (w L ω)).ncard : ℕ) : ℝ) + ((S L ω).size : ℕ) + hits (w L ω) ((closure G)ᶜ ×ˢ univ) = n L ω := by
      exact_mod_cast h3
    have h6 : (r:ℝ) * hits (w L ω) ((closure G)ᶜ ×ˢ univ) ≤ ((r:ℝ) - 1) * n L ω := by
      have h7 : ((r * hits (w L ω) ((closure G)ᶜ ×ˢ univ) : ℕ) : ℝ) ≤ (((r-1) * n L ω : ℕ) : ℝ) := by exact_mod_cast hs L ω
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one] at h7
    have h8 : (n L ω : ℝ) / r - (S L ω).size = ((S L ω).rest G (w L ω)).ncard +
        (r * hits (w L ω) ((closure G)ᶜ ×ˢ univ) - (r-1) * n L ω) / r := by
      field_simp
      linear_combination (-(r:ℝ)) * h5
    rw [h8]
    have h9 : ((r:ℝ) * hits (w L ω) ((closure G)ᶜ ×ˢ univ) - (r-1) * n L ω) / r ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hr'.le
    linarith
  exact ⟨key, antitone_diagonal (u := fun ε L => P L {ω | ¬ Good r len hgt G L (w L ω) ε})
    (fun L ε ε' hε => measure_mono fun ω hω h1 => hω (h1.mono hε)) key⟩

/-- **Almost all vectors of a joint eigenbasis.**  Choose for every length a basis of joint eigenvectors with N.  The vector i has
M = min(N, L-N) physical roots with the lifts w_L(i).  From the conclusions of Theorem A(ii) and of Theorem 6.1 for
h_L = √L + (log 2)/2 under the uniform law we obtain ε_L ↓ 0 with |𝒢_L(ε_L)|/2^L → 1.  The limit does not change if we keep only
the vectors with at least L/3 minority spins.  In each of them disjoint strings with a deviation at most e^{-√L} contain at least
the fraction 1 - 3ε_L of the min(N, L-N) roots. -/
theorem almost_all_vectors {A : ∀ L, Matrix (Conf L) (Conf L) ℂ} (B : ∀ L, EigBasis (A L)) (hr : 0 < r) {n : ∀ L, Conf L → ℕ}
    (hn : ∀ L i, n L i = r * min ((B L).M i) (L - (B L).M i)) {w : ∀ L i, Fin (n L i) → Option (X × Z)}
    (hs : ∀ L i, r * hits (w L i) ((closure G)ᶜ ×ˢ univ) ≤ (r-1) * n L i) {S : ∀ L i, Strings len X (n L i)}
    (h : CoveredBy (fun L => (B L).law 0 0) r lam len hgt ρ G w S)
    (hacc : Tendsto (fun L => (B L).law 0 0 {i | ¬ (S L i).Near hgt G (w L i) (Real.exp (-√L) / √2)}) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ L, 0 < ε L) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun L => ({i | Good r len hgt G L (w L i) (ε L)}.ncard : ℝ) / 2^L) atTop (𝓝 1) ∧
      Tendsto (fun L => ({i | Good r len hgt G L (w L i) (ε L) ∧
        (L:ℝ)/3 ≤ ((min ((B L).M i) (L - (B L).M i) : ℕ) : ℝ)}.ncard : ℝ) / 2^L) atTop (𝓝 1) ∧
      ∀ L i, Good r len hgt G L (w L i) (ε L) → (L:ℝ)/3 ≤ ((min ((B L).M i) (L - (B L).M i) : ℕ) : ℝ) →
        ∃ S' : Strings len X (n L i), S'.Near hgt G (w L i) (Real.exp (-√L) / √2) ∧
          (1 - 3 * ε L) * ((min ((B L).M i) (L - (B L).M i) : ℕ) : ℝ) ≤ S'.size := by
  obtain ⟨ε, h1, h2, h3, h4⟩ := (good_prob hr hs h hacc).2
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm : ∀ L (T : Set (Conf L)), MeasurableSet T := fun L T => meas_conf T
  have h5 : Tendsto (fun L => ((B L).law 0 0).real {i | ¬ Good r len hgt G L (w L i) (ε L)}) atTop (𝓝 0) := by
    have h6 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
    rw [ENNReal.toReal_zero] at h6
    exact h6
  refine ⟨ε, h1, h2, h3, ?_, ?_, fun L i h6 h7 => ?_⟩
  · have h6 := h5.const_sub 1
    rw [sub_zero] at h6
    refine h6.congr fun L => ?_
    rw [← law_zero (B L), ← probReal_compl_eq_one_sub (hm L _)]
    congr 1
    ext i
    simp
  · have h6 := (h5.add (minority B)).const_sub 1
    rw [add_zero, sub_zero] at h6
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h6 tendsto_const_nhds (fun L => ?_) fun L => ?_
    · rw [← law_zero (B L)]
      have h7 := measureReal_union_le (μ := (B L).law 0 0) {i | ¬ Good r len hgt G L (w L i) (ε L)}
        {i | ¬ (L:ℝ)/3 ≤ ((min ((B L).M i) (L - (B L).M i) : ℕ) : ℝ)}
      have h8 := probReal_add_probReal_compl (μ := (B L).law 0 0) (hm L {i | Good r len hgt G L (w L i) (ε L) ∧
        (L:ℝ)/3 ≤ ((min ((B L).M i) (L - (B L).M i) : ℕ) : ℝ)})
      have h9 : {i | Good r len hgt G L (w L i) (ε L) ∧ (L:ℝ)/3 ≤ ((min ((B L).M i) (L - (B L).M i) : ℕ) : ℝ)}ᶜ =
          {i | ¬ Good r len hgt G L (w L i) (ε L)} ∪ {i | ¬ (L:ℝ)/3 ≤ ((min ((B L).M i) (L - (B L).M i) : ℕ) : ℝ)} := by
        ext i
        simp only [mem_compl_iff, mem_ofPred_eq, mem_union, not_and_or]
      rw [h9] at h8
      change 1 - (_ + _) ≤ _
      linarith
    · rw [← law_zero (B L)]
      exact measureReal_le_one
  · have h8 : (n L i : ℝ) / r = ((min ((B L).M i) (L - (B L).M i) : ℕ) : ℝ) := by
      rw [hn, Nat.cast_mul, mul_div_cancel_left₀ _ hr']
    rw [← h8] at h7 ⊢
    exact h6.fraction (h2 L).le h7

end Good

/-! ### The reflected roots of open chains -/

section Reflect
open Asg Lim Axis

/-- At most one half of the lifted roots lies over the exterior of G if the lifts are invariant under w ↦ -w and every x or its
reflection lies in the closure of G. -/
theorem hits_reflect {X Z : Type*} [TopologicalSpace X] [InvolutiveNeg X] [Neg Z] {G : Set X}
    (hG : ∀ x, x ∈ closure G ∨ -x ∈ closure G) {n : ℕ} {w : Fin n → Option (X × Z)} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, w (σ i) = (w i).map fun q => (-q.1, -q.2)) : 2 * hits w ((closure G)ᶜ ×ˢ univ) ≤ n := by
  set E : Set (Fin n) := {i | ∃ q ∈ (closure G)ᶜ ×ˢ (univ : Set Z), w i = some q} with hE
  have h1 : Disjoint E (σ '' E) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, e⟩ ⟨i, ⟨q', hq', e'⟩, rfl⟩
    rw [hσ, e', Option.map_some] at e
    have h2 := Option.some_injective _ e
    have h3 : -q'.1 ∉ closure G := by
      have := hq.1
      rw [← h2] at this
      exact this
    exact (hG q'.1).elim hq'.1 h3
  have h2 := ncard_union_eq h1 (toFinite _) (toFinite _)
  rw [ncard_image_of_injective _ σ.injective] at h2
  have h3 : (E ∪ σ '' E).ncard ≤ n := (ncard_le_ncard (subset_univ _) (toFinite _)).trans (by simp [ncard_univ])
  change 2 * E.ncard ≤ n
  omega

/-- For open ends the lifts consist of the physical roots and their reflections, w ↦ -w. -/
def Reflected {X Z : Type*} [Neg X] [Neg Z] : Ends → ∀ {n : ℕ}, (Fin n → Option (X × Z)) → Prop
  | .per _ _, _, _ => True
  | .op _ _, n, w => ∃ σ : Equiv.Perm (Fin n), ∀ i, w (σ i) = (w i).map fun q => (-q.1, -q.2)

theorem exterior_R {Z : Type*} [Neg Z] (e : Ends) {n : ℕ} {w : Fin n → Option (ℝ × Z)} (h : Reflected e w) :
    e.r * hits w ((closure (halfR e))ᶜ ×ˢ univ) ≤ (e.r - 1) * n := by
  cases e with
  | per tw h0 =>
    have h1 : hits w ((closure (halfR (.per tw h0)))ᶜ ×ˢ (univ : Set Z)) = 0 := by simp [halfR, hits]
    rw [h1]; simp
  | op gm gp =>
    obtain ⟨σ, hσ⟩ := h
    have h1 := hits_reflect (G := halfR (.op gm gp)) (fun x => by
      change x ∈ closure (Ioi (0:ℝ)) ∨ -x ∈ closure (Ioi (0:ℝ))
      rw [closure_Ioi, mem_Ici, mem_Ici]
      rcases le_total 0 x with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)) hσ
    simpa [Ends.r] using h1

theorem exterior_C {Z : Type*} [Neg Z] (e : Ends) {n : ℕ} {w : Fin n → Option (Circ × Z)} (h : Reflected e w) :
    e.r * hits w ((closure (halfC e))ᶜ ×ˢ univ) ≤ (e.r - 1) * n := by
  cases e with
  | per tw h0 =>
    have h1 : hits w ((closure (halfC (.per tw h0)))ᶜ ×ˢ (univ : Set Z)) = 0 := by simp [halfC, hits]
    rw [h1]; simp
  | op gm gp =>
    obtain ⟨σ, hσ⟩ := h
    have hc : Continuous fun x : ℝ => (x : Circ) := AddCircle.continuous_mk' _
    have h0 : ∀ y ∈ Icc (0:ℝ) π, (y : Circ) ∈ closure (halfC (.op gm gp)) := fun y hy =>
      image_closure_subset_closure_image hc ⟨y, by rwa [closure_Ioo Real.pi_pos.ne], rfl⟩
    have h1 := hits_reflect (G := halfC (.op gm gp)) (fun x => by
      obtain ⟨y, hy, rfl⟩ := (AddCircle.coe_image_Ioc_eq (2*π) (-π)).symm ▸ mem_univ x
      rcases le_total 0 y with h | h
      · exact Or.inl (h0 y ⟨h, by linarith [hy.2]⟩)
      · refine Or.inr ?_
        change -(y : Circ) ∈ _
        rw [← AddCircle.coe_neg]
        exact h0 (-y) ⟨by linarith, by linarith [hy.1]⟩) hσ
    simpa [Ends.r] using h1

end Reflect

/-! ### Weak convergence does not see a deviation 1/L -/

section Weak
variable {Y : Type*} [PseudoMetricSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
  {κ : ℕ → Type*} [∀ L, Fintype (κ L)] {p p' : ∀ L, κ L → Y} {δ : ℕ → ℝ}

/-- If all points move by at most δ_L → 0, the empirical distributions keep their weak limit. -/
theorem weak_shift (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ L, 0 ≤ δ L) (hd : ∀ L j, dist (p' L j) (p L j) ≤ δ L)
    (h : ∀ f : Y →ᵇ ℝ, Tendsto (fun L => (∑ j, f (p L j)) / Fintype.card (κ L)) atTop (𝓝 (∫ y, f y ∂μ))) (f : Y →ᵇ ℝ) :
    Tendsto (fun L => (∑ j, f (p' L j)) / Fintype.card (κ L)) atTop (𝓝 (∫ y, f y ∂μ)) := by
  have lower : ∀ f : Y →ᵇ ℝ, ∀ a, a < ∫ y, f y ∂μ → ∀ᶠ L in atTop, a < (∑ j, f (p' L j)) / Fintype.card (κ L) := fun f a ha => by
    obtain ⟨g, h1, h2, h3⟩ := Asg.lip_approx f.continuous (C := ‖f‖) fun x => f.norm_coe_le_norm x
    have hgc : ∀ k, Continuous (g k) := fun k => by
      refine (LipschitzWith.of_le_add_mul (K := k) fun x y => ?_).continuous
      have := h2 k x y
      simpa using this
    have hgb : ∀ k x, ‖g k x‖ ≤ ‖f‖ := fun k x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(h1 k x).1, (h1 k x).2.trans ((le_abs_self _).trans (f.norm_coe_le_norm x))⟩
    have h4 : Tendsto (fun k => ∫ y, g k y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun k => (hgc k).aestronglyMeasurable) (integrable_const _)
        (fun k => Eventually.of_forall (hgb k)) (Eventually.of_forall h3)
    obtain ⟨k, hk⟩ := (h4.eventually_const_lt ha).exists
    have h5 := h (BoundedContinuousFunction.ofNormedAddCommGroup (g k) (hgc k) ‖f‖ (hgb k))
    have h6 := h5.sub (hδ.const_mul (k:ℝ))
    rw [mul_zero, sub_zero] at h6
    filter_upwards [h6.eventually_const_lt hk] with L hL
    refine hL.trans_le ?_
    change (∑ j, g k (p L j)) / Fintype.card (κ L) - k * δ L ≤ _
    rcases Nat.eq_zero_or_pos (Fintype.card (κ L)) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero, div_zero, zero_sub]
      exact neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg _) (hδ0 L))
    · have h0' : (0:ℝ) < Fintype.card (κ L) := by exact_mod_cast h0
      rw [sub_le_iff_le_add, div_le_iff₀ h0', add_mul, div_mul_cancel₀ _ h0'.ne']
      calc ∑ j, g k (p L j) ≤ ∑ j, (f (p' L j) + k * δ L) := Finset.sum_le_sum fun j _ => by
            have h7 := h2 k (p L j) (p' L j)
            rw [dist_comm] at h7
            have h8 := mul_le_mul_of_nonneg_left (hd L j) (Nat.cast_nonneg (α := ℝ) k)
            linarith [(h1 k (p' L j)).2]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  refine tendsto_order.2 ⟨fun a ha => lower f a ha, fun a ha => ?_⟩
  have h1 := lower (-f) (-a) (by simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg]; linarith)
  filter_upwards [h1] with L hL
  simp only [FunLike.coe_neg, Pi.neg_apply, Finset.sum_neg_distrib, neg_div] at hL
  linarith

end Weak

/-- 1/L is larger than e^{-√L} for large L. -/
theorem exp_sqrt_lt : ∀ᶠ L : ℕ in atTop, Real.exp (-√L) < 1 / L := by
  have h1 : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x)) atTop (𝓝 0) := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h2 : Tendsto (fun L : ℕ => √(L:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(h1.comp h2).eventually_lt_const one_pos, eventually_gt_atTop 0] with L h3 h4
  have h5 : (0:ℝ) < L := by exact_mod_cast h4
  change √(L:ℝ) ^ 2 * Real.exp (-√L) < 1 at h3
  rw [Real.sq_sqrt h5.le] at h3
  rw [lt_div_iff₀ h5]
  linarith

/-- **Weak convergence alone cannot give the accuracy e^{-√L}.**  Move the points at x_j ± ia to x_j ± i(a+1/L).  If the empirical
distributions of the former converge weakly to μ, then so do those of the latter.  For large L every moved point misses its
original line by more than e^{-√L}. -/
theorem weak_not_enough (a : ℝ) {m : ℕ → ℕ} (x : ∀ L, Fin (m L) → ℝ) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (h : ∀ f : ℝ × ℝ →ᵇ ℝ, Tendsto (fun L => (∑ j, (f (x L j, a) + f (x L j, -a))) / (2 * m L)) atTop (𝓝 (∫ q, f q ∂μ))) :
    (∀ f : ℝ × ℝ →ᵇ ℝ, Tendsto (fun L : ℕ => (∑ j, (f (x L j, a + 1 / L) + f (x L j, -(a + 1 / L)))) / (2 * m L)) atTop
      (𝓝 (∫ q, f q ∂μ))) ∧ ∀ᶠ L : ℕ in atTop, Real.exp (-√L) < |a + 1 / L - a| ∧ Real.exp (-√L) < |-(a + 1 / L) - -a| := by
  have e : ∀ L : ℕ, |a + 1 / L - a| = 1 / L ∧ |-(a + 1 / L) - -a| = 1 / L := fun L => by
    have h1 : (0:ℝ) ≤ 1 / L := by positivity
    rw [show -(a + 1 / L) - -a = -(1 / (L:ℝ)) by ring, abs_neg, add_sub_cancel_left, abs_of_nonneg h1]
    exact ⟨rfl, rfl⟩
  have hc : ∀ L, (Fintype.card (Fin (m L) × Bool) : ℝ) = 2 * m L := fun L => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
  refine ⟨fun f => ?_, ?_⟩
  · have h2 := weak_shift μ (κ := fun L => Fin (m L) × Bool) (p := fun L j => (x L j.1, if j.2 then a else -a))
      (p' := fun L j => (x L j.1, if j.2 then a + 1 / L else -(a + 1 / L))) tendsto_one_div_atTop_nhds_zero_nat
      (fun L => by positivity) (fun L j => ?_) (fun f => ?_) f
    · refine h2.congr fun L => ?_
      rw [Fintype.sum_prod_type, hc]
      simp
    · rw [Prod.dist_eq, dist_self, Real.dist_eq]
      refine max_le (by positivity) ?_
      cases j.2
      · exact (e L).2.le
      · exact (e L).1.le
    · refine (h f).congr fun L => ?_
      rw [Fintype.sum_prod_type, hc]
      simp
  · simp only [e, and_self]
    exact exp_sqrt_lt

end XXZ.AnnalsGibbs.TBA.Chain
end
