import AnnalsGibbs.ClaudeTBAMainI6
import AnnalsGibbs.ClaudeTBAMainIb
import AnnalsGibbs.ClaudeTBAWin

/-!
Corollary 1.2 (sections/01_introduction.tex, l. 90-96): the centres of physical roots and the masses of the even densities in the
three regimes, and the passage from the laws conditioned on N = M_L, for all sequences M_L/L → ν, to one exponent for these laws
and for the full Gibbs law (14_limits.tex, l. 12-22).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Main
namespace Regime
variable {ι : Type*} {u : ι → ℕ}

/-! ### Δ ≤ 1: real centres -/

theorem half_even {R : Regime} (hX : R.X = univ) (hXo : R.Xo = Ioi 0) (e : Bdry) {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) :
    (e.r : ℝ) * ∫ x in R.centres e, f x = ∫ x, f x := by
  cases e with
  | periodic φ => simp only [Bdry.r, centres, hX, Nat.cast_one, one_mul, setIntegral_univ]
  | opened gm gp rev =>
    have h3 := integral_comp_abs (f := f)
    simp only [Bdry.r, centres, hXo, Nat.cast_ofNat]
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    rcases abs_choice x with h | h <;> simp only [h, hf]

theorem inner_line {R : Regime} (hp : R.p.re = 0) (hX : R.X = univ) (hXo : R.Xo = Ioi 0) (e : Bdry) {ρ : ι → ℝ → ℝ} {ν : ℝ}
    (hD : Raw.Dn volume u ρ) (hev : ∀ j, 1 ≤ u j → ∀ x, ρ j (-x) = ρ j x)
    (hs : HasSum (fun j => (u j : ℝ) * ∫ x, ρ j x) ν) : R.InnerData e u ρ ν := by
  have ho : IsOpen (R.centres e) := by
    cases e with
    | periodic φ => change IsOpen R.X; rw [hX]; exact isOpen_univ
    | opened gm gp rev => change IsOpen R.Xo; rw [hXo]; exact isOpen_Ioi
  have hi : R.inner e = R.centres e \ {0} := by
    ext x
    refine and_congr_right fun _ => ?_
    simp only [hp, mul_zero, mem_singleton_iff, ne_eq, mul_eq_zero, two_ne_zero, false_or, forall_const]
  refine ⟨?_, ?_, ho.measurableSet, fun f h1 h2 _ => ⟨f, h1, ⟨1, fun x => ?_⟩, fun x => by rw [hp, add_zero], fun _ _ => rfl⟩,
    fun j hj => (hD.int j hj).integrableOn, fun j hj => ae_restrict_of_ae (hD.nonneg j hj), ?_⟩
  · rw [hi]; exact ho.sdiff isClosed_singleton
  · rw [hi]
    refine measure_mono_null (t := {0}) (fun x hx => ?_) (measure_singleton _)
    by_contra h3
    exact hx.2 ⟨hx.1, h3⟩
  · rw [abs_of_nonneg (h2 x).1]; exact (h2 x).2
  · refine hs.congr_fun fun j => ?_
    by_cases hj : 1 ≤ u j
    · rw [half_even hX hXo e (hev j hj)]
    · rw [show u j = 0 by omega, Nat.cast_zero, zero_mul, zero_mul]

/-! ### Δ > 1: centres on the circle -/

theorem half_circ {Δ : ℝ} (e : Bdry) {f : AddCircle (2 * π) → ℝ} (hc : Continuous f) (hf : ∀ x, f (-x) = f x) :
    (e.r : ℝ) * ∫ x in (trigonometric Δ).centres e, f (x : AddCircle (2 * π)) = ∫ x, f x := by
  cases e with
  | periodic φ =>
    change ((1:ℕ) : ℝ) * ∫ x in Ioc 0 (2 * π), f (x : AddCircle (2 * π)) = _
    rw [Nat.cast_one, one_mul]
    have h := AddCircle.integral_preimage (2 * π) 0 f
    rwa [zero_add] at h
  | opened gm gp rev =>
    change ((2:ℕ) : ℝ) * ∫ x in Ioo 0 π, f (x : AddCircle (2 * π)) = _
    rw [Nat.cast_ofNat]
    exact TBA.circ_half hc hf

theorem inner_circ {Δ : ℝ} (e : Bdry) {ρ : ι → AddCircle (2 * π) → ℝ} {ν : ℝ} (hD : Raw.Dn volume u ρ)
    (hc : ∀ j, 1 ≤ u j → Continuous (ρ j)) (hev : ∀ j, 1 ≤ u j → ∀ x, ρ j (-x) = ρ j x)
    (hs : HasSum (fun j => (u j : ℝ) * ∫ x, ρ j x) ν) :
    (trigonometric Δ).InnerData e u (fun j x => ρ j (x : AddCircle (2 * π))) ν := by
  have hpi := Real.pi_pos
  have hsub : (trigonometric Δ).centres e ⊆ Ioc 0 (2 * π) := by
    cases e with
    | periodic φ => exact subset_rfl
    | opened gm gp rev => exact fun x hx => ⟨hx.1, by have := hx.2; linarith⟩
  have hm : MeasurableSet ((trigonometric Δ).centres e) := by
    cases e with
    | periodic φ => exact measurableSet_Ioc
    | opened gm gp rev => exact measurableSet_Ioo
  have hre : (trigonometric Δ).p.re = 2 * π := Complex.ofReal_re _
  have hi : (trigonometric Δ).inner e = ((trigonometric Δ).centres e ∩ Ioo 0 (2 * π)) \ {π} := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      rw [hre] at h2
      have h3 := hsub h1
      refine ⟨⟨h1, h3.1, lt_of_le_of_ne h3.2 fun h => h2 2 (by rw [h]; push_cast; ring)⟩, fun h => h2 1 ?_⟩
      rw [mem_singleton_iff.1 h]; push_cast; ring
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨h1, fun k h5 => h4 ?_⟩
      rw [hre] at h5
      have h6 : x = k * π := by linarith
      have h7 : (0:ℝ) < k := by
        by_contra h8
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h8) hpi.le
        linarith
      have h8 : (k:ℝ) < 2 := by
        by_contra h9
        have := mul_le_mul_of_nonneg_right (not_lt.1 h9) hpi.le
        linarith
      have h9 : k = 1 := by
        have h10 : (0:ℤ) < k := by exact_mod_cast h7
        have h11 : k < (2:ℤ) := by exact_mod_cast h8
        omega
      rw [h6, h9, Int.cast_one, one_mul]; rfl
  have ho : IsOpen ((trigonometric Δ).centres e ∩ Ioo 0 (2 * π)) := by
    cases e with
    | periodic φ =>
      change IsOpen (Ioc 0 (2 * π) ∩ Ioo 0 (2 * π))
      rw [inter_eq_self_of_subset_right Ioo_subset_Ioc_self]; exact isOpen_Ioo
    | opened gm gp rev => exact isOpen_Ioo.inter isOpen_Ioo
  refine ⟨?_, ?_, hm, fun f h1 h2 h3 => ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · rw [hi]; exact ho.sdiff isClosed_singleton
  · rw [hi]
    refine measure_mono_null (t := {π, 2 * π}) (fun x hx => ?_) ((toFinite _).measure_zero _)
    by_contra h3
    rw [mem_insert_iff, mem_singleton_iff, not_or] at h3
    have h4 := hsub hx.1
    exact hx.2 ⟨⟨hx.1, h4.1, lt_of_le_of_ne h4.2 h3.2⟩, h3.1⟩
  · have e0 : f 0 = f (0 + 2 * π) := by
      rw [h3 0 fun h => lt_irrefl _ (hsub h.1).1, zero_add, h3 (2 * π) fun h => h.2 2 (by rw [hre]; push_cast; ring)]
    haveI : Fact (0 < 2 * π) := ⟨by positivity⟩
    refine ⟨fun x => AddCircle.liftIoc (2 * π) 0 f (x : AddCircle (2 * π)),
      (AddCircle.liftIoc_continuous e0 h1.continuousOn).comp (AddCircle.continuous_mk' _), ⟨1, fun x => ?_⟩,
      fun x => ?_, fun x hx => AddCircle.liftIoc_coe_apply (by rw [zero_add]; exact hsub hx)⟩
    · have h4 : ∀ y : AddCircle (2 * π), |AddCircle.liftIoc (2 * π) 0 f y| ≤ 1 := fun y => by
        change |f _| ≤ 1
        rw [abs_of_nonneg (h2 _).1]; exact (h2 _).2
      exact h4 _
    · rw [hre]; exact congrArg _ (AddCircle.coe_add_period _ x)
  · have h4 := (AddCircle.measurePreserving_mk (2 * π) 0).integrable_comp_of_integrable (hD.int j hj)
    rw [zero_add] at h4
    exact IntegrableOn.mono_set (μ := volume) (f := fun x : ℝ => ρ j (x : AddCircle (2 * π))) h4 hsub
  · have h4 := (AddCircle.measurePreserving_mk (2 * π) 0).quasiMeasurePreserving.ae (hD.nonneg j hj)
    rw [zero_add] at h4
    exact ae_mono (Measure.restrict_mono hsub le_rfl) h4
  · refine hs.congr_fun fun j => ?_
    by_cases hj : 1 ≤ u j
    · rw [half_circ e (hc j hj) (hev j hj)]
    · rw [show u j = 0 by omega, Nat.cast_zero, zero_mul, zero_mul]

/-! ### From the sectors to the full ensemble -/

/-- The boundary terms in `Boundary.conv` for different sequences M_L have the same centres of physical roots. -/
theorem fraction_conv {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {m : ∀ n, Ω n → ℕ}
    {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {θ : ι → ℕ → ℝ} {ε c : ℝ} (e : Boundary) (J : ℝ) (neg : Bool) (M M' : ℕ → ℕ) :
    R.FractionCovered P (e.conv J neg M) w u θ ε c = R.FractionCovered P (e.conv J neg M') w u θ ε c := by
  cases e <;> rfl

theorem FractionCovered.mono {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry}
    {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {θ : ι → ℕ → ℝ} {ε c c' : ℝ} (h : R.FractionCovered P e w u θ ε c)
    (hc : c' ≤ c) : R.FractionCovered P e w u θ ε c' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => measure_mono fun ω hω h2 => hω (by
    obtain ⟨S, h3, h4⟩ := h2
    refine ⟨S, fun s => ⟨(h3 s).1, fun k => ?_⟩, h4⟩
    obtain ⟨x, h5, h6, l, h7⟩ := (h3 s).2 k
    refine ⟨x, h5, h6, l, h7.trans (Real.exp_le_exp.2 ?_)⟩
    have h8 : (0:ℝ) ≤ ((n+2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith)

/-- If the conclusion of Corollary 1.2 holds in every sequence of sectors M_L/L → ν, with an exponent that may depend on the
sequence, then it holds in the full ensemble (14_limits.tex, l. 12-22). -/
theorem fraction_full {R : Regime} {J h Δ : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h Δ e n) {b z ν : ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs b z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
    (h0 : 0 ≤ ν) (h1 : ν < 1) (J' : ℝ) (neg : Bool) {d : ∀ n, Spins (n+2) → ℕ} {w : ∀ n i, Fin (d n i) → ℂ ⊕ R.E}
    {θ : ι → ℕ → ℝ} {ε : ℝ} (hG : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∃ c : ℝ, 0 < c ∧ R.FractionCovered (fun n => (B n).sector b z (M n)) (e.conv J' neg M) w u θ ε c) :
    ∃ c : ℝ, 0 < c ∧ R.FractionCovered (fun n => (B n).gibbs b z) (e.conv J' neg 0) w u θ ε c := by
  obtain ⟨k, hk⟩ := full_of_sectors B hc h0 h1 (G := fun k n => {ω | ¬ ∃ S : Choice u (d n ω),
    (∀ s, S.cen s ∈ R.centres (e.conv J' neg 0) ∧ ∀ k', ∃ x, w n ω (S.mem s k') = .inl x ∧ R.Phys (e.conv J' neg 0) x ∧
      ∃ l : ℤ, ‖x - (S.cen s + (θ (S.typ s) (k'+1) : ℂ) * Complex.I) - l * R.p‖ ≤
        Real.exp (-(1 / ((k:ℝ) + 1) * (n+2 : ℕ)))) ∧
    (1 - ε) * ((d n ω : ℝ) / (e.conv J' neg 0).r) ≤ ∑ s, (u (S.typ s) : ℝ)}) fun M h2 h3 => by
      obtain ⟨c, h4, h5⟩ := hG M h2 h3
      rw [fraction_conv e J' neg M 0] at h5
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt h4
      exact ⟨k, h5.mono hk.le⟩
  exact ⟨_, Nat.one_div_pos_of_nat, hk⟩

/-- If the conclusion of Corollary 1.2 holds in every sequence of sectors M_L/L → ν, with an exponent that may depend on the
sequence, then one exponent serves for all these sequences and for the full ensemble (14_limits.tex, l. 12-22). -/
theorem fraction_common {R : Regime} {J h Δ : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h Δ e n) {b z ν : ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs b z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
    (h0 : 0 ≤ ν) (h1 : ν < 1) (J' : ℝ) (neg : Bool) {d : ∀ n, Spins (n+2) → ℕ} {w : ∀ n i, Fin (d n i) → ℂ ⊕ R.E}
    {θ : ι → ℕ → ℝ} {ε : ℝ} (hG : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∃ c : ℝ, 0 < c ∧ R.FractionCovered (fun n => (B n).sector b z (M n)) (e.conv J' neg M) w u θ ε c) :
    ∃ c : ℝ, 0 < c ∧
      (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
        R.FractionCovered (fun n => (B n).sector b z (M n)) (e.conv J' neg M) w u θ ε c) ∧
      R.FractionCovered (fun n => (B n).gibbs b z) (e.conv J' neg 0) w u θ ε c := by
  obtain ⟨k, hk, -, hk'⟩ := Chain.sectors_uniform (fun n => (B n).toLib) (b := b) h0
    (F := fun k n => {ω | ¬ ∃ S : Choice u (d n ω),
      (∀ s, S.cen s ∈ R.centres (e.conv J' neg 0) ∧ ∀ k', ∃ x, w n ω (S.mem s k') = .inl x ∧ R.Phys (e.conv J' neg 0) x ∧
        ∃ l : ℤ, ‖x - (S.cen s + (θ (S.typ s) (k'+1) : ℂ) * Complex.I) - l * R.p‖ ≤
          Real.exp (-(1 / ((k:ℝ) + 1) * (n+2 : ℕ)))) ∧
      (1 - ε) * ((d n ω : ℝ) / (e.conv J' neg 0).r) ≤ ∑ s, (u (S.typ s) : ℝ)}) fun M hM => by
    have h2 : ∀ᶠ n in atTop, min (M n) (n+2) = M n := by
      filter_upwards [hM.eventually (gt_mem_nhds h1)] with n hn
      rw [div_lt_one (by positivity)] at hn
      exact min_eq_left (by exact_mod_cast hn.le)
    obtain ⟨c, h4, h5⟩ := hG (fun n => min (M n) (n+2)) (fun n => min_le_right _ _)
      (hM.congr' (h2.mono fun n hn => by simp only [hn]))
    rw [fraction_conv e J' neg _ 0] at h5
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt h4
    refine ⟨k, (h5.mono hk.le).congr' (h2.mono fun n hn => ?_)⟩
    simp only [hn]
    rw [(B n).sector_eq b z (M n)]
  refine ⟨_, Nat.one_div_pos_of_nat (n := k), fun M h2 h3 => ?_, ?_⟩
  · rw [fraction_conv e J' neg M 0]
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    obtain ⟨κ, h4, h5⟩ := hk δ hδ
    filter_upwards [h5, h3.eventually (Metric.closedBall_mem_nhds ν h4)] with n h6 h7
    rw [(B n).sector_eq b z (M n)]
    exact h6 (M n) h7
  · refine (hk' z fun ε hε => (hc ε hε).congr fun n => ?_).congr fun n => ?_
    · rw [(B n).gibbs_eq b z]; rfl
    · rw [← (B n).gibbs_eq b z]

end Regime

#print axioms Regime.fraction_full
#print axioms Regime.fraction_common
end XXZ.AnnalsGibbs.TBA.Main
end
