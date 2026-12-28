import Dual

/-! Reaching the empty record. If every iterate of a nonnegative function
vanishes at a legal site, positivity of the rate forces the same vanishing
at almost every legal successor. Intersect these full-measure sets over the
countable set of powers before choosing a shorter record. -/
noncomputable section
open MeasureTheory Set

namespace XXZ.AnnalsGibbs.Original

theorem realRow_integrable (b Δ z : ℝ) (f : RSpace) :
    ∀ᵐ s ∂siteLaw, Integrable
      (fun q : Record × Bool => rate b Δ z s (s.2.1,q) * f (s.2.1,q)) tailLaw := by
  have hi : MemLp (fun t => (f t : ℂ)) 2 siteLaw :=
    (memLp_congr_ae (RealPart.I_ae f)).mp (Lp.memLp _)
  filter_upwards [row_integrable b Δ z hi] with s hs
  simpa only [link_rate, ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]
    using hs.re

/-- A row with zero integral annihilates a nonnegative function on almost
every legal successor. The shared record is fixed in this assertion. -/
theorem realStep_zero_tail {b : ℝ} (hb : b ≠ 0) (Δ z : ℝ)
    {f : RSpace} (hf : 0 ≤ f) :
    ∀ᵐ s ∂siteLaw, legal s → (realStep b Δ z f) s ≤ 0 →
      ∀ᵐ q ∂tailLaw, legal (s.2.1,q) → f (s.2.1,q) = 0 := by
  have hp : ∀ᵐ t ∂siteLaw, 0 ≤ f t := (Lp.coeFn_nonneg f).mpr hf
  filter_upwards [realStep_ae b Δ z f (Filter.EventuallyEq.refl _ _),
    realRow_integrable b Δ z f, ae_shared (Measure.ae_ae_of_ae_prod hp)] with s he hi hn
  intro hs h
  rw [he, realRow] at h
  have hnn : 0 ≤ᵐ[tailLaw] fun q => rate b Δ z s (s.2.1,q) * f (s.2.1,q) :=
    hn.mono fun q hq => mul_nonneg (rate_nonneg _ _ _ _ _) hq
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp
    (le_antisymm h (integral_nonneg_of_ae hnn))
  filter_upwards [hz] with q hq
  intro ht
  exact (mul_eq_zero.mp hq).resolve_left (rate_pos hb Δ z hs ht).ne'

theorem reach_empty {b : ℝ} (hb : b ≠ 0) (Δ z : ℝ)
    (hd : ∀ B : Record, B ≠ empty → ∃ l : Bool,
      0 < pathMeasure {D | admissible B D l ∧ D.events.length < B.events.length}) :
    ∀ᵐ s ∂siteLaw, legal s → ∃ n : ℕ, 0 < ((realStep b Δ z ^ n) (deltaPath false)) s := by
  let g (n : ℕ) := (realStep b Δ z ^ n) (deltaPath false)
  let P (s : Triple) := ∃ n : ℕ, 0 < g n s
  have hbase : P (base false) := by
    refine ⟨0, ?_⟩
    have he := at_atom (mass_base false) (deltaPath_ae false)
    simp [g, he, unitPath]
  have ht : ∀ᵐ s ∂siteLaw, legal s → ¬ P s →
      ∀ᵐ q ∂tailLaw, legal (s.2.1,q) → ¬ P (s.2.1,q) := by
    have hall := ae_all_iff.mpr fun n : ℕ => realStep_zero_tail hb Δ z
      (realStep_pow_nonneg b Δ z n (deltaPath_pos false))
    filter_upwards [hall] with s hs
    intro hl h
    have hz : ∀ᵐ q ∂tailLaw, ∀ n, legal (s.2.1,q) → g n (s.2.1,q) = 0 := by
      apply ae_all_iff.mpr
      intro n
      apply hs n hl
      have hle : g (n+1) s ≤ 0 := le_of_not_gt (fun hp => h ⟨n+1, hp⟩)
      rwa [show g (n+1) = realStep b Δ z (g n) by
        simp only [g, pow_succ', mul_apply_eq_comp]] at hle
    filter_upwards [hz] with q hq
    rintro hq' ⟨n, hn⟩
    exact hn.ne' (hq n hq')
  have bounded (k : ℕ) : ∀ᵐ s ∂siteLaw, legal s → s.2.1.events.length < k → P s := by
    induction k with
    | zero => exact .of_forall fun _ _ hk => (Nat.not_lt_zero _ hk).elim
    | succ k ih =>
      filter_upwards [ht, ae_shared (Measure.ae_ae_of_ae_prod ih)] with s hs hnext
      intro hl hk
      by_contra hn
      have hz := hs hl hn
      by_cases hB : s.2.1 = empty
      · rw [hB] at hz
        exact at_atom (mass_tail false) hz (legal_base false) hbase
      obtain ⟨l, hmass⟩ := hd s.2.1 hB
      have hfreq : ∃ᵐ D ∂pathMeasure, admissible s.2.1 D l ∧
          D.events.length < s.2.1.events.length := frequently_ae_iff.mpr hmass.ne'
      obtain ⟨D, ⟨hD, hlen⟩, hI, hZ⟩ := (hfreq.and_eventually
        ((Measure.ae_ae_of_ae_prod hnext).and (Measure.ae_ae_of_ae_prod hz))).exists
      exact at_atom (Measure.count_singleton l) hZ hD
        (at_atom (Measure.count_singleton l) hI hD (hlen.trans_le (Nat.le_of_lt_succ hk)))
  filter_upwards [ae_all_iff.mpr bounded] with s hs
  exact fun hl => hs _ hl (Nat.lt_succ_self _)

end XXZ.AnnalsGibbs.Original
