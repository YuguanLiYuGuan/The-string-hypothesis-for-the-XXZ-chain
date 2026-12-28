import AnnalsGibbs.ClaudeTBAXiP
import AnnalsGibbs.ClaudeTBAThmR
import AnnalsGibbs.ClaudeTBATerm

/-!
Four statements for the easy plane (09_segments.tex, 12_endpoints.tex, 13_matching.tex).

* α = p/s.  By (eq:cycle) the ratios Z_{0s} and W_{0s} of a full period are 1 + C/(ςh_0) and 1 + ςC/h_s with C = F_{1s}, where
  Q_{i+s} = ςQ_i.  At almost every point of the strip |y| < π/s the exponent of C is smaller than that of h_0 and h_s.  Hence both
  ratios are exponentially close to one, along sequences of samples and in the mean over the samples (`cyc_exp`, `cyc_one`).
* (5.27) at w + η₀.  It follows from (5.27) at w - η₀ by complex conjugation (`edge_second`), and the difference of the two is the
  derivative in the height of (5.3) at the length s (`edge_diff`).
* (5.29) and (5.30).  By (5.28) the function S(π+s-a) - S(π+s+a) of the offset s is given on both sides of s = πA_r.  Its kink
  there is the difference of the transforms of two line measures (`ML_kink`).  This gives the jump ρ_j dx at the exit of an
  ordinary string (`line_jump`) and the measures ρ₊ dx and ρ₋ dx at the two sides of the terminal exit (`line_terminal`).
* The pairing ⟨T,δh⟩ - ⟨H,𝒦δh⟩ in the proof of (5.24) (`terminal_pairing`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Seg

/-- (eq:cycle), one factor at a time: if Q_s = ςQ_0 and Q_{s+1} = ςQ_1 then Z_{0s} = 1 + C/(ςh_0) and W_{0s} = 1 + ςC/h_s with
C = F_{1s}. -/
theorem cycle_ZW {h Q : ℕ → ℂ} (hh : ∀ l, h l ≠ 0) (hQ : ∀ l, Q l ≠ 0) {s : ℕ} (hs : 1 ≤ s) {ς : ℂ} (hς : ς ≠ 0)
    (e0 : Q s = ς * Q 0) (e1 : Q (s+1) = ς * Q 1) :
    Zl h Q 0 s = 1 + Fu h Q 1 s / (ς * h 0) ∧ Wr h Q 0 s = 1 + ς * Fu h Q 1 s / h s := by
  have h1 := hQ 0
  have h2 := hQ 1
  have h3 := hh 0
  have h4 := hh s
  constructor
  · unfold Zl
    rw [Nat.zero_add, Fu_first hQ hs, e0]
    field_simp
  · unfold Wr
    rw [Nat.zero_add, Fu_last hQ hs, e1]
    field_simp

/-- (eq:cycle): p_{0s} = Z_{0s} W_{0s} = (1 + C/(ςh_0))(1 + ςC/h_s) under the same hypotheses. -/
theorem cycle_p {h Q : ℕ → ℂ} (hh : ∀ l, h l ≠ 0) (hQ : ∀ l, Q l ≠ 0) {s : ℕ} (hs : 1 ≤ s) {ς : ℂ} (hς : ς ≠ 0)
    (e0 : Q s = ς * Q 0) (e1 : Q (s+1) = ς * Q 1) :
    p h Q 0 s = (1 + Fu h Q 1 s / (ς * h 0)) * (1 + ς * Fu h Q 1 s / h s) := by
  obtain ⟨h1, h2⟩ := cycle_ZW hh hQ hs hς e0 e1
  rw [← Z_mul_W hQ, h1, h2]

/-- If h_0 and h_s have the exponent H and C = F_{1s} has the exponent G < H, then Z_{0s} and W_{0s} are exponentially close to
one: |Z_{0s} - 1| + |W_{0s} - 1| < e^{-N(H-G-ε)} for large N. -/
theorem cycle_small {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {h Q : ℕ → ℕ → ℂ} (hh : ∀ L l, h L l ≠ 0) (hQ : ∀ L l, Q L l ≠ 0)
    {s : ℕ} (hs : 1 ≤ s) {ς : ℕ → ℂ} (hς : ∀ L, ‖ς L‖ = 1) (e0 : ∀ L, Q L s = ς L * Q L 0) (e1 : ∀ L, Q L (s+1) = ς L * Q L 1)
    {H G : ℝ} (E0 : Lm N (fun L => h L 0) H) (Es : Lm N (fun L => h L s) H)
    (C : Lm N (fun L => Fu (h L) (Q L) 1 s) G) (hG : G < H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ‖Zl (h L) (Q L) 0 s - 1‖ + ‖Wr (h L) (Q L) 0 s - 1‖ < Real.exp (-(N L) * (H - G - ε)) := by
  have hς0 : ∀ L, ς L ≠ 0 := fun L h => by have := hς L; rw [h, norm_zero] at this; exact zero_ne_one this
  have lς : Lm N ς 0 := ⟨Eventually.of_forall hς0, by simp only [lg, hς, Real.log_one, zero_div]; exact tendsto_const_nhds⟩
  have z1 : Lm N (fun L => Fu (h L) (Q L) 1 s / (ς L * h L 0)) (G - H) := by
    have := C.div (lς.mul E0); rwa [zero_add] at this
  have w1 : Lm N (fun L => ς L * Fu (h L) (Q L) 1 s / h L s) (G - H) := by
    have := (lς.mul C).div Es; rwa [zero_add] at this
  have hε2 : 0 < ε/2 := by linarith
  filter_upwards [Ang.XiP.sma_lt hN (.inr ⟨z1, by linarith⟩) (.inr (le_refl (-(G - H)))) hε2,
    Ang.XiP.sma_lt hN (.inr ⟨w1, by linarith⟩) (.inr (le_refl (-(G - H)))) hε2, hN.eventually_ge_atTop (2/ε)] with L a1 a2 a3
  obtain ⟨c1, c2⟩ := cycle_ZW (hh L) (hQ L) hs (hς0 L) (e0 L) (e1 L)
  rw [c1, c2, add_sub_cancel_left, add_sub_cancel_left]
  have a4 : 1 ≤ N L * (ε/2) := by
    have := mul_le_mul_of_nonneg_right a3 hε2.le
    have e1 : 2/ε * (ε/2) = 1 := by field_simp
    linarith
  have a5 : 2 ≤ Real.exp (N L * (ε/2)) := by linarith [Real.add_one_le_exp (N L * (ε/2))]
  have a6 : Real.exp (-(N L) * (H - G - ε)) = Real.exp (N L * (ε/2)) * Real.exp (-(N L) * (-(G - H) - ε/2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [a6]
  have a7 := mul_le_mul_of_nonneg_right a5 (Real.exp_pos (-(N L) * (-(G - H) - ε/2))).le
  linarith

end XXZ.AnnalsGibbs.TBA.Seg

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg

variable {α : ℝ} {J : ℕ} {Λ : ℕ∞} {H T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {μ : Measure Cyl}

/-! ### Z and W of a full period -/

/-- |Z_{0s} - 1| + |W_{0s} - 1| at w = x + i(π+y).  For α = p/s and |y| < π/s the period starts at the edge closest to π. -/
def cycSum (e : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (α : ℝ) (s : ℕ) (p : ℝ × ℝ) : ℝ :=
  let w := wL (p.1, π + p.2)
  let q := fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)
  ‖Seg.Zl (fun l => e l w) q 0 s - 1‖ + ‖Seg.Wr (fun l => e l w) q 0 s - 1‖

/-- The product h_0 h_s Q_1 Q_s of the denominators of Z_{0s} and W_{0s} at the same point. -/
def cycDen (e : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (α : ℝ) (s : ℕ) (p : ℝ × ℝ) : ℂ :=
  let w := wL (p.1, π + p.2)
  let q := fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)
  e 0 w * e s w * (q 1 * q s)

/-- The rate: the exponent of h_0 minus that of C = F_{1s}. -/
def cycRate (α : ℝ) (H : ℕ → ℝ → ℝ) (J : ℕ) (p : ℝ × ℝ) : ℝ := Th p.1 |p.2| - gaD α H J p.1 |p.2|

/-- Z_{0s} and W_{0s} at one point, s = D_J. -/
theorem last_cycle (hJ : Complete α J) {V : ℝ → ℝ} {x y : ℝ} {N κ : ℕ → ℝ} {e q : ℕ → ℕ → ℂ} (h : PtL α H J V x y N κ e q)
    {ς : ℕ → ℂ} (hς : ∀ L, ‖ς L‖ = 1 ∧ q L ((row α J).u + (row α J).v) = ς L * q L 0 ∧
      q L ((row α J).u + (row α J).v + 1) = ς L * q L 1) (hP : Pos α H (J+1) x y)
    (hy0 : y ≠ 0) (hy : |y| < π * (row α J).c) (hG : 0 < cycRate α H J (x, y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ‖Zl (e L) (q L) 0 ((row α J).u + (row α J).v) - 1‖ + ‖Wr (e L) (q L) 0 ((row α J).u + (row α J).v) - 1‖ <
      Real.exp (-(N L) * (cycRate α H J (x, y) - ε)) := by
  have hd := hJ.d_last
  obtain ⟨-, p, hp, -, -⟩ := hJ.rational
  have hs1 : 1 ≤ (row α J).u + (row α J).v := by have := (hJ.inv J le_rfl).v_pos; omega
  have hs0 : (((row α J).u + (row α J).v : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : (row α J).u + (row α J).v ≠ 0)
  have hp' : (((row α J).u + (row α J).v : ℕ) : ℝ) * α = p := by rw [mul_comm]; exact (eq_div_iff hs0).1 hp
  have cC := (gaps_small hJ.isLen h.toPtF hJ.one_le le_rfl hP hy0 hy (by rw [hd]; ring)).2
  have E0 : Lm N (fun L => e L 0) (Th x |y|) := by
    rw [Th_abs]; exact ⟨Eventually.of_forall fun L => h.he L 0, by simpa using h.le 0⟩
  have Es : Lm N (fun L => e L ((row α J).u + (row α J).v)) (Th x |y|) := by
    rw [Th_abs]
    refine ⟨Eventually.of_forall fun L => h.he L _, ?_⟩
    have h1 := h.le ((row α J).u + (row α J).v)
    rwa [show y + 2 * (((row α J).u + (row α J).v : ℕ) : ℝ) * (π*α) = y + p * (2*π) by linear_combination 2 * π * hp',
      Th_per] at h1
  exact cycle_small h.hN h.he h.hq hs1 (fun L => (hς L).1) (fun L => (hς L).2.1) (fun L => (hς L).2.2) E0 Es cC
    (by unfold cycRate at hG; linarith) hε

/-- The rate is positive at almost every point of the strip |y| < πc_J. -/
theorem cycRate_pos (hJ : Complete α J) (C : Plane.Competitor α J T ρ τ) (hr : Reg J (Plane.holes (J:ℕ∞) T ρ τ))
    (hT : ∀ r : ℕ, 1 ≤ r → r ≤ J → ∀ᵐ x, 0 < T r x) (hρ : ∀ r : ℕ, 1 ≤ r → r < J → ∀ᵐ x, 0 < ρ r x)
    {V : ℝ → ℝ → ℝ} (hVp : ∀ x s (m : ℤ), V x (s + m * (2*π)) = V x s)
    (h : ∀ᵐ p : ℝ × ℝ, ∃ (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ) (ς : ℕ → ℂ), PtL α (Plane.holes (J:ℕ∞) T ρ τ) J (V p.1) p.1 p.2 N κ e q ∧
      ∀ L, ‖ς L‖ = 1 ∧ q L ((row α J).u + (row α J).v) = ς L * q L 0 ∧ q L ((row α J).u + (row α J).v + 1) = ς L * q L 1) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c → 0 < cycRate α (Plane.holes (J:ℕ∞) T ρ τ) J p := by
  have h1 : ∀ᵐ p : ℝ × ℝ, p.2 ∈ Ioo 0 (π * (row α J).c) → gaD α (Plane.holes (J:ℕ∞) T ρ τ) J p.1 p.2 ≤ Th p.1 p.2 := by
    filter_upwards [h, Pos_all hJ C hr hT hρ hVp h] with p a1 a2 hp
    obtain ⟨N, κ, e, q, ς, a3, a4⟩ := a1
    have := (last_point hJ a3 a4 a2 (hVp p.1) hp.1.ne' (by rw [abs_of_pos hp.1]; exact hp.2)).1
    rwa [abs_of_pos hp.1] at this
  have h2 : ∀ᵐ p : ℝ × ℝ, p.2 ∈ Ioo 0 (π * (row α J).c) → gaD α (Plane.holes (J:ℕ∞) T ρ τ) J p.1 p.2 < Th p.1 p.2 := by
    rw [Measure.volume_eq_prod] at h1 ⊢
    have hx0 : ∀ᵐ x : ℝ, x ≠ 0 := Measure.ae_ne volume 0
    refine (Measure.ae_prod_iff_ae_ae ?_).2 ?_
    · have s1 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo 0 (π * (row α J).c)} := measurable_snd measurableSet_Ioo
      exact s1.imp (measurableSet_lt (gaD_meas J) Th_meas)
    · filter_upwards [Measure.ae_ae_of_ae_prod h1, ae_last hJ C hr, hT J hJ.one_le le_rfl, hx0] with x b1 b2 b3 b4
      exact last_pos hJ hr b4 b3 b2 b1
  filter_upwards [ae_abs h2, ae_ne_zero] with p a2 a3 hp
  exact sub_pos.2 (a2 ⟨abs_pos.2 a3, hp⟩)

section Meas
variable {e : ℕ → ℂ → ℂ} {Q : ℂ → ℂ}

theorem cycSum_meas (he : ∀ l, Measurable (e l)) (hQ : Measurable Q) (α : ℝ) (s : ℕ) : Measurable (cycSum e Q α s) := by
  have hw : Measurable fun p : ℝ × ℝ => wL (p.1, π + p.2) := by unfold wL; fun_prop
  have hq : ∀ l : ℕ, Measurable fun p : ℝ × ℝ => Q (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I) :=
    fun l => hQ.comp (hw.add_const _)
  have hF : ∀ a b : ℕ, Measurable fun p : ℝ × ℝ => Fu (fun l => e l (wL (p.1, π + p.2)))
      (fun l : ℕ => Q (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) a b := fun a b => by
    unfold Fu Yr
    exact ((hq a).mul (hq b)).mul (Finset.measurable_fun_sum _ fun l _ => ((he l).comp hw).div ((hq l).mul (hq (l+1))))
  exact (((((hF 0 s).mul (hq (0+1))).div (((he 0).comp hw).mul (hq s))).sub_const 1).norm).add
    ((((hF (0+1) (s+1)).mul (hq s)).div (((he s).comp hw).mul (hq (0+1)))).sub_const 1).norm

theorem cycDen_meas (he : ∀ l, Measurable (e l)) (hQ : Measurable Q) (α : ℝ) (s : ℕ) : Measurable (cycDen e Q α s) := by
  have hw : Measurable fun p : ℝ × ℝ => wL (p.1, π + p.2) := by unfold wL; fun_prop
  have hq : ∀ l : ℕ, Measurable fun p : ℝ × ℝ => Q (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I) :=
    fun l => hQ.comp (hw.add_const _)
  exact (((he 0).comp hw).mul ((he s).comp hw)).mul ((hq 1).mul (hq s))

theorem cycRate_meas (α : ℝ) (H : ℕ → ℝ → ℝ) (J : ℕ) : Measurable (cycRate α H J) :=
  (XiP.abs_meas Th_meas).sub (XiP.abs_meas (gaD_meas J))

end Meas

section Prob
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] (hJ : Complete α J) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
  (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) →
    InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
  (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
  (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
  {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  (h315 : LimitABp J α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
    fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
include hJ hI hI0 hId hr hν h315

/-- The rate is positive at almost every point of the strip |y| < πc_J for the equilibrium state. -/
theorem cycRate_ae : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c → 0 < cycRate α (hE J α b z) J p := by
  have hL := hJ.isLen
  have hpos := eq_pos hL b z
  by_contra h0
  have h1 := XiP.seq_core P hL b z hI hI0 hId e r hr hν h315 (B := fun L => univ) fun φ ω m₀ hm₀ _ _ _ _ _ h7 => by
    choose ς h9 h10 using fun k => Q_period hJ (r (φ k) (ω k))
    exact absurd (cycRate_pos hJ (eqComp hL b z) (eq_reg hL b z)
      (fun r h1 h2 => ae_of_all _ fun x => (hpos r h1 (by exact_mod_cast h2) x).1)
      (fun r h1 h2 => ae_of_all _ fun x => (hpos r h1 (by exact_mod_cast h2.le) x).2) (V := fun x s => VP m₀ s x)
      (fun x s j => VP_per m₀ j rfl x)
      (h7.mono fun p hp => ⟨_, _, _, _, ς, hp, fun k => ⟨h9 k, h10 k _ 0, h10 k _ 1⟩⟩)) h0
  simp only [measure_univ] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- Z_{0s} and W_{0s} in probability, with the rate: for a compact subset K of the strip |y| < πc_J, the mean over the samples of
the area of the points of K at which a denominator vanishes or |Z_{0s} - 1| + |W_{0s} - 1| ≥ e^{-rL(rate - ε)} tends to zero. -/
theorem cyc_small {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : ∀ p ∈ K, |p.2| < π * (row α J).c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => ∫⁻ ω, volume {p ∈ K |
      cycDen (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α ((row α J).u + (row α J).v) p = 0 ∨
      Real.exp (-((e.r * L : ℕ) : ℝ) * (cycRate α (hE J α b z) J p - ε)) ≤
        cycSum (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α ((row α J).u + (row α J).v) p} ∂P L)
      atTop (𝓝 0) := by
  have hL := hJ.isLen
  have hpos := eq_pos hL b z
  refine XiP.mean_zero P hK.measure_lt_top.ne (fun L ω => measure_mono fun p hp => hp.1) fun δ hδ => ?_
  refine XiP.seq_core P hL b z hI hI0 hId e r hr hν h315 fun φ ω m₀ hm₀ _ _ _ _ _ h7 => ?_
  choose ς h9 h10 using fun k => Q_period hJ (r (φ k) (ω k))
  have h1 := Pos_all hJ (eqComp hL b z) (eq_reg hL b z)
    (fun r h1 h2 => ae_of_all _ fun x => (hpos r h1 (by exact_mod_cast h2) x).1)
    (fun r h1 h2 => ae_of_all _ fun x => (hpos r h1 (by exact_mod_cast h2.le) x).2) (V := fun x s => VP m₀ s x)
    (fun x s j => VP_per m₀ j rfl x)
    (h7.mono fun p hp => ⟨_, _, _, _, ς, hp, fun k => ⟨h9 k, h10 k _ 0, h10 k _ 1⟩⟩)
  have h2 := XiP.vol_zero hK (S := fun k => {p ∈ K |
        cycDen (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) (Qplane (r (φ k) (ω k))) α
          ((row α J).u + (row α J).v) p = 0 ∨
        Real.exp (-((e.r * φ k : ℕ) : ℝ) * (cycRate α (hE J α b z) J p - ε)) ≤
          cycSum (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) (Qplane (r (φ k) (ω k))) α
            ((row α J).u + (row α J).v) p})
    (fun k => hK.measurableSet.inter (((cycDen_meas (XiP.h_meas e _ _) (XiP.Qplane_meas _) α _) (measurableSet_singleton 0)).union
      (measurableSet_le (Real.measurable_exp.comp (((cycRate_meas α (hE J α b z) J).sub measurable_const).const_mul _))
        (cycSum_meas (XiP.h_meas e _ _) (XiP.Qplane_meas _) α _))))
    (fun k p hp => hp.1) (by
      filter_upwards [h7, h1, ae_ne_zero, cycRate_ae P hJ b z hI hI0 hId e r hr hν h315] with p a1 a2 a3 a4 hpK
      have hy := hKs p hpK
      filter_upwards [last_cycle hJ a1 (ς := ς) (fun k => ⟨h9 k, h10 k _ 0, h10 k _ 1⟩) a2 a3 hy (a4 hy) hε] with k hk h3
      rcases h3.2 with h4 | h4
      · exact mul_ne_zero (mul_ne_zero (a1.he k 0) (a1.he k _)) (mul_ne_zero (a1.hq k 1) (a1.hq k _)) h4
      · exact absurd h4 (not_le.2 hk))
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds hδ)).exists
  exact ⟨k, fun h3 => absurd h3 (not_le.2 hk)⟩

/-- **Z_{0s} and W_{0s} are exponentially close to one** (09_segments.tex, after Lemma 5.1): for a compact subset K of the strip
|y| < π/s and δ > 0 there is γ > 0 such that, for large L, the mean over the samples of the area of the points of K at which a
denominator vanishes or |Z_{0s} - 1| + |W_{0s} - 1| ≥ e^{-γrL} is at most δ. -/
theorem cyc_exp {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : ∀ p ∈ K, |p.2| < π * (row α J).c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ L in atTop, ∫⁻ ω, volume {p ∈ K |
      cycDen (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α ((row α J).u + (row α J).v) p = 0 ∨
      Real.exp (-(γ * ((e.r * L : ℕ) : ℝ))) ≤
        cycSum (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α ((row α J).u + (row α J).v) p} ∂P L ≤
      ENNReal.ofReal δ := by
  have hδ2 : 0 < ENNReal.ofReal (δ/2) := ENNReal.ofReal_pos.2 (by linarith)
  have h1 := XiP.vol_zero hK (S := fun n : ℕ => {p ∈ K | cycRate α (hE J α b z) J p ≤ 2 * (1/((n:ℝ)+1))})
    (fun n => hK.measurableSet.inter (measurableSet_le (cycRate_meas α (hE J α b z) J) measurable_const)) (fun n p hp => hp.1)
    ((cycRate_ae P hJ b z hI hI0 hId e r hr hν h315).mono fun p hp hpK => by
      have h2 : 0 < cycRate α (hE J α b z) J p / 2 := half_pos (hp (hKs p hpK))
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h2)] with n hn h3
      exact absurd h3.2 (not_le.2 (by linarith)))
  obtain ⟨m, hm⟩ := (h1.eventually (gt_mem_nhds hδ2)).exists
  have hγ : 0 < 1/((m:ℝ)+1) := by positivity
  refine ⟨1/((m:ℝ)+1), hγ, ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (cyc_small P hJ b z hI hI0 hId e r hr hν h315 hK hKs hγ) _ hδ2] with L hL'
  generalize 1/((m:ℝ)+1) = γ at *
  calc _ ≤ ∫⁻ ω, (volume {p ∈ K | cycRate α (hE J α b z) J p ≤ 2 * γ} + volume {p ∈ K |
        cycDen (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α ((row α J).u + (row α J).v) p = 0 ∨
        Real.exp (-((e.r * L : ℕ) : ℝ) * (cycRate α (hE J α b z) J p - γ)) ≤
          cycSum (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α
            ((row α J).u + (row α J).v) p}) ∂P L := by
        refine lintegral_mono fun ω => (measure_mono fun p hp => ?_).trans (measure_union_le _ _)
        by_cases h2 : cycRate α (hE J α b z) J p ≤ 2 * γ
        · exact Or.inl ⟨hp.1, h2⟩
        · refine Or.inr ⟨hp.1, hp.2.imp id fun h4 => le_trans (Real.exp_le_exp.2 ?_) h4⟩
          have h3 : (0:ℝ) ≤ ((e.r * L : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith [mul_nonneg h3 (by linarith : 0 ≤ cycRate α (hE J α b z) J p - 2 * γ)]
    _ ≤ ENNReal.ofReal (δ/2) + ENNReal.ofReal (δ/2) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        exact add_le_add hm.le hL'
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

/-- **Z_{0s} → 1 and W_{0s} → 1 in measure** for the product of the sampling law and area, on compact subsets of |y| < π/s. -/
theorem cyc_one {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : ∀ p ∈ K, |p.2| < π * (row α J).c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => ∫⁻ ω, volume {p ∈ K |
      cycDen (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α ((row α J).u + (row α J).v) p = 0 ∨
      ε ≤ cycSum (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α ((row α J).u + (row α J).v) p} ∂P L)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨δ', h0, h1⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ENNReal.ofReal δ' ≤ δ := by
    rcases eq_or_ne δ ⊤ with rfl | h
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' h, (ENNReal.ofReal_toReal h).le⟩
  obtain ⟨γ, h2, h3⟩ := cyc_exp P hJ b z hI hI0 hId e r hr hν h315 hK hKs h0
  have h4 : Tendsto (fun L : ℕ => Real.exp (-(γ * ((e.r * L : ℕ) : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop.comp e.tendsto_rL).const_mul_atTop h2)
  filter_upwards [h3, h4.eventually (gt_mem_nhds hε)] with L a1 a2
  refine le_trans (lintegral_mono fun ω => measure_mono fun p hp => ?_) (a1.trans h1)
  exact ⟨hp.1, hp.2.imp id fun h5 => a2.le.trans h5⟩

end Prob

/-! ### The second sign of (5.27) -/

theorem kV_neg (θ : Circ) (x : ℝ) : kV (-θ) x = -kV θ x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  change kV (-(t : Circ)) x = -kV (t : Circ) x
  rw [← AddCircle.coe_neg, kV_coe, kV_coe, Real.sin_neg, Real.cos_neg, neg_div]

/-- The derivative in the height of the potential of a measure invariant under conjugation is odd in the height. -/
theorem KV_neg (hμ : μ.map reflCyl = μ) (θ : Circ) (x : ℝ) : KV μ (-θ) x = -KV μ θ x := by
  have hm : Measurable fun p : Circ × ℝ => (-p.1, p.2) := by fun_prop
  have hk : Measurable fun p : Circ × ℝ => kV (-θ - p.1) (x - p.2) := by
    have h : Measurable fun p : Circ × ℝ => ((-θ - p.1, x - p.2) : Circ × ℝ) :=
      (measurable_const.sub measurable_fst).prodMk (by fun_prop)
    have h0 := StripT.kV_meas.comp h
    exact h0
  unfold KV
  conv_lhs => rw [← mC_refl hμ]
  rw [integral_map hm.aemeasurable hk.aestronglyMeasurable, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [show -θ - (-p.1, p.2).1 = -(θ - p.1) by change -θ - -p.1 = _; abel, kV_neg]

/-- **(5.27) with the second sign**, differentiated in the height: at the phase π + y + a, |y| < π/s, the derivative of the
potential is Th'/2 - (π/2) C_{y/π} X_s plus the same integral of W. -/
theorem edge_second (hμ : μ.map reflCyl = μ) (hE : EdgeV α J T ρ τ μ) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c → KV μ ((π + (p.2 + π*α) : ℝ) : Circ) p.1 =
      Th' p.1 p.2 / 2 - π/2 * (mulC (XDh α (Plane.holes (J:ℕ∞) T ρ τ) J) p.2 p.1).re +
        1/(4*(row α J).c) * ∫ u, (T J u - ρ J u - τ u) *
          (Real.sin (p.2/(row α J).c) / (Real.cosh ((p.1-u)/(row α J).c) + Real.cos (p.2/(row α J).c))) := by
  have h1 : ∀ᵐ p : ℝ × ℝ, |-p.2| < π * (row α J).c → KV μ ((π + (-p.2 - π*α) : ℝ) : Circ) p.1 =
      Th' p.1 (-p.2) / 2 + π/2 * (mulC (XDh α (Plane.holes (J:ℕ∞) T ρ τ) J) (-p.2) p.1).re +
        1/(4*(row α J).c) * ∫ u, (T J u - ρ J u - τ u) *
          (Real.sin (-p.2/(row α J).c) / (Real.cosh ((p.1-u)/(row α J).c) + Real.cos (-p.2/(row α J).c))) := by
    have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
    unfold EdgeV at hE
    rw [Measure.volume_eq_prod] at hE ⊢
    exact h2.quasiMeasurePreserving.ae hE
  filter_upwards [h1] with p hp hy
  have h2 := hp (by rwa [abs_neg])
  have e1 : ((π + (-p.2 - π*α) : ℝ) : Circ) = -((π + (p.2 + π*α) : ℝ) : Circ) := by
    rw [← AddCircle.coe_neg]; exact coe_eq 1 (by push_cast; ring)
  have e2 : Th' p.1 (-p.2) = -Th' p.1 p.2 := by unfold Th'; rw [Real.sin_neg, Real.cos_neg, neg_div]
  have e3 : ∀ Φ : ℝ → ℂ, mulC Φ (-p.2) p.1 = mulC Φ p.2 p.1 := fun Φ => by
    have h : ∀ κ : ℝ, Real.cosh (-p.2 * κ) = Real.cosh (p.2 * κ) := fun κ => by rw [neg_mul, Real.cosh_neg]
    unfold mulC
    simp only [h]
  have e4 : ∫ u, (T J u - ρ J u - τ u) *
      (Real.sin (-p.2/(row α J).c) / (Real.cosh ((p.1-u)/(row α J).c) + Real.cos (-p.2/(row α J).c))) =
      -∫ u, (T J u - ρ J u - τ u) *
      (Real.sin (p.2/(row α J).c) / (Real.cosh ((p.1-u)/(row α J).c) + Real.cos (p.2/(row α J).c))) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    beta_reduce
    rw [neg_div, Real.sin_neg, Real.cos_neg]; ring
  rw [e1, KV_neg hμ, e2, e3, e4] at h2
  linear_combination -h2

/-- The difference of the two signs of (5.27) is the derivative in the height of (5.3) at the length s = D_J:
∂_y (V(w-η₀) - V(w+η₀)) = π C_{y/π} X_s. -/
theorem edge_diff (hμ : μ.map reflCyl = μ) (hE : EdgeV α J T ρ τ μ) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c →
      KV μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 - KV μ ((π + (p.2 + π*α) : ℝ) : Circ) p.1 =
        π * (mulC (XDh α (Plane.holes (J:ℕ∞) T ρ τ) J) p.2 p.1).re := by
  filter_upwards [hE, edge_second hμ hE] with p h1 h2 hy
  rw [h1 hy, h2 hy]; ring

/-! ### The jumps (5.29) and (5.30) -/

/-- Let D(s) = S(π+s-a) - S(π+s+a) equal -g(s) on the right of s₀ and -g(s) - 2κ sinh(q(s-s₀)) on the left.  Then the transforms
of the line measures at the phases π + s₀ ∓ a differ by -κ. -/
theorem ML_kink (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] {q : ℝ} (hq : q ≠ 0) {s₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℂ} {κ : ℂ}
    (hg : DifferentiableAt ℝ g s₀)
    (h1 : ∀ s : ℝ, s₀ < s → s < s₀ + δ → SS q m ((π + (s - π*α) : ℝ) : Circ) - SS q m ((π + (s + π*α) : ℝ) : Circ) = -g s)
    (h2 : ∀ s : ℝ, s₀ - δ < s → s < s₀ → SS q m ((π + (s - π*α) : ℝ) : Circ) - SS q m ((π + (s + π*α) : ℝ) : Circ) =
      -(g s + 2 * κ * (Real.sinh (q * (s - s₀)) : ℂ))) :
    ML q m ((π + (s₀ - π*α) : ℝ) : Circ) - ML q m ((π + (s₀ + π*α) : ℝ) : Circ) = -κ := by
  have c : Continuous fun s : ℝ => SS q m ((π + (s - π*α) : ℝ) : Circ) - SS q m ((π + (s + π*α) : ℝ) : Circ) := by
    have h3 := (SS_real_cont q m (-(π*α))).sub (SS_real_cont q m (π*α))
    exact h3
  have h0 : SS q m ((π + (s₀ - π*α) : ℝ) : Circ) - SS q m ((π + (s₀ + π*α) : ℝ) : Circ) = -g s₀ := by
    have l1 := (c.tendsto s₀).mono_left (nhdsWithin_le_nhds (s := Ioi s₀))
    have l2 := (hg.continuousAt.tendsto.neg).mono_left (nhdsWithin_le_nhds (s := Ioi s₀))
    refine tendsto_nhds_unique l1 (l2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show s₀ < s₀ + δ by linarith)] with s hs using (h1 s hs.1 hs.2).symm
  have d1 : HasDerivAt (fun b : ℝ => g (s₀ + b)) (deriv g s₀) 0 := by
    have h3 := HasDerivAt.comp_const_add (f := g) (f' := deriv g s₀) s₀ 0 (by rw [add_zero]; exact hg.hasDerivAt)
    exact h3
  have d2 : HasDerivAt (fun b : ℝ => g (s₀ - b)) (-deriv g s₀) 0 := by
    have h3 := HasDerivAt.comp_const_sub (f := g) (f' := deriv g s₀) s₀ 0 (by rw [sub_zero]; exact hg.hasDerivAt)
    exact h3
  have d3 : HasDerivAt (fun b : ℝ => ((Real.sinh (q * (s₀ - b - s₀)) : ℝ) : ℂ)) (((-q : ℝ)) : ℂ) 0 := by
    have h3 : HasDerivAt (fun b : ℝ => q * (s₀ - b - s₀)) (-q) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).const_sub s₀).sub_const s₀).const_mul q
    have h4 := h3.sinh.ofReal_comp
    refine h4.congr_deriv ?_
    rw [sub_zero, sub_self, mul_zero, Real.cosh_zero, one_mul]
  have d4 := (((hasDerivAt_const (0:ℝ) (-(2 * g s₀))).add d2).add (d3.const_mul (2 * κ))).add d1
  have l1 := slope_right (G := fun b : ℝ => -(2 * g s₀) + g (s₀ - b) + 2 * κ * ((Real.sinh (q * (s₀ - b - s₀)) : ℝ) : ℂ) +
      g (s₀ + b)) d4 (by
    beta_reduce
    rw [sub_zero, sub_self, mul_zero, Real.sinh_zero, Complex.ofReal_zero, add_zero]; ring)
  have l2 := (SS_kink hq m ((π + (s₀ - π*α) : ℝ) : Circ)).sub (SS_kink hq m ((π + (s₀ + π*α) : ℝ) : Circ))
  have l3 := tendsto_nhds_unique l2 (l1.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hδ] with b hb
    have e1 := h1 (s₀ + b) (by linarith [hb.1]) (by linarith [hb.2])
    have e2 := h2 (s₀ - b) (by linarith [hb.2]) (by linarith [hb.1])
    rw [← AddCircle.coe_sub, ← AddCircle.coe_add, ← AddCircle.coe_sub, ← AddCircle.coe_add,
      show π + (s₀ - π*α) - b = π + (s₀ - b - π*α) by ring, show π + (s₀ - π*α) + b = π + (s₀ + b - π*α) by ring,
      show π + (s₀ + π*α) - b = π + (s₀ - b + π*α) by ring, show π + (s₀ + π*α) + b = π + (s₀ + b + π*α) by ring, ← sub_div]
    congr 1
    linear_combination -2 * h0 + e1 + e2))
  have hq' : (2 * q : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hq)
  refine mul_left_cancel₀ hq' ?_
  push_cast at l3
  linear_combination l3

theorem comb_differentiable (α : ℝ) (F : ℕ → ℂ) (q : ℝ) (r : ℕ) (s₀ : ℝ) : DifferentiableAt ℝ (fun s => comb α F q s r) s₀ := by
  have h : ∀ c : ℝ, DifferentiableAt ℝ (fun s : ℝ => ((Real.sinh (q * (s - c)) : ℝ) : ℂ)) s₀ := fun c =>
    ((((hasDerivAt_id s₀).sub_const c).const_mul q).sinh.ofReal_comp).differentiableAt
  exact (((h _).mul_const _).add ((h _).mul_const _)).sub ((h _).mul_const _)

/-- The transform of (5.29): the line measures at the phases π + πA_r ∓ a, for a row r with a successor. -/
theorem ML_jump [IsFiniteMeasure μ] (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ)
    (hD : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Plane.holes Λ T ρ τ) μ r) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) < Λ)
    {q : ℝ} (hq : q ≠ 0) :
    ML q (mC μ) ((π + (π * (row α r).A - π*α) : ℝ) : Circ) - ML q (mC μ) ((π + (π * (row α r).A + π*α) : ℝ) : Circ) =
      -(((row α r).σ : ℂ) * ft (ρ r) q) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hπ := Real.pi_pos
  have h3 : ((n+1+1:ℕ):ℕ∞) ≤ Λ := hL.succ_le h2
  have hc1 := mul_pos hπ (hL.c_pos (show 1 ≤ n+1 by omega) h2.le)
  have hc2 := mul_pos hπ (hL.c_pos (show 1 ≤ n+1+1 by omega) h3)
  have hA := congrArg (fun x : ℝ => π * x) (A_pred α (show 1 ≤ n+1 by omega))
  beta_reduce at hA
  rw [mul_add] at hA
  refine ML_kink (mC μ) hq (lt_min hc1 hc2) (g := fun s => comb α (hh (Plane.holes Λ T ρ τ) q) q s (n+1))
    (comb_differentiable _ _ _ _ _) (fun s a b => ?_) fun s a b => ?_
  · exact off_SS hL hD h2.le a (by rw [mul_add]; linarith [min_le_left (π * (row α (n+1)).c) (π * (row α (n+1+1)).c)]) hq
  · rw [off_SS hL hD h3 (by linarith [min_le_right (π * (row α (n+1)).c) (π * (row α (n+1+1)).c)]) (by rw [mul_add]; linarith) hq]
    have e1 := C.comb_eq hL q s n h2.le
    have e2 := C.comb_eq hL q s (n+1) h3
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ← e1] at e2
    change -comb α (Fh Λ T ρ τ q) q s (n+1+1) = -(comb α (Fh Λ T ρ τ q) q s (n+1) + _)
    rw [e2]
    push_cast; ring

/-- The transform of (5.30): the line measures at the phases π + πc_J ∓ a differ by -σ_J(ρ₊ - ρ₋). -/
theorem ML_jump_last [IsFiniteMeasure μ] (hJ : Complete α J) (C : Plane.Competitor α J T ρ τ)
    (hD : ∀ r : ℕ, 1 ≤ r → r ≤ J → DRow α (Plane.holes (J:ℕ∞) T ρ τ) μ r) {q : ℝ} (hq : q ≠ 0) :
    ML q (mC μ) ((π + (π * (row α J).c - π*α) : ℝ) : Circ) - ML q (mC μ) ((π + (π * (row α J).c + π*α) : ℝ) : Circ) =
      -(((row α J).σ : ℂ) * (ft (ρ J) q - ft τ q)) := by
  obtain ⟨n, hn⟩ : ∃ n, J = n + 1 := ⟨J - 1, by have := hJ.one_le; omega⟩
  have hL := hJ.isLen
  have hc := mul_pos Real.pi_pos (hL.c_pos hJ.one_le le_rfl)
  have hD' : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ (J:ℕ∞) → DRow α (Plane.holes (J:ℕ∞) T ρ τ) μ r := fun r a b => hD r a (by exact_mod_cast b)
  have hA := hJ.c_eq
  refine ML_kink (mC μ) hq hc (g := fun s => comb α (Fh J T ρ τ q) q s J) (comb_differentiable _ _ _ _ _)
    (fun s a b => ?_) fun s a b => ?_
  · have h1 := off_SS (r := n) hL hD' (by rw [hn]) (s := s) (by rw [← hn, ← hA]; exact a)
      (by rw [← hn, ← hA, mul_add]; exact b) hq
    rw [← hn] at h1
    exact h1
  · rw [last_SS hJ C hD hq (y := s) (by rw [abs_of_pos (by linarith)]; exact b.le)]
    change _ * XD α q (Fh J T ρ τ q) J = _
    rw [C.comb_last hJ, ← hA]
    push_cast; ring

/-- The line transforms of a measure invariant under conjugation agree at the phases θ and -θ. -/
theorem ML_neg [IsFiniteMeasure μ] (hμ : μ.map reflCyl = μ) {q : ℝ} (hq : q ≠ 0) (θ : Circ) :
    ML q (mC μ) (-θ) = ML q (mC μ) θ := by
  have h1 := SS_kink hq (mC μ) (-θ)
  have h2 := tendsto_nhds_unique (h1.congr fun b => by
    rw [show -θ - (b:Circ) = -(θ + (b:Circ)) by abel, show -θ + (b:Circ) = -(θ - (b:Circ)) by abel, SS_neg (mC_refl hμ),
      SS_neg (mC_refl hμ), SS_neg (mC_refl hμ), sub_right_comm]) (SS_kink hq (mC μ) θ)
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (by exact_mod_cast hq)) h2

/-- The characteristic function of f dx for an integrable density f ≥ 0. -/
theorem charFun_densF {f : ℝ → ℝ} (hf : Integrable f) (h0 : ∀ᵐ x, 0 ≤ f x) (q : ℝ) : charFun (dens f) q = ft f q := by
  rw [charFun_apply_real]
  unfold dens ft
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (h0.mono fun x hx => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal hx, Complex.real_smul, mul_comm]

theorem lineM_of_ML [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Integrable f) (h0 : ∀ᵐ x, 0 ≤ f x) {θ : Circ}
    (h : ∀ q : ℝ, q ≠ 0 → ML q (mC μ) θ = ft f q) : lineM (mC μ) θ = dens f := by
  haveI : IsFiniteMeasure (dens f) := isFiniteMeasure_withDensity_ofReal hf.2
  refine Measure.ext_of_charFun
    (Continuous.ext_on (dense_compl_singleton (0:ℝ)) continuous_charFun continuous_charFun fun q hq => ?_)
  rw [charFun_lineM, charFun_densF hf h0, h q hq]

theorem lineM_of_ML_add [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Integrable f) (h0 : ∀ᵐ x, 0 ≤ f x) {θ θ' : Circ}
    (h : ∀ q : ℝ, q ≠ 0 → ML q (mC μ) θ = ML q (mC μ) θ' + ft f q) : lineM (mC μ) θ = lineM (mC μ) θ' + dens f := by
  haveI : IsFiniteMeasure (dens f) := isFiniteMeasure_withDensity_ofReal hf.2
  refine Measure.ext_of_charFun
    (Continuous.ext_on (dense_compl_singleton (0:ℝ)) continuous_charFun continuous_charFun fun q hq => ?_)
  have h1 : charFun (lineM (mC μ) θ' + dens f) q = charFun (lineM (mC μ) θ') q + charFun (dens f) q := by
    have h2 : ∀ (m : Measure ℝ) [IsFiniteMeasure m], Integrable (fun x : ℝ => Complex.exp (q * x * Complex.I)) m := fun m _ =>
      (integrable_const (1:ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun x => (norm_osc q x).le)
    simp only [charFun_apply_real]
    exact integral_add_measure (h2 _) (h2 _)
  rw [h1, charFun_lineM, charFun_lineM, charFun_densF hf h0, h q hq]

/-- **(5.29)**: if the potential of a finite measure on the cylinder invariant under conjugation satisfies (5.3) in all rows, then
for every row j with a successor the line measures satisfy μ_{t_u-a} - μ_{t_u+a} = ρ_j dx at the exit height t_u = π(1-σA) of the
strings of type j, and μ_{-t_u+a} - μ_{-t_u-a} = ρ_j dx at the entrance height -t_u. -/
theorem line_jump [IsFiniteMeasure μ] (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ)
    (hD : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Plane.holes Λ T ρ τ) μ r) (hμ : μ.map reflCyl = μ) {r : ℕ} (h1 : 1 ≤ r)
    (h2 : (r:ℕ∞) < Λ) :
    lineM (mC μ) ((π * (1 - (row α r).σ * (row α r).A) - π*α : ℝ) : Circ) =
      lineM (mC μ) ((π * (1 - (row α r).σ * (row α r).A) + π*α : ℝ) : Circ) + dens (ρ r) ∧
    lineM (mC μ) ((-(π * (1 - (row α r).σ * (row α r).A)) + π*α : ℝ) : Circ) =
      lineM (mC μ) ((-(π * (1 - (row α r).σ * (row α r).A)) - π*α : ℝ) : Circ) + dens (ρ r) := by
  have i1 := C.int_ρ r h1 h2.le
  have i2 := (C.ρ_mem r h1 h2.le).mono fun x hx => hx.1
  have key : ∀ q : ℝ, q ≠ 0 → ML q (mC μ) ((π * (1 - (row α r).σ * (row α r).A) - π*α : ℝ) : Circ) =
      ML q (mC μ) ((π * (1 - (row α r).σ * (row α r).A) + π*α : ℝ) : Circ) + ft (ρ r) q := fun q hq => by
    have h3 := ML_jump hL C hD h1 h2 hq
    rcases Plane.sg_cases α r with hσ | hσ <;> rw [hσ] at h3 ⊢
    · have e1 : ((π * (1 - 1 * (row α r).A) - π*α : ℝ) : Circ) = -((π + (π * (row α r).A + π*α) : ℝ) : Circ) := by
        rw [← AddCircle.coe_neg]; exact coe_eq 1 (by push_cast; ring)
      have e2 : ((π * (1 - 1 * (row α r).A) + π*α : ℝ) : Circ) = -((π + (π * (row α r).A - π*α) : ℝ) : Circ) := by
        rw [← AddCircle.coe_neg]; exact coe_eq 1 (by push_cast; ring)
      rw [e1, e2, ML_neg hμ hq, ML_neg hμ hq]
      push_cast at h3
      linear_combination -h3
    · rw [show π * (1 - (-1) * (row α r).A) - π*α = π + (π * (row α r).A - π*α) by ring,
        show π * (1 - (-1) * (row α r).A) + π*α = π + (π * (row α r).A + π*α) by ring]
      push_cast at h3
      linear_combination h3
  refine ⟨lineM_of_ML_add i1 i2 key, lineM_of_ML_add i1 i2 fun q hq => ?_⟩
  have h3 := key q hq
  rw [show -(π * (1 - (row α r).σ * (row α r).A)) + π*α = -(π * (1 - (row α r).σ * (row α r).A) - π*α) by ring,
    show -(π * (1 - (row α r).σ * (row α r).A)) - π*α = -(π * (1 - (row α r).σ * (row α r).A) + π*α) by ring,
    AddCircle.coe_neg, AddCircle.coe_neg, ML_neg hμ hq, ML_neg hμ hq]
  exact h3

/-- (5.29) for the equilibrium densities at (b,z), from (5.3) for the lengths D_j of all rows. -/
theorem jump_of_diff [IsFiniteMeasure μ] (hL : IsLen α Λ) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ →
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0)
    (hμ : μ.map reflCyl = μ) (h : Diff Λ α I μ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) < Λ) :
    lineM (mC μ) ((π * (1 - (row α r).σ * (row α r).A) - π*α : ℝ) : Circ) =
      lineM (mC μ) ((π * (1 - (row α r).σ * (row α r).A) + π*α : ℝ) : Circ) + dens (rhoE Λ α b z r) ∧
    lineM (mC μ) ((-(π * (1 - (row α r).σ * (row α r).A)) + π*α : ℝ) : Circ) =
      lineM (mC μ) ((-(π * (1 - (row α r).σ * (row α r).A)) - π*α : ℝ) : Circ) + dens (rhoE Λ α b z r) :=
  line_jump hL (eqComp hL b z) (fun _ h1 h2 => dRow hL (eq_reg hL b z) (eq_prim hL b z hI hI0 hId) h h1 h2) hμ h1 h2

/-- **(5.30)**: for α = p/s, under (5.3) in all rows and (5.27), the line measures at the two sides of the exit height
t_u = π(1-σ/s) of the terminal pair are μ_{t_u-a} = ρ₊ dx and μ_{t_u+a} = ρ₋ dx. -/
theorem line_terminal [IsFiniteMeasure μ] (hJ : Complete α J) (C : Plane.Competitor α J T ρ τ)
    (hr : Reg (J:ℕ∞) (Plane.holes (J:ℕ∞) T ρ τ)) (hD : ∀ r : ℕ, 1 ≤ r → r ≤ J → DRow α (Plane.holes (J:ℕ∞) T ρ τ) μ r)
    (hE : EdgeV α J T ρ τ μ) (hμ : μ.map reflCyl = μ) :
    lineM (mC μ) ((π * (1 - (row α J).σ * (row α J).c) - π*α : ℝ) : Circ) = dens (ρ J) ∧
    lineM (mC μ) ((π * (1 - (row α J).σ * (row α J).c) + π*α : ℝ) : Circ) = dens τ := by
  have key : ∀ q : ℝ, q ≠ 0 → ML q (mC μ) ((π * (1 - (row α J).σ * (row α J).c) - π*α : ℝ) : Circ) = ft (ρ J) q ∧
      ML q (mC μ) ((π * (1 - (row α J).σ * (row α J).c) + π*α : ℝ) : Circ) = ft τ q := fun q hq => by
    have h3 := ML_jump_last hJ C hD hq
    have h4 := ML_one hJ C hr hD hE hq
    rcases Plane.sg_cases α J with hσ | hσ
    · rw [ite_eq_left hσ] at h4
      rw [hσ] at h3 ⊢
      have e1 : ((π * (1 - 1 * (row α J).c) - π*α : ℝ) : Circ) = -((π + (π * (row α J).c + π*α) : ℝ) : Circ) := by
        rw [← AddCircle.coe_neg]; exact coe_eq 1 (by push_cast; ring)
      have e2 : ((π * (1 - 1 * (row α J).c) + π*α : ℝ) : Circ) = -((π + (π * (row α J).c - π*α) : ℝ) : Circ) := by
        rw [← AddCircle.coe_neg]; exact coe_eq 1 (by push_cast; ring)
      rw [e1, e2, ML_neg hμ hq, ML_neg hμ hq]
      push_cast at h3
      exact ⟨h4, by linear_combination h3 + h4⟩
    · rw [ite_eq_right (by rw [hσ]; norm_num)] at h4
      rw [hσ] at h3 ⊢
      rw [show π * (1 - (-1) * (row α J).c) - π*α = π + (π * (row α J).c - π*α) by ring,
        show π * (1 - (-1) * (row α J).c) + π*α = π + (π * (row α J).c + π*α) by ring]
      push_cast at h3
      exact ⟨by linear_combination h3 + h4, h4⟩
  exact ⟨lineM_of_ML (C.int_ρ J hJ.one_le le_rfl) ((C.ρ_mem J hJ.one_le le_rfl).mono fun x hx => hx.1) fun q hq => (key q hq).1,
    lineM_of_ML (C.int_τ J rfl) ((C.τ_mem J rfl).mono fun x hx => hx.1) fun q hq => (key q hq).2⟩

end XXZ.AnnalsGibbs.TBA.Ang

/-! ### The pairing in the proof of (5.24) -/

namespace XXZ.AnnalsGibbs.TBA.Plane
open BoundedContinuousFunction
variable {α : ℝ} {J : ℕ}

/-- The pairing of a variation with (4.22): (s_α*δh_1)(0) = ⟨T,δh⟩ - ⟨H,𝒦δh⟩ for every family δh of bounded continuous
functions. -/
theorem variation_pairing (h : Complete α J) (b z : ℝ) (dh : ℕ → ℝ →ᵇ ℝ) :
    conv (sP α) (dh 1) 0 = (∑ j ∈ Finset.range J, ∫ x, TE α b z (j+1) x * dh (j+1) x) -
      ∑ j ∈ Finset.range J, ∫ x, holes (J:ℕ∞) (TE α b z) (rhoE J α b z) (tauE J α b z) (j+1) x *
        KP α J (fun i y => dh i y) (j+1) x := by
  obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := h.one_le; omega⟩
  have h4 := (eqComp h.isLen b z).pair h.isLen dh t le_rfl
  rw [ite_eq_right (lt_irrefl _), sub_zero] at h4
  rw [conv_zero, ← h4, Finset.sum_sub_distrib]

/-- **The pairing in the proof of (5.24)**: the bounded solution of δ_*l = 𝒦δ_*h, δ_*h = qδ_*l + e_{J*}B_* satisfies
(s_α*δ_*h_1)(0) = ⟨T,δ_*h⟩ - ⟨H,𝒦δ_*h⟩ = ∫ T_{J*}B_*. -/
theorem terminal_pairing (h : Complete α J) (b z x₀ : ℝ) :
    ∃ dl dh : ℕ → ℝ →ᵇ ℝ,
      (∀ j, 1 ≤ j → j ≤ J → (∀ x, dl j x = KP α J (fun i y => dh i y) j x) ∧
        ∀ x, dh j x = qP α z j (lE α b z j x) * dl j x + if j = J then Bst α J b z x₀ x else 0) ∧
      (∀ dl' dh' : ℕ → ℝ →ᵇ ℝ, (∀ j, 1 ≤ j → j ≤ J → (∀ x, dl' j x = KP α J (fun i y => dh' i y) j x) ∧
        ∀ x, dh' j x = qP α z j (lE α b z j x) * dl' j x + if j = J then Bst α J b z x₀ x else 0) →
        ∀ j, 1 ≤ j → j ≤ J → dl' j = dl j ∧ dh' j = dh j) ∧
      conv (sP α) (dh 1) 0 = (∑ j ∈ Finset.range J, ∫ x, TE α b z (j+1) x * dh (j+1) x) -
        ∑ j ∈ Finset.range J, ∫ x, holes (J:ℕ∞) (TE α b z) (rhoE J α b z) (tauE J α b z) (j+1) x *
          KP α J (fun i y => dh i y) (j+1) x ∧
      (∑ j ∈ Finset.range J, ∫ x, TE α b z (j+1) x * dh (j+1) x) -
        ∑ j ∈ Finset.range J, ∫ x, holes (J:ℕ∞) (TE α b z) (rhoE J α b z) (tauE J α b z) (j+1) x *
          KP α J (fun i y => dh i y) (j+1) x = ∫ x, TE α b z J x * Bst α J b z x₀ x := by
  obtain ⟨dl, dh, h1, h2, h3, -⟩ := terminal_response h b z x₀
  exact ⟨dl, dh, h1, h2, variation_pairing h b z dh, by rw [← variation_pairing h b z dh, h3]⟩

#print axioms Seg.cycle_ZW
#print axioms Seg.cycle_p
#print axioms Seg.cycle_small
#print axioms Ang.last_cycle
#print axioms Ang.cycRate_pos
#print axioms Ang.cyc_small
#print axioms Ang.cyc_exp
#print axioms Ang.cyc_one
#print axioms Ang.edge_second
#print axioms Ang.edge_diff
#print axioms Ang.ML_kink
#print axioms Ang.line_jump
#print axioms Ang.jump_of_diff
#print axioms Ang.line_terminal
#print axioms variation_pairing
#print axioms terminal_pairing
end XXZ.AnnalsGibbs.TBA.Plane
end
