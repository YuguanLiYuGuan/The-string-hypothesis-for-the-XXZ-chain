import AnnalsGibbs.ClaudeTBADet

/-!
(5.3) from (3.15) at rational angles α = p/s (Section 5.1, 09_segments.tex).  The table is finite and its last row J has d_J = 0,
c_J = A_J = 1/s and D_J = u_J + v_J = s.  A segment of s edges closes: Q_{i+s} = ±Q_i, so that Z = 1 + ς⁻¹C/h_0 and
W = 1 + ςC/h_s with C = F_{1s}, and [h_0] = [h_s] = Th(x,y).

The exponent of C is gaD_J(x,|y|).  If it exceeded Th(x,y) then [Z] and [W] would both be positive, but [ZW] = 0.  Hence
δ(t) = Th(x,t) - gaD_J(x,t) ≥ 0.  Now δ(πc_J) = 0 and δ'(πc_J) = -2πT_J(x) < 0 by the sum of the two equations (4.36), and δ is
analytic, so δ > 0 for almost every t and [Z] = 0, which is (5.3) for the length s.

If [Z] = 0 for a segment then [Z] = 0 for both of its children (`kids_ae`).  Descending from the row J this gives (5.3) for all rows
(`E_zero_rational`).  In the paper the propagation starts instead from a comparison at b = z = 0.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Seg

/-! ### A full period -/

theorem Fu_first {h Q : ℕ → ℂ} (hQ : ∀ l, Q l ≠ 0) {s : ℕ} (hs : 1 ≤ s) :
    Fu h Q 0 s * Q 1 = h 0 * Q s + Q 0 * Fu h Q 1 s := by
  unfold Fu
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < s)]
  have h0 := hQ 0
  have h1 := hQ 1
  unfold Yr
  rw [Nat.zero_add]
  field_simp

theorem Fu_last {h Q : ℕ → ℂ} (hQ : ∀ l, Q l ≠ 0) {s : ℕ} (hs : 1 ≤ s) :
    Fu h Q 1 (s+1) * Q s = h s * Q 1 + Q (s+1) * Fu h Q 1 s := by
  unfold Fu
  rw [Finset.sum_Ico_succ_top hs]
  have h0 := hQ s
  have h1 := hQ (s+1)
  unfold Yr
  field_simp
  ring

/-- Let Q_s = ςQ_0, Q_{s+1} = ςQ_1 with |ς| = 1 and [h_0] = [h_s] = H, [A] = H + I, [B] = H - I for A = F_{0s}, B = F_{1,s+1}.
If [F_{1s}] = G then G ≤ H, and if G < H then [Z_{0s}] = 0. -/
theorem full_period {N κ : ℕ → ℝ} (hN : Tendsto N atTop atTop) {h Q : ℕ → ℕ → ℂ} (hh : ∀ L l, h L l ≠ 0) (hQ : ∀ L l, Q L l ≠ 0)
    {s : ℕ} (hs : 1 ≤ s) {ς : ℕ → ℂ} (hς : ∀ L, ‖ς L‖ = 1) (e0 : ∀ L, Q L s = ς L * Q L 0) (e1 : ∀ L, Q L (s+1) = ς L * Q L 1)
    {H G I : ℝ} (E0 : Lm N (fun L => h L 0) H) (Es : Lm N (fun L => h L s) H)
    (A : Lm N (fun L => Fu (h L) (Q L) 0 s) (H + I)) (B : Lm N (fun L => Fu (h L) (Q L) 1 (s+1)) (H - I))
    (C : Lm N (fun L => Fu (h L) (Q L) 1 s) G) :
    G ≤ H ∧ (G < H → ∀ v v' : ℝ, Tendsto (fun L => lg (N L) (Q L 1) - κ L) atTop (𝓝 v) →
      Tendsto (fun L => lg (N L) (Q L s) - κ L) atTop (𝓝 v') → I - (v' - v) = 0) := by
  have hς0 : ∀ L, ς L ≠ 0 := fun L h => by have := hς L; rw [h, norm_zero] at this; exact zero_ne_one this
  have lς : Lm N ς 0 := ⟨Eventually.of_forall hς0, by simp only [lg, hς, Real.log_one, zero_div]; exact tendsto_const_nhds⟩
  have idZ : ∀ L, Fu (h L) (Q L) 0 s * Q L 1 / (h L 0 * Q L s) = 1 + Fu (h L) (Q L) 1 s / (h L 0 * ς L) := fun L => by
    rw [Fu_first (hQ L) hs, e0 L]
    have h1 := hQ L 0
    have h2 := hh L 0
    have h3 := hς0 L
    field_simp
  have idW : ∀ L, Fu (h L) (Q L) 1 (s+1) * Q L s / (h L s * Q L 1) = 1 + Fu (h L) (Q L) 1 s * ς L / h L s := fun L => by
    rw [Fu_last (hQ L) hs, e1 L]
    have h1 := hQ L 1
    have h2 := hh L s
    field_simp
  have z1 : Lm N (fun L => Fu (h L) (Q L) 1 s / (h L 0 * ς L)) (G - H) := by
    have := C.div (E0.mul lς); rwa [add_zero] at this
  have w1 : Lm N (fun L => Fu (h L) (Q L) 1 s * ς L / h L s) (G - H) := by
    have := (C.mul lς).div Es; rwa [add_zero] at this
  refine ⟨?_, fun hG v v' l1 l2 => ?_⟩
  · by_contra hG
    rw [not_le] at hG
    have z2 := z1.one_add hN (by linarith)
    have w2 := w1.one_add hN (by linarith)
    have p1 := z2.mul w2
    have p2 : Lm N (fun L => (1 + Fu (h L) (Q L) 1 s / (h L 0 * ς L)) * (1 + Fu (h L) (Q L) 1 s * ς L / h L s)) 0 := by
      have h1 := (A.mul B).div (E0.mul Es)
      rw [show H + I + (H - I) - (H + H) = 0 by ring] at h1
      refine h1.congr (Eventually.of_forall fun L => ?_)
      beta_reduce
      rw [← idZ, ← idW]
      have h1 := hQ L 1
      have h2 := hQ L s
      have h3 := hh L 0
      have h4 := hh L s
      field_simp
    have := p1.uniq p2
    linarith
  · have z2 := lm_one_add hN (tendsto_zero hN z1.2 (by linarith))
    have z3 := lm_ratio A E0 (fun L => hQ L 1) (fun L => hQ L s) l1 l2
    exact z3.uniq (z2.congr (Eventually.of_forall fun L => (idZ L).symm))

end XXZ.AnnalsGibbs.TBA.Seg

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg

variable {α : ℝ} {J : ℕ} {H T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

theorem Th_abs (x s : ℝ) : Th x |s| = Th x s := by
  rcases abs_choice s with e | e <;> rw [e]
  exact Th_even x s

/-! ### The last row at one point -/

/-- At the segment (0,s), s = D_J, the exponent of C is at most Th(x,y).  If it is smaller then [Z] = 0. -/
theorem last_point (hJ : Complete α J) {V : ℝ → ℝ} {x y : ℝ} {N κ : ℕ → ℝ} {e q : ℕ → ℕ → ℂ} (h : PtL α H J V x y N κ e q)
    {ς : ℕ → ℂ} (hς : ∀ L, ‖ς L‖ = 1 ∧ q L ((row α J).u + (row α J).v) = ς L * q L 0 ∧
      q L ((row α J).u + (row α J).v + 1) = ς L * q L 1) (hP : Pos α H (J+1) x y)
    (hV : ∀ (s : ℝ) (m : ℤ), V (s + m * (2*π)) = V s) (hy0 : y ≠ 0) (hy : |y| < π * (row α J).c) :
    gaD α H J x |y| ≤ Th x |y| ∧ (gaD α H J x |y| < Th x |y| → ED α H V J x y = 0) := by
  have hd := hJ.d_last
  obtain ⟨-, p, hp, -, -⟩ := hJ.rational
  have hs1 : 1 ≤ (row α J).u + (row α J).v := by have := (hJ.inv J le_rfl).v_pos; omega
  have hs0 : (((row α J).u + (row α J).v : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : (row α J).u + (row α J).v ≠ 0)
  have hp' : (((row α J).u + (row α J).v : ℕ) : ℝ) * α = p := by rw [mul_comm]; exact (eq_div_iff hs0).1 hp
  have cC := (gaps_small hJ.isLen h.toPtF hJ.one_le le_rfl hP hy0 hy (by rw [hd]; ring)).2
  have tD := (Ptw.ty_D h.toPtF hJ.one_le le_rfl).ab 0 0 y hy (by rw [hd]; push_cast; ring)
  simp only [Nat.zero_add, hd, mul_zero, add_zero, sub_zero] at tD
  have E0 : Lm N (fun L => e L 0) (Th x y) := ⟨Eventually.of_forall fun L => h.he L 0, by simpa using h.le 0⟩
  have Es : Lm N (fun L => e L ((row α J).u + (row α J).v)) (Th x y) := by
    refine ⟨Eventually.of_forall fun L => h.he L _, ?_⟩
    have h1 := h.le ((row α J).u + (row α J).v)
    rwa [show y + 2 * (((row α J).u + (row α J).v : ℕ) : ℝ) * (π*α) = y + p * (2*π) by linear_combination 2 * π * hp', Th_per] at h1
  obtain ⟨g1, g2⟩ := full_period (κ := κ) h.hN h.he h.hq hs1 (fun L => (hς L).1) (fun L => (hς L).2.1) (fun L => (hς L).2.2)
    E0 Es tD.1 tD.2 cC
  rw [Th_abs]
  refine ⟨g1, fun hG => ?_⟩
  have h1 := h.lq 1
  have h2 := h.lq ((row α J).u + (row α J).v)
  rw [show y + (2 * (((row α J).u + (row α J).v : ℕ) : ℝ) - 1) * (π*α) = y - π*α + p * (2*π) by linear_combination 2 * π * hp', hV] at h2
  have h3 := g2 hG _ _ h1 h2
  unfold ED
  rw [hd, mul_zero, sub_zero, add_zero]
  rw [show y + (2 * ((1:ℕ):ℝ) - 1) * (π*α) = y + π*α by push_cast; ring] at h3
  exact h3

/-! ### The sign of Th - γ -/

/-- The sum of the two equations (4.36) at the point x: 2K_{c_J} - σ(X_U - X_V) = 2T_J. -/
theorem ae_last (hJ : Complete α J) (C : Plane.Competitor α J T ρ τ) (hr : Reg J (Plane.holes J T ρ τ)) : ∀ᵐ x : ℝ,
    2 * KK (row α J).c x - (row α J).σ * ((mulC (XUh α (Plane.holes J T ρ τ) J) 0 x).re -
      (mulC (XVh α (Plane.holes J T ρ τ) J) 0 x).re) = 2 * T J x := by
  have hπ := Real.pi_pos
  have hL := hJ.isLen
  obtain ⟨hc, -, hA, hA1⟩ := row_data hL hJ.one_le le_rfl
  have hc1 : (row α J).c < 1 := by rw [hJ.d_last] at hA; linarith
  have hc' : |(row α J).c| < 1 := by rwa [abs_of_pos hc]
  have hA0 : (0:ℝ) ≤ π * (row α J).A := by rw [hA, hJ.d_last]; positivity
  obtain ⟨dU, dV⟩ := decUV hL hr J hJ.one_le le_rfl
  have b0 : |(0:ℝ)| ≤ π * (row α J).c := by rw [abs_zero]; positivity
  have b1 : |(0:ℝ)| ≤ π * (row α J).A := by rwa [abs_zero]
  have iK := int_KK hc hc1
  have hσ : ((row α J).σ : ℂ) * (row α J).σ = 1 := by exact_mod_cast sg_sq α J
  obtain ⟨g, hg, e⟩ := ci_T hL C hr hJ.one_le le_rfl
  obtain ⟨hi, hx⟩ := fext_comb (G := ft (T J)) iK (dec_int dU b0) (dec_int dV b1) (dec_int dU b0)
    1 (-((row α J).σ / 2)) ((row α J).σ / 2) 0 fun κ => by
      obtain ⟨j1, j2⟩ := C.jump_terminal hJ rfl κ
      change _ + _ - XUh α (Plane.holes J T ρ τ) J κ = _ at j1
      change _ - _ + XVh α (Plane.holes J T ρ τ) J κ = _ at j2
      rw [zero_mul, Real.cosh_zero, ft_KK hc']
      push_cast at j1 j2 ⊢
      linear_combination (-(row α J).σ / 2 : ℂ) * (j1 + j2) + (Sh (row α J).c κ - ft (T J) κ) * hσ
  filter_upwards [inv_ae hg e hi] with x h
  have h4 := hx x
  rw [h, mulC_fext, mulC_fext, fext_ft (ci_KK hc'.le) iK, Complex.ofReal_re] at h4
  rw [h4]; ring

/-- Th(x,t) - γ(t) vanishes at t = πc_J with the derivative -2πT_J(x), and it is analytic.  So it cannot vanish on an interval. -/
theorem last_pos (hJ : Complete α J) (hr : Reg J H) {x : ℝ} (hx : x ≠ 0) (hT : 0 < T J x)
    (e : 2 * KK (row α J).c x - (row α J).σ * ((mulC (XUh α H J) 0 x).re - (mulC (XVh α H J) 0 x).re) = 2 * T J x)
    (hn : ∀ᵐ t : ℝ, t ∈ Ioo 0 (π * (row α J).c) → gaD α H J x t ≤ Th x t) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 (π * (row α J).c) → gaD α H J x t < Th x t := by
  have hπ := Real.pi_pos
  have hL := hJ.isLen
  obtain ⟨hc, -, hA, -⟩ := row_data hL hJ.one_le le_rfl
  have hcp := mul_pos hπ hc
  have hA' : (row α J).A = (row α J).c := by rw [hA, hJ.d_last, add_zero]
  obtain ⟨dU, dV⟩ := decUV hL hr J hJ.one_le le_rfl
  have hd : HasDerivAt (fun t => gaD α H J x t - Th x t) (2 * π * T J x) (π * (row α J).c) := by
    have a0 := Th_deriv (den_pos hx (π * (row α J).c))
    have a1 : HasDerivAt (fun t => Th x (π * ((row α J).A + (row α J).c) - t)) (-Th' x (π * (row α J).c)) (π * (row α J).c) :=
      HasDerivAt.comp_const_sub _ _ (by rw [hA', show π * ((row α J).c + (row α J).c) - π * (row α J).c = π * (row α J).c by ring]; exact a0)
    have a2 : HasDerivAt (fun t => JU α H J x (π * (row α J).c - t)) (-(π * (mulC (XUh α H J) 0 x).re)) (π * (row α J).c) :=
      HasDerivAt.comp_const_sub _ _ (by rw [sub_self]; exact Jf_deriv dU x (by rwa [abs_zero]))
    have a3 : HasDerivAt (fun t => JV α H J x (π * (row α J).A - t)) (-(π * (mulC (XVh α H J) 0 x).re)) (π * (row α J).c) :=
      HasDerivAt.comp_const_sub _ _ (by rw [hA', sub_self]; exact Jf_deriv dV x (by rw [abs_zero, hA']; exact hcp))
    refine ((a1.add ((a2.sub a3).const_mul (row α J).σ)).sub a0).congr_deriv ?_
    rw [Th'_KK]
    linear_combination π * e
  have h0 : gaD α H J x (π * (row α J).c) - Th x (π * (row α J).c) = 0 := by
    unfold gaD JU JV
    rw [hA', sub_self, Jf_zero, Jf_zero, show π * ((row α J).c + (row α J).c) - π * (row α J).c = π * (row α J).c by ring]
    ring
  have hana : AnalyticOnNhd ℝ (fun t => gaD α H J x t - Th x t) (Ioo 0 (π * (row α J).c)) := fun t ht =>
    (ana_gaD hL hr hx hJ.one_le le_rfl ht.1 (by linarith [ht.2])).sub (Th_ana (den_pos hx t))
  have h2 := null_zeros hana fun h => neg_edge hcp hd.hasDerivWithinAt (by positivity) h0
    (ae_of_all _ fun t ht => (h t ht).ge)
  filter_upwards [h2, hn] with t a b ht
  exact lt_of_le_of_ne (b ht) fun h => a ht (sub_eq_zero.2 h)

/-! ### Almost every point -/

section Last
local notation "ℋ" => Plane.holes (J:ℕ∞) T ρ τ
variable (hJ : Complete α J) (C : Plane.Competitor α J T ρ τ) (hr : Reg J (Plane.holes (J:ℕ∞) T ρ τ))
  (hT : ∀ r : ℕ, 1 ≤ r → r ≤ J → ∀ᵐ x, 0 < T r x) (hρ : ∀ r : ℕ, 1 ≤ r → r < J → ∀ᵐ x, 0 < ρ r x)
  {V : ℝ → ℝ → ℝ} (hVp : ∀ x s (m : ℤ), V x (s + m * (2*π)) = V x s)
  (h : ∀ᵐ p : ℝ × ℝ, ∃ (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ) (ς : ℕ → ℂ), PtL α (Plane.holes (J:ℕ∞) T ρ τ) J (V p.1) p.1 p.2 N κ e q ∧
    ∀ L, ‖ς L‖ = 1 ∧ q L ((row α J).u + (row α J).v) = ς L * q L 0 ∧ q L ((row α J).u + (row α J).v + 1) = ς L * q L 1)
include hJ C hr hT hρ hVp h

theorem ptL_of : ∀ᵐ p : ℝ × ℝ, ∃ (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ), PtL α ℋ J (V p.1) p.1 p.2 N κ e q :=
  h.mono fun _ ⟨N, κ, e, q, _, hp, _⟩ => ⟨N, κ, e, q, hp⟩

theorem Pos_all : ∀ᵐ p : ℝ × ℝ, Pos α ℋ (J+1) p.1 p.2 :=
  Pos_ae fun r h1 h2 => Gap_all hJ.isLen C hr (fun r h1 h2 => hT r h1 (by exact_mod_cast h2.le))
    (fun r h1 h2 => hρ r h1 (by exact_mod_cast h2)) (ptL_of hJ C hr hT hρ hVp h) r h1 (by exact_mod_cast Nat.lt_succ_iff.1 h2)

/-- (5.3) for the length s = D_J. -/
theorem ED_last : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c → ED α ℋ (V p.1) J p.1 p.2 = 0 := by
  have h0 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 → |p.2| < π * (row α J).c → gaD α ℋ J p.1 |p.2| ≤ Th p.1 |p.2| ∧
      (gaD α ℋ J p.1 |p.2| < Th p.1 |p.2| → ED α ℋ (V p.1) J p.1 p.2 = 0) := by
    filter_upwards [h, Pos_all hJ C hr hT hρ hVp h] with p a1 a2 hp0 hp
    obtain ⟨N, κ, e, q, ς, a3, a4⟩ := a1
    exact last_point hJ a3 a4 a2 (hVp p.1) hp0 hp
  have h1 : ∀ᵐ p : ℝ × ℝ, p.2 ∈ Ioo 0 (π * (row α J).c) → gaD α ℋ J p.1 p.2 ≤ Th p.1 p.2 := by
    filter_upwards [h0] with p hp hp2
    have := (hp hp2.1.ne' (by rw [abs_of_pos hp2.1]; exact hp2.2)).1
    rwa [abs_of_pos hp2.1] at this
  have h2 : ∀ᵐ p : ℝ × ℝ, p.2 ∈ Ioo 0 (π * (row α J).c) → gaD α ℋ J p.1 p.2 < Th p.1 p.2 := by
    rw [Measure.volume_eq_prod] at h1 ⊢
    have hx0 : ∀ᵐ x : ℝ, x ≠ 0 := Measure.ae_ne volume 0
    refine (Measure.ae_prod_iff_ae_ae ?_).2 ?_
    · have s1 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo 0 (π * (row α J).c)} := measurable_snd measurableSet_Ioo
      exact s1.imp (measurableSet_lt (gaD_meas J) Th_meas)
    · filter_upwards [Measure.ae_ae_of_ae_prod h1, ae_last hJ C hr, hT J hJ.one_le le_rfl, hx0] with x b1 b2 b3 b4
      exact last_pos hJ hr b4 b3 b2 b1
  filter_upwards [h0, ae_abs h2, ae_ne_zero] with p a1 a2 a3 hp
  exact (a1 a3 hp).2 (a2 ⟨abs_pos.2 a3, hp⟩)

/-- If [Z] = 0 at the length D_r then [Z] = 0 at its children. -/
theorem kids_zero {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ J) (hD : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → ED α ℋ (V p.1) r p.1 p.2 = 0) :
    (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → EU α ℋ (V p.1) r p.1 p.2 = 0) ∧
    ∀ᵐ p : ℝ × ℝ, π * (row α r).d < |p.2| → |p.2| < π * (row α r).A → EV α ℋ (V p.1) r p.1 p.2 = 0 := by
  have hL := hJ.isLen
  obtain ⟨hc, hd, hA, -⟩ := row_data hL h1 (by exact_mod_cast h2)
  have hA' : π * (row α r).A = π * (row α r).c + π * (row α r).d := by rw [hA, mul_add]
  have hdp := mul_nonneg Real.pi_pos.le hd
  have k := kids_ae hL C hr (fun r h1 h2 => hT r h1 (by exact_mod_cast h2.le))
    (fun r h1 h2 => hρ r h1 (by exact_mod_cast h2)) (ptL_of hJ C hr hT hρ hVp h) hVp h1 (by exact_mod_cast h2)
  have k' : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 → |p.2| < π * (row α r).c →
      (0 < (row α r).σ * p.2 → EU α ℋ (V p.1) r p.1 (p.2 - (row α r).σ * π * (row α r).c) = 0 ∧
        EV α ℋ (V p.1) r p.1 (p.2 - (row α r).σ * π * (row α r).A) = 0) ∧
      ((row α r).σ * p.2 < 0 → EV α ℋ (V p.1) r p.1 (p.2 + (row α r).σ * π * (row α r).A) = 0 ∧
        EU α ℋ (V p.1) r p.1 (p.2 + (row α r).σ * π * (row α r).c) = 0) := by
    filter_upwards [k, hD] with p a1 a2 hp0 hp
    obtain ⟨b1, b2⟩ := a1 hp0 hp
    have b3 := a2 hp
    exact ⟨fun h => ⟨(b1 h).1 b3.ge, (b1 h).2 b3.le⟩, fun h => ⟨(b2 h).1 b3.ge, (b2 h).2 b3.le⟩⟩
  have hσ := sg_cases α r
  constructor
  · filter_upwards [ae_sh ((row α r).σ * π * (row α r).c) k', ae_sh (-((row α r).σ * π * (row α r).c)) k', ae_ne_zero] with p a1 a2 a0 hp
    rw [abs_lt] at hp
    rcases lt_or_gt_of_ne a0 with g | g
    · rcases hσ with e | e
      · have h3 := ((a1 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).1 (by rw [e]; linarith)).1
        rwa [add_sub_cancel_right] at h3
      · have h3 := ((a2 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).2 (by rw [e]; linarith)).2
        rwa [neg_add_cancel_right] at h3
    · rcases hσ with e | e
      · have h3 := ((a2 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).2 (by rw [e]; linarith)).2
        rwa [neg_add_cancel_right] at h3
      · have h3 := ((a1 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).1 (by rw [e]; linarith)).1
        rwa [add_sub_cancel_right] at h3
  · filter_upwards [ae_sh ((row α r).σ * π * (row α r).A) k', ae_sh (-((row α r).σ * π * (row α r).A)) k', ae_ne_zero] with p a1 a2 a0 hp1 hp
    rcases lt_or_gt_of_ne a0 with g | g
    · rw [abs_of_neg g] at hp1 hp
      rcases hσ with e | e
      · have h3 := ((a1 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).1 (by rw [e]; linarith)).2
        rwa [add_sub_cancel_right] at h3
      · have h3 := ((a2 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).2 (by rw [e]; linarith)).1
        rwa [neg_add_cancel_right] at h3
    · rw [abs_of_pos g] at hp1 hp
      rcases hσ with e | e
      · have h3 := ((a2 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).2 (by rw [e]; linarith)).1
        rwa [neg_add_cancel_right] at h3
      · have h3 := ((a1 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).1 (by rw [e]; linarith)).2
        rwa [add_sub_cancel_right] at h3

/-- **(5.3) from (3.15) at rational angles.**  The limits [Z] vanish at the lengths D_r, u_r and v_r of every row. -/
theorem E_zero_rational : ∀ n r : ℕ, 1 ≤ r → r + n = J →
    (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → ED α ℋ (V p.1) r p.1 p.2 = 0) ∧
    (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → EU α ℋ (V p.1) r p.1 p.2 = 0) ∧
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).A → EV α ℋ (V p.1) r p.1 p.2 = 0 := by
  have hn : ∀ c : ℝ, ∀ᵐ p : ℝ × ℝ, |p.2| ≠ c := fun c => by
    filter_upwards [ae_sh (-c) ae_ne_zero, ae_sh c ae_ne_zero] with p a1 a2 h3
    rcases abs_choice p.2 with e | e <;> rw [e] at h3
    · exact a1 (by linarith)
    · exact a2 (by linarith)
  have close : ∀ r : ℕ, 1 ≤ r → r ≤ J → (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → ED α ℋ (V p.1) r p.1 p.2 = 0) →
      (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).d → EV α ℋ (V p.1) r p.1 p.2 = 0) →
      (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → ED α ℋ (V p.1) r p.1 p.2 = 0) ∧
      (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → EU α ℋ (V p.1) r p.1 p.2 = 0) ∧
      ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).A → EV α ℋ (V p.1) r p.1 p.2 = 0 := fun r h1 h2 hD hV => by
    obtain ⟨b1, b2⟩ := kids_zero hJ C hr hT hρ hVp h h1 h2 hD
    refine ⟨hD, b1, ?_⟩
    filter_upwards [b2, hV, hn (π * (row α r).d)] with p c1 c2 c3 hp
    rcases lt_or_gt_of_ne c3 with g | g
    · exact c2 g
    · exact c1 g hp
  intro n
  induction n with
  | zero =>
    intro r h1 h2
    obtain rfl : r = J := h2
    refine close r h1 le_rfl (ED_last hJ C hr hT hρ hVp h) (ae_of_all _ fun p hp => ?_)
    rw [hJ.d_last, mul_zero] at hp
    exact absurd hp (not_lt.2 (abs_nonneg _))
  | succ n ih =>
    intro r h1 h2
    obtain ⟨c1, c2, c3⟩ := ih (r+1) (by omega) (by omega)
    by_cases hs : (row α r).d < (row α r).c
    · have hx := fun V => nxt_sw (H := ℋ) (V := V) h1 hs
      obtain ⟨-, -, r3, r4, -⟩ := (hx fun _ => 0).1
      rw [r4] at c2; rw [r3] at c3
      refine close r h1 (by omega) ?_ ?_
      · filter_upwards [c3] with p g hp
        rw [← (hx (V p.1)).2.2.2.2.2]; exact g hp
      · filter_upwards [c2] with p g hp
        rw [← (hx (V p.1)).2.2.2.2.1]; exact g hp
    · have hx := fun V => nxt_not (H := ℋ) (V := V) h1 hs
      obtain ⟨-, -, r3, r4, -⟩ := (hx fun _ => 0).1
      rw [r4] at c2; rw [r3] at c3
      refine close r h1 (by omega) ?_ ?_
      · filter_upwards [c2] with p g hp
        rw [← (hx (V p.1)).2.2.2.2.1]; exact g hp
      · filter_upwards [c3] with p g hp
        rw [← (hx (V p.1)).2.2.2.2.2]; exact g hp

end Last

#print axioms full_period
#print axioms last_point
#print axioms ae_last
#print axioms last_pos
#print axioms ED_last
#print axioms E_zero_rational
end XXZ.AnnalsGibbs.TBA.Ang
end
