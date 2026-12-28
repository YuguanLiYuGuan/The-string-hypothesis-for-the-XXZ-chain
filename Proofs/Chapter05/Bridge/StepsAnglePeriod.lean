import Bridge.StepsChildren

/-!
Section 5.1 at a rational angle: Z and W for the strict segments of a period (09_segments.tex:143-148), for the finite chains
with Δ = cos πα, α = p/s ≤ 1/2.  The samples are those of `Bridge.StepsAngleSeg`, for all real b and both kinds of ends.  The
table of α has J rows, D_j = u_j + v_j, and s = D_J is the length of the period.

* `exists_start`: every orbit has an edge at distance less than π/s from π, at which the period starts.
* `est_rate`: the estimates of Lemma 5.1 at the interior maximum of a strict segment (`max_row`), at one point (x,s₀) with the
  limits (3.15), at irrational and at rational angles.
* `dev_point`: |Z - 1| + |W - 1| is exponentially small at every strict segment of the period.  For the whole period this is
  (eq:cycle), and it persists under subdivision by (5.4).
* `strict_plane`: the same for the chain, for the strict segments of all rows of the table.

A strict segment of length at least two has the length D_j of a row, and its midpoint is x + i(φ_D + y) with |y| < πc_j
(`Ang.strict_hT`); it lies in one of the periods that start at the edge closest to π (`Ang.strict_in_period`).  There is no
premise on the chain.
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

/-! ### The orbit of a point at α = p/s -/

section Orbit
variable {α x s : ℝ} {J : ℕ}

/-- **The period starts at the edge closest to π** (09_segments.tex:143): at α = p/s every generic height π + s₀ is reached after
M < s steps 2πα from a height at distance less than π/s from π. -/
theorem exists_start (hJ : Complete α J) (hs : Gen α s) : ∃ (M : ℕ) (n : ℤ), M < (row α J).u + (row α J).v ∧
    |s - 2 * M * (π*α) - n * (2*π)| < π * (row α J).c := by
  have hπ := Real.pi_pos
  obtain ⟨hc, p, hp, ⟨a, b, hab⟩, -⟩ := hJ.rational
  have hS : 1 ≤ (row α J).u + (row α J).v := (v_pos α J).trans (Nat.le_add_left _ _)
  generalize (row α J).u + (row α J).v = S at *
  have hS0 : (0:ℝ) < S := by exact_mod_cast hS
  have hS1 : (0:ℤ) < S := by exact_mod_cast hS
  have hpS : α * S = p := (eq_div_iff hS0.ne').1 hp
  have hab' : (a:ℝ) * p + b * S = 1 := by exact_mod_cast hab
  have hc' : (row α J).c = a * α + b := by
    rw [hc, eq_comm, eq_div_iff hS0.ne']; linear_combination (a:ℝ) * hpS + hab'
  obtain ⟨t, ht⟩ : ∃ t : ℤ, |s * S / (2*π) - t| ≤ 1/2 := ⟨_, abs_sub_round _⟩
  obtain ⟨M, k, hMS, hd⟩ : ∃ (M : ℕ) (k : ℤ), M < S ∧ (M:ℤ) + S * k = t * a := by
    have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (t*a) hS1.ne')
    have h3 := Int.emod_lt_of_pos (t*a) hS1
    exact ⟨((t*a) % S).toNat, (t*a) / S, by omega, by rw [h2]; exact Int.emod_add_mul_ediv _ _⟩
  have hd' : (M:ℝ) + S * k = t * a := by exact_mod_cast hd
  have e0 : ((M:ℝ) * α + (t * b + p * k)) * S = t := by
    linear_combination (α * S) * hd' + (t * a - S * k) * hpS + (t:ℝ) * hab'
  have e1 : s - 2 * M * (π*α) - ((t * b + p * k : ℤ) : ℝ) * (2*π) = (s * S / (2*π) - t) * (2 * (π * (row α J).c)) := by
    rw [hc]; push_cast; field_simp; linear_combination (-2 * π) * e0
  refine ⟨M, t * b + p * k, hMS, lt_of_le_of_ne ?_ fun h3 => ?_⟩
  · have h4 : 0 < π * (row α J).c := by rw [hc]; positivity
    rw [e1, abs_mul, abs_of_pos (by linarith : 0 < 2 * (π * (row α J).c))]
    nlinarith
  · rcases (abs_eq (by rw [hc]; positivity)).1 h3 with h4 | h4
    · exact hs (b + 2 * (t * b + p * k)) (a + 2 * M) (by push_cast at h4 ⊢; linear_combination h4 + π * hc')
    · exact hs (-b + 2 * (t * b + p * k)) (-a + 2 * M) (by push_cast at h4 ⊢; linear_combination h4 - π * hc')

end Orbit

/-! ### The estimates at one point -/

section Point
variable {α x s : ℝ} {J : ℕ} {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} {V : ℝ → ℝ} {N κ : ℕ → ℝ} {e q : ℕ → ℕ → ℂ}

/-- **Lemma 5.1 at one strict segment**: let the limits (3.15) hold at the generic point (x,s) and let the exponents of a_L and
a_R be negative in every row (`Pos`).  If ρ is at most the rate of the segment, then ξ, a_L, a_R at its interior maximum are at
most e^{-N(ρ-ε)} for large N. -/
theorem est_rate (hL : IsLen α Λ) (h : PtF α H Λ x s N e q) (hP : ∀ R : ℕ, (R:ℕ∞) ≤ Λ → Ang.Pos α H (R+1) x s) (hx : x ≠ 0)
    (hg : Gen α s) {r i : ℕ} (h1 : 1 ≤ r) (hr : (r:ℕ∞) ≤ Λ) {y : ℝ} (hy : |y| < π * (row α r).c) {n : ℤ}
    (hn : s + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π)) {ρ ε : ℝ} (hρ : ρ ≤ rate α H r (x, y)) (hε : 0 < ε) :
    ∃ k, MaxAt (hT α x s) i k (i + ((row α r).u + (row α r).v)) ∧
      ∀ᶠ L in atTop, Est (e L) (q L) (Real.exp (-(N L) * (ρ - ε))) i k (i + ((row α r).u + (row α r).v)) := by
  have hu1 := u_pos α r h1
  have hv1 := v_pos α r
  obtain ⟨cU, cV⟩ := Ptw.tc_row hL h (hP r hr) h1 (Nat.le_succ r) hr
  obtain ⟨y0, g1, g2⟩ := hP r hr r h1 (Nat.lt_succ_self r) i n y hy hn
  obtain ⟨⟨s1, s2⟩, -, -⟩ := (Ptw.row_step hL h h1 hr cU cV y0 hy hn).2 g1 g2
  have m1 := fun h2 => max_row hL hx hg h1 hr hy ⟨n, hn⟩ (.inl ⟨h2, rfl⟩)
  have m2 := fun h2 => max_row hL hx hg h1 hr hy ⟨n, hn⟩ (.inr ⟨h2, rfl⟩)
  obtain ⟨r1, r2⟩ := XiP.rate_le α H r (x, y)
  have hs : StrictSeg (hT α x s) i (i + ((row α r).u + (row α r).v)) :=
    (strict_hT hL hx s (by omega)).2 ⟨r, h1, hr, rfl, y, hy, n, hn⟩
  have fin : ∀ {k : ℕ} {g g' : ℝ}, MaxAt (hT α x s) i k (i + ((row α r).u + (row α r).v)) →
      Ptw.Small N e q i k (i + ((row α r).u + (row α r).v)) g g' → (k ≠ i + 1 → 0 < g ∧ ρ ≤ g) →
      (i + ((row α r).u + (row α r).v) ≠ k + 1 → 0 < g' ∧ ρ ≤ g') →
      ∀ᶠ L in atTop, Est (e L) (q L) (Real.exp (-(N L) * (ρ - ε))) i k (i + ((row α r).u + (row α r).v)) := by
    intro k g g' hk hS b1 b2
    have c2 : (∀ᶠ L in atTop, Seg.aL (e L) (q L) i k (i + ((row α r).u + (row α r).v)) = 0) ∨ ρ ≤ -(-g) := by
      by_cases e1 : k = i + 1
      · left; exact Eventually.of_forall fun L => by rw [e1]; unfold Seg.aL; rw [Fu_self, zero_mul, zero_div]
      · right; linarith [(b1 e1).2]
    have c3 : (∀ᶠ L in atTop, Seg.aR (e L) (q L) i k (i + ((row α r).u + (row α r).v)) = 0) ∨ ρ ≤ -(-g') := by
      by_cases e1 : i + ((row α r).u + (row α r).v) = k + 1
      · left; exact Eventually.of_forall fun L => by rw [e1]; unfold Seg.aR; rw [Fu_self, zero_mul, zero_div]
      · right; linarith [(b2 e1).2]
    have c1 : (∀ᶠ L in atTop, Seg.xi (e L) (q L) i k (i + ((row α r).u + (row α r).v)) = 0) ∨ ρ ≤ -(-(g + g')) := by
      by_cases e1 : k = i + 1
      · left; exact Eventually.of_forall fun L => by rw [e1]; unfold Seg.xi; rw [Fu_self, zero_mul, zero_div]
      by_cases e2 : i + ((row α r).u + (row α r).v) = k + 1
      · left; exact Eventually.of_forall fun L => by rw [e2]; unfold Seg.xi; rw [Fu_self, mul_zero, zero_div]
      right; linarith [(b1 e1).2, (b2 e2).1]
    filter_upwards [ne_at hL h hx hs, ne_at hL h hx (hs.left hk), ne_at hL h hx (hs.right hk),
      XiP.sma_lt h.hN hS.xi c1 hε, XiP.sma_lt h.hN hS.aL c2 hε, XiP.sma_lt h.hN hS.aR c3 hε] with L a1 a2 a3 a4 a5 a6
    exact ⟨a1.1, a1.2, a2.2, a3.1, a4.le, a5.le, a6.le⟩
  have hne : (row α r).σ * y ≠ 0 :=
    mul_ne_zero (by rcases Plane.sg_cases α r with h2 | h2 <;> rw [h2] <;> norm_num) y0
  rcases lt_or_gt_of_ne hne with h2 | h2
  · exact ⟨_, m2 h2, fin (m2 h2) (s2 h2) (fun h3 => ⟨g2 (by omega), hρ.trans (r2 (by omega))⟩)
      fun h3 => ⟨g1 (by omega), hρ.trans (r1 (by omega))⟩⟩
  · exact ⟨_, m1 h2, fin (m1 h2) (s1 h2) (fun h3 => ⟨g1 (by omega), hρ.trans (r1 (by omega))⟩)
      fun h3 => ⟨g2 (by omega), hρ.trans (r2 (by omega))⟩⟩

/-- **Z and W at every strict segment of a period** (09_segments.tex:143-148): at α = p/s let the limits (3.15) and (5.2) hold at
the point (x,s₀), let the period start there, |s₀| < π/s, and let the exponents of a_L and a_R be negative (`Pos`). If ρ > 0 is at
most the rate of the full period and the rates of all strict segments of the period, then |Z_ij - 1| + |W_ij - 1| < e^{-N(ρ-ε)}
for large N at every strict segment (i,j), 0 ≤ i < j ≤ s. -/
theorem dev_point (hJ : Complete α J) (hx : x ≠ 0) (hs : Gen α s) (h : PtL α H J V x s N κ e q) {ς : ℕ → ℂ}
    (hς : ∀ L, ‖ς L‖ = 1 ∧ q L ((row α J).u + (row α J).v) = ς L * q L 0 ∧
      q L ((row α J).u + (row α J).v + 1) = ς L * q L 1) (hP : Ang.Pos α H (J+1) x s) (h0 : |s| < π * (row α J).c) {ρ : ℝ}
    (hρ : 0 < ρ) (hc : ρ ≤ cycRate α H J (x, s)) (hr : ∀ r i : ℕ, 1 ≤ r → r ≤ J →
      i + ((row α r).u + (row α r).v) ≤ (row α J).u + (row α J).v → ∀ (n : ℤ) (y : ℝ), |y| < π * (row α r).c →
      s + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π) → ρ ≤ rate α H r (x, y))
    {i j : ℕ} (hij : StrictSeg (hT α x s) i j) (hj : j ≤ (row α J).u + (row α J).v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, dev (e L) (q L) i j < Real.exp (-(N L) * (ρ - ε)) := by
  have hL := hJ.isLen
  have hu1 := u_pos α J hJ.one_le
  have hv1 := v_pos α J
  have hP' : ∀ R : ℕ, (R:ℕ∞) ≤ (J:ℕ∞) → Ang.Pos α H (R+1) x s := fun R hR r h1 h2 =>
    hP r h1 (h2.trans_le (Nat.succ_le_succ (by exact_mod_cast hR)))
  obtain ⟨ε₁, e1, e2, e3⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ρ ∧ ε₁ < ε := by
    have h2 : 0 < min ρ ε := lt_min hρ hε
    exact ⟨min ρ ε / 2, by linarith, by linarith [min_le_left ρ ε], by linarith [min_le_right ρ ε]⟩
  have hO : StrictSeg (hT α x s) 0 ((row α J).u + (row α J).v) :=
    (strict_hT hL hx s (by omega)).2 ⟨J, hJ.one_le, le_rfl, by omega, s, h0, 0, by rw [hJ.d_last]; push_cast; ring⟩
  have hcyc := last_cycle hJ h hς hP (fun h2 => hs 0 0 (by simp [h2])) h0 (hρ.trans_le hc) e1
  have small : ∀ {c : ℝ}, 0 < c → ∀ᶠ L in atTop, Real.exp (-(N L) * c) ≤ 1/32 := fun {c} hc0 =>
    ((Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp h.hN).atBot_mul_const hc0)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/32 by norm_num))).mono fun L hL => hL.le
  have hE : ∀ᶠ L in atTop, Ests (hT α x s) (e L) (q L) (Real.exp (-(N L) * (ρ - ε₁))) 0 ((row α J).u + (row α J).v) := by
    have h1 : ∀ c ∈ Finset.range ((row α J).u + (row α J).v + 1) ×ˢ Finset.range ((row α J).u + (row α J).v + 1),
        ∀ᶠ L in atTop, StrictSeg (hT α x s) c.1 c.2 → c.1 + 1 < c.2 →
          ∃ k, MaxAt (hT α x s) c.1 k c.2 ∧ Est (e L) (q L) (Real.exp (-(N L) * (ρ - ε₁))) c.1 k c.2 := fun ⟨i, j⟩ hc => by
      by_cases h2 : StrictSeg (hT α x s) i j ∧ i + 1 < j
      · obtain ⟨r, r1, r2, rfl, y, hy, n, hn⟩ := (strict_hT hL hx s h2.2).1 h2.1
        have r4 := Finset.mem_range.1 (Finset.mem_product.1 hc).2
        obtain ⟨k, hk, h3⟩ := est_rate hL h.toPtF hP' hx hs r1 r2 hy hn (hr r i r1 (by exact_mod_cast r2) (by omega) n y hy hn) e1
        exact h3.mono fun L hL _ _ => ⟨k, hk, hL⟩
      · exact Eventually.of_forall fun L a b => absurd ⟨a, b⟩ h2
    filter_upwards [(Filter.eventually_all_finset _).2 h1] with L hL i j _ hj hs hij
    have hij1 := hs.1
    exact hL (i, j) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩) hs hij
  rcases (show i + 1 ≤ j from hij.1).eq_or_lt with h5 | h5
  · exact Eventually.of_forall fun L => by rw [← h5, dev_one (h.hq L) (h.he L)]; exact Real.exp_pos _
  filter_upwards [hcyc, hE, small (sub_pos.2 e2), small (sub_pos.2 e3), h.hN.eventually_ge_atTop 0] with L a1 a2 a3 a4 a5
  have b1 : dev (e L) (q L) 0 ((row α J).u + (row α J).v) < Real.exp (-(N L) * (ρ - ε₁)) :=
    a1.trans_le (Real.exp_le_exp.2 (by nlinarith))
  by_cases h6 : i = 0 ∧ j = (row α J).u + (row α J).v
  · rw [h6.1, h6.2]
    exact b1.trans_le (Real.exp_le_exp.2 (by nlinarith))
  obtain ⟨z1, z2⟩ := half_of_dev (b1.le.trans (a3.trans (by norm_num)))
  refine (Ests.none (h.hq L) (h.he L) a3 a2 le_rfl le_rfl hO z1 z2 hij (Nat.zero_le i) hj h6).trans_lt ?_
  have b2 : Real.exp (-(N L) * (ρ - ε₁)) = Real.exp (-(N L) * (ρ - ε)) * Real.exp (-(N L) * (ε - ε₁)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [b2]
  nlinarith [Real.exp_pos (-(N L) * (ρ - ε))]

end Point

/-! ### The rates on the translated strips -/

/-- The representative of t modulo 2π in [-π, π). -/
def red (t : ℝ) : ℝ := 2 * π * (Int.fract (t / (2*π) + 1/2) - 1/2)

theorem red_spec (t : ℝ) : t = red t + (⌊t / (2*π) + 1/2⌋ : ℝ) * (2*π) := by
  have hπ := Real.pi_pos.ne'
  unfold red Int.fract; field_simp; ring

theorem red_eq {t y : ℝ} {n : ℤ} (hy : |y| < π) (h : t = y + n * (2*π)) : red t = y := by
  have hπ := Real.pi_pos
  obtain ⟨y1, y2⟩ := abs_lt.1 hy
  have h1 : t / (2*π) + 1/2 = (y / (2*π) + 1/2) + n := by rw [h]; field_simp; ring
  have h2 : -(1/2) ≤ y / (2*π) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : y / (2*π) < 1/2 := by rw [div_lt_iff₀ (by positivity)]; linarith
  unfold red
  rw [h1, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]; field_simp; ring

theorem red_meas : Measurable red :=
  (((measurable_id.div_const (2*π)).add_const (1/2)).fract.sub_const (1/2)).const_mul (2*π)

/-- The value of f at (x,y), where y is the representative of the height y₀ + c modulo 2π, if |y| < w, and one otherwise. -/
def cut (f : ℝ × ℝ → ℝ) (w c : ℝ) (p : ℝ × ℝ) : ℝ := if |red (p.2 + c)| < w then f (p.1, red (p.2 + c)) else 1

theorem cut_meas {f : ℝ × ℝ → ℝ} (hf : Measurable f) (w c : ℝ) : Measurable (cut f w c) := by
  have h1 : Measurable fun p : ℝ × ℝ => red (p.2 + c) := red_meas.comp (by fun_prop)
  exact Measurable.ite (measurableSet_lt h1.abs measurable_const) (hf.comp (measurable_fst.prodMk h1)) measurable_const

theorem cut_pos {f : ℝ × ℝ → ℝ} {w : ℝ} (hf : ∀ᵐ p : ℝ × ℝ, |p.2| < w → 0 < f p) (c : ℝ) : ∀ᵐ p : ℝ × ℝ, 0 < cut f w c p := by
  filter_upwards [ae_all_iff.2 fun n : ℤ => ae_sh (c - n * (2*π)) hf] with p hp
  unfold cut
  split_ifs with h2
  · have h4 := hp ⌊(p.2 + c) / (2*π) + 1/2⌋
    rw [show p.2 + (c - (⌊(p.2 + c) / (2*π) + 1/2⌋ : ℝ) * (2*π)) = red (p.2 + c) by linarith [red_spec (p.2 + c)]] at h4
    exact h4 h2
  · exact one_pos

theorem cut_eq {f : ℝ × ℝ → ℝ} {w c y : ℝ} {p : ℝ × ℝ} {n : ℤ} (hw : w ≤ π) (hy : |y| < w) (h : p.2 + c = y + n * (2*π)) :
    cut f w c p = f (p.1, y) := by
  unfold cut; rw [red_eq (hy.trans_le hw) h]; exact ite_eq_left hy

/-- Finitely many measurable functions that are positive almost everywhere have a measurable lower bound with this property. -/
theorem exists_below {ι : Type*} (S : Finset ι) {f : ι → ℝ × ℝ → ℝ} (hf : ∀ c, Measurable (f c))
    (h0 : ∀ c ∈ S, ∀ᵐ p : ℝ × ℝ, 0 < f c p) :
    ∃ R : ℝ × ℝ → ℝ, Measurable R ∧ (∀ᵐ p : ℝ × ℝ, 0 < R p) ∧ ∀ c ∈ S, ∀ p, R p ≤ f c p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, measurable_const, ae_of_all _ fun _ => one_pos, fun c hc => absurd hc (Finset.notMem_empty c)⟩
  | insert a S _ ih =>
    obtain ⟨R, h1, h2, h3⟩ := ih fun c hc => h0 c (Finset.mem_insert_of_mem hc)
    refine ⟨fun p => min (f a p) (R p), (hf a).min h1, ?_, fun c hc p => ?_⟩
    · filter_upwards [h0 a (Finset.mem_insert_self a S), h2] with p a1 a2 using lt_min a1 a2
    · rcases Finset.mem_insert.1 hc with rfl | hc
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (h3 c hc p)

/-! ### The chain -/

section Chain
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}

set_option quotPrecheck false in
/-- The edge factors h_l of (eq:edge) at the length L. -/
local notation "𝐡[" L "]" => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L
set_option quotPrecheck false in
/-- The number rL. -/
local notation "𝐍[" L "]" => (((ends per a g).r * L : ℕ) : ℝ)

/-- **Z and W are exponentially close to one at every strict segment for α = p/s** (09_segments.tex:145-148).  The table of α has
J rows.  Let D = D_j, j ≤ J, and w = x + i(φ_D + y) - Dη with (x,y) in a compact subset K of the strip |y| < πc_j; up to
translations by 2η and periods these are the strict segments of length at least two, and those of length one have Z = W = 1.
For δ > 0 there is γ > 0 such that, with probability tending to one, |Z_{0D} - 1| + |W_{0D} - 1| < e^{-γrL} on K outside a set
of area less than δ. -/
theorem strict_plane (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
    (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) {J : ℕ} (hJ : Complete α J) {j : ℕ} (hj : 1 ≤ j) (hj2 : j ≤ J)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : ∀ p ∈ K, |p.2| < π * (row α j).c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ Tendsto (fun L => gibbs per (π*α) a g V b L {i | ENNReal.ofReal δ ≤
      volume {p ∈ K | Real.exp (-(γ * 𝐍[L])) ≤
        devP 𝐡[L] (Qplane (r L i)) (π*α) ((row α j).u + (row α j).v) (wP α j p)}}) atTop (𝓝 0) := by
  have hL := hJ.isLen
  have hI := data_plane h0 h1 b z
  have h3 := lim_plane hF hr h0 h1 hm hν hν' hn hz hI
  simp only [← hL.eq_len] at hI h3
  have i1 := fun j h2 h3 => (hI j h2 h3).harm
  have i2 := fun j h2 h3 => (hI j h2 h3).zero
  have i3 := fun j h2 h3 => (hI j h2 h3).normal
  have c1 := cycRate_ae (gibbs per (π*α) a g V b) hJ b z i1 i2 i3 (ends per a g) r (conj_plane hF hr) (num hn _ _) h3
  have hw : ∀ k : ℕ, k ≤ J → π * (row α k).c ≤ π := fun k k2 =>
    mul_le_of_le_one_right Real.pi_pos.le ((hJ.inv k k2).c_le.trans (hJ.inv k k2).A_le)
  have hu1 := u_pos α j hj
  have hv1 := v_pos α j
  generalize hc : (row α j).σ * π * (row α j).d = c
  -- a lower bound for the rates at all strict segments of the orbit
  obtain ⟨R, hR, hR0, hR1⟩ := exists_below
    (Finset.range (J+1) ×ˢ Finset.Icc (-(((row α J).u + (row α J).v : ℕ) : ℤ)) ((row α J).u + (row α J).v : ℕ))
    (f := fun k : ℕ × ℤ => if k.1 = 0 then cut (cycRate α (hE J α b z) J) (π * (row α J).c) (c + 2 * k.2 * (π*α)) else
      cut (rate α (hE J α b z) k.1) (π * (row α k.1).c) (c + 2 * k.2 * (π*α) - (row α k.1).σ * π * (row α k.1).d))
    (fun k => by split_ifs; exacts [cut_meas (cycRate_meas α _ J) _ _, cut_meas (XiP.rate_meas α _ _) _ _]) fun k hk => by
      split_ifs with h4
      · exact cut_pos c1 _
      · exact cut_pos (rate_pos (gibbs per (π*α) a g V b) hL b z i1 i2 i3 (ends per a g) r (conj_plane hF hr) (num hn _ _) h3
          (by omega) (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hk).1))) _
  have key : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ∫⁻ i, volume {p ∈ K | False ∨ Real.exp (-𝐍[L] * (R p - ε)) ≤
      devP 𝐡[L] (Qplane (r L i)) (π*α) ((row α j).u + (row α j).v) (wP α j p)} ∂gibbs per (π*α) a g V b L) atTop (𝓝 0) := by
    intro ε hε
    refine XiP.mean_zero _ hK.measure_lt_top.ne (fun L ω => measure_mono fun p hp => hp.1) fun δ hδ => ?_
    refine XiP.seq_core (gibbs per (π*α) a g V b) hL b z i1 i2 i3 (ends per a g) r (conj_plane hF hr) (num hn _ _) h3
      fun φ ω m₀ hm₀ _ _ _ _ _ h7 => ?_
    choose ς h9 h10 using fun k => Q_period hJ (r (φ k) (ω k))
    have a2 : ∀ᵐ p : ℝ × ℝ, Ang.Pos α (hE J α b z) (J+1) p.1 p.2 := Pos_ae fun k h2 h4 =>
      XiP.gap_ae (gibbs per (π*α) a g V b) hL b z i1 i2 i3 (ends per a g) r (conj_plane hF hr) (num hn _ _) h3 h2
        (by exact_mod_cast Nat.lt_succ_iff.1 h4)
    have a3 : ∀ᵐ p : ℝ × ℝ, Gen α p.2 := by
      rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae (ae_gen α)
    have a4 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
      rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
    have a5 := ae_all_iff.2 fun M : ℕ => ae_all_iff.2 fun n : ℤ =>
      ae_sh (c - 2 * M * (π*α) - n * (2*π)) (h7.and (a2.and a3))
    have h2 := XiP.vol_zero hK (S := fun k => {p ∈ K | False ∨ Real.exp (-𝐍[φ k] * (R p - ε)) ≤
        devP 𝐡[φ k] (Qplane (r (φ k) (ω k))) (π*α) ((row α j).u + (row α j).v) (wP α j p)})
      (fun k => hK.measurableSet.inter ((MeasurableSet.const False).union (measurableSet_le
        (Real.measurable_exp.comp ((hR.sub measurable_const).const_mul _))
        ((devP_meas (XiP.h_meas _ _ _) (XiP.Qplane_meas _) _ _).comp (XiP.wP_meas α j))))) (fun k p hp => hp.1) (by
        filter_upwards [a4, a5, ae_sh c a3, hR0] with p b1 b2 b3 b4 hpK
        obtain ⟨M, n, hM, h4⟩ := exists_start hJ b3
        obtain ⟨d1, d2, d3⟩ := b2 M n
        rw [show p.2 + c - 2 * M * (π*α) - n * (2*π) = p.2 + (c - 2 * M * (π*α) - n * (2*π)) by ring] at h4
        have hs : p.2 + (c - 2 * M * (π*α) - n * (2*π)) + 2 * M * (π*α) =
            p.2 + (row α j).σ * π * (row α j).d + ((-n : ℤ) : ℝ) * (2*π) := by rw [hc]; push_cast; ring
        have hst := (strict_hT hL b1 (p.2 + (c - 2 * M * (π*α) - n * (2*π))) (i := M) (j := M + ((row α j).u + (row α j).v))
          (by omega)).2 ⟨j, hj, by exact_mod_cast hj2, rfl, p.2, hKs p hpK, -n, hs⟩
        obtain ⟨l, l1, l2⟩ := strict_in_period hJ b1 h4 hst
        obtain rfl : l = 0 := by
          by_contra h5
          exact absurd (l1.trans_lt hM) (not_lt.2 (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h5)))
        have h5 := hR1 (0, -(M:ℤ)) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩) p
        beta_reduce at h5
        rw [ite_eq_left rfl, cut_eq (n := n) (hw J le_rfl) h4 (by push_cast; ring)] at h5
        filter_upwards [dev_point (ς := ς) hJ b1 d3 d1 (fun k => ⟨h9 k, h10 k _ 0, h10 k _ 1⟩) d2 h4 b4 h5
          (fun k i k1 k2 hi n' y hy hn' => by
            have h6 := hR1 (k, (i:ℤ) - M) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
              Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩) p
            beta_reduce at h6
            rwa [ite_eq_right (by omega), cut_eq (n := n' + n) (hw k k2) hy (by push_cast; linear_combination hn')] at h6)
          hst (by simpa using l2) hε] with k hk h6
        obtain ⟨m', hm'⟩ := wP_eq α j M (-n) (x := p.1) hs
        rw [dev_tr (Edge.edgeP (ends per a g) (π*α) (φ k)) M _ (d1.he k M), hm',
          devP_zper (Edge.edgeP (ends per a g) (π*α) (φ k)) (Qplane_per (r (φ k) (ω k)))] at hk
        exact absurd (h6.2.resolve_left id) (not_le.2 hk))
    obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds hδ)).exists
    exact ⟨k, fun h3 => absurd h3 (not_le.2 hk)⟩
  simpa only [false_or] using exp_of_rate hK hR (hR0.mono fun p hp _ => hp) (fun _ => Nat.cast_nonneg _) key hδ

end Chain

#print axioms dev_point
#print axioms strict_plane
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
