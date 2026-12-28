import AnnalsGibbs.ClaudeTBAGapC24
import AnnalsGibbs.ClaudeTBAGapC22
import AnnalsGibbs.ClaudeTBAXiP

/-!
Exceptional segments on one orbit at an irrational angle (09_segments.tex:150-163).

The edges at the point x + i(π+s) are H_l = log|sinh((x + i(π+s+2la))/2)|, a = πα.  For irrational α, 0 < α ≤ 1/2, and generic s

* the edges 0, …, B extend on each side to an edge closer to π than the whole block, which gives a finite strict segment
  (`outer`, `block`);
* at every strict segment inside it the interior maximum lies after u_r or v_r steps (`max_hT`); if in addition to (3.15) the
  exponents of a_L and a_R are negative in every row (`Pos`: Lemma 5.1 for the limits, proved in `XiP.gap_ae`), the quantities
  ξ, a_L, a_R of (5.4) are at most e^{-√N}/14 for large N (`est_at`, `ests_at`);
* hence for large N at most one of the segments of length D starting at the edges 0, …, n-1 is strict and exceptional, that is
  |Z - 1| + |W - 1| > e^{-√N} (`count_at`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg

variable {α x s : ℝ} {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {e q : ℕ → ℕ → ℂ}

/-! ### The edges and their distances from π -/

/-- H_l = log|sinh((x + i(π+s+2la))/2)|, a = πα. -/
def hT (α x s : ℝ) (l : ℕ) : ℝ := Th x (s + 2 * l * (π*α))

/-- Of two edges the one closer to π has the larger value. -/
theorem Th_lt (hx : x ≠ 0) (s s' : ℝ) : Th x s < Th x s' ↔ dpi (π + s') < dpi (π + s) := by
  have hc : 1 < Real.cosh x := Real.one_lt_cosh.2 hx
  have hp : ∀ s : ℝ, 0 < (Real.cosh x + Real.cos s) / 2 := fun s => by linarith [Real.neg_one_le_cos s]
  unfold Th
  rw [div_lt_div_iff_of_pos_right two_pos, Real.log_lt_log_iff (hp _) (hp _), div_lt_div_iff_of_pos_right two_pos,
    add_lt_add_iff_left, ← cos_lt_iff, add_comm π s', add_comm π s, Real.cos_add_pi, Real.cos_add_pi, neg_lt_neg_iff]

/-- The offset of the left edge of a segment of length D_r and the angle of its midpoint. -/
theorem mid_iff (α : ℝ) (r : ℕ) (t y : ℝ) :
    (∃ n : ℤ, t = y + (row α r).σ * π * (row α r).d + n * (2*π)) ↔
      ∃ n : ℤ, π + t + ((row α r).u + (row α r).v : ℕ) * (π*α) = phD α r + y + 2 * π * n := by
  obtain ⟨m, hm⟩ := phD_int α r
  have hd : phD α r = π * (1 - (row α r).σ * (row α r).d) - ((row α r).u + (row α r).v) * (π * α) := rfl
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n + 1 - m, ?_⟩
    push_cast
    linear_combination h + hd - 2 * hm
  · rintro ⟨n, h⟩
    refine ⟨n + m - 1, ?_⟩
    push_cast at h ⊢
    linear_combination h - hd + 2 * hm

/-- A segment of length at least two is strict exactly if its length is D_r for a row r and its midpoint lies in the strip
|y| < πc_r of (3.15). -/
theorem strict_hT (hL : IsLen α Λ) (hx : x ≠ 0) (s : ℝ) {i j : ℕ} (hij : i + 1 < j) :
    StrictSeg (hT α x s) i j ↔ ∃ r : ℕ, 1 ≤ r ∧ (r:ℕ∞) ≤ Λ ∧ j = i + ((row α r).u + (row α r).v) ∧
      ∃ y : ℝ, |y| < π * (row α r).c ∧ ∃ n : ℤ, s + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π) := by
  have h1 := strict_arcs hL (π + (s + 2 * i * (π*α))) (D := j - i) (by omega)
  have h2 : StrictSeg (hT α x s) i j ↔ ∀ k : ℕ, 0 < k → k < j - i →
      dpi (π + (s + 2 * i * (π*α))) < dpi (π + (s + 2 * i * (π*α)) + 2 * k * (π*α)) ∧
      dpi (π + (s + 2 * i * (π*α)) + 2 * (j - i : ℕ) * (π*α)) < dpi (π + (s + 2 * i * (π*α)) + 2 * k * (π*α)) := by
    have e1 : ∀ k : ℕ, π + (s + 2 * i * (π*α)) + 2 * k * (π*α) = π + (s + 2 * ((i+k : ℕ):ℝ) * (π*α)) := fun k => by
      push_cast; ring
    unfold StrictSeg hT
    simp only [Th_lt hx, e1]
    constructor
    · rintro ⟨-, h3⟩ k a b
      obtain ⟨c, d⟩ := h3 (i + k) (by omega) (by omega)
      rw [show i + (j - i) = j by omega]
      exact ⟨c, d⟩
    · intro h3
      refine ⟨by omega, fun l a b => ?_⟩
      obtain ⟨c, d⟩ := h3 (l - i) (by omega) (by omega)
      rw [show i + (j - i) = j by omega, show i + (l - i) = l by omega] at d
      rw [show i + (l - i) = l by omega] at c
      exact ⟨c, d⟩
  rw [h2, h1]
  refine exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨h3, y, hy, n, hn⟩
    refine ⟨by omega, y, hy, (mid_iff α r _ y).2 ⟨n, ?_⟩⟩
    rw [← h3]; exact hn
  · rintro ⟨h3, y, hy, h4⟩
    have h5 : j - i = (row α r).u + (row α r).v := by omega
    obtain ⟨n, hn⟩ := (mid_iff α r _ y).1 h4
    exact ⟨h5, y, hy, n, by rw [h5]; exact hn⟩

/-- **The interior maximum of a strict segment** (09_segments.tex:56-58,77): without ties it lies after u_r steps if σ_r y > 0 and
after v_r steps if σ_r y < 0.  The premise that no two edges are equally far from π holds only for irrational α. -/
theorem max_hT (hL : IsLen α Λ) (hx : x ≠ 0) (hinj : Function.Injective fun l : ℕ => dpi (π + (s + 2 * l * (π*α)))) {r i : ℕ}
    {y : ℝ} (h1 : 1 ≤ r) (hr : (r:ℕ∞) ≤ Λ) (hy : |y| < π * (row α r).c)
    (hs : ∃ n : ℤ, s + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π)) :
    (0 < (row α r).σ * y → MaxAt (hT α x s) i (i + (row α r).u) (i + ((row α r).u + (row α r).v))) ∧
    ((row α r).σ * y < 0 → MaxAt (hT α x s) i (i + (row α r).v) (i + ((row α r).u + (row α r).v))) := by
  have hπ := Real.pi_pos
  have hA := hL.adm h1 hr
  obtain ⟨n, hn⟩ := (mid_iff α r _ y).1 hs
  obtain ⟨-, -, a3, -, -⟩ := edge_dist hA h1 le_rfl
  obtain ⟨-, -, ⟨nu, hu⟩, ⟨nv, hv⟩⟩ := edge_signed hA h1 le_rfl
  have hu1 := u_pos α r h1
  have hv1 := v_pos α r
  have hd0 := (hA.inv r le_rfl).d_nonneg
  have hc0 := (hA.inv r le_rfl).c_pos
  have hM : |y| < π * ((row α r).d + 2 * (row α r).c) := by nlinarith
  obtain ⟨y1, y2⟩ := abs_lt.1 hM
  -- the distance of the edge i + k
  have ed : ∀ k : ℕ, k ≤ (row α r).u + (row α r).v →
      dpi (π + (s + 2 * ((i+k : ℕ):ℝ) * (π*α))) = dpi (edgeD α r ((row α r).u + (row α r).v - k) + y) := fun k hk => by
    rw [← dpi_shift (edgeD α r _ + y) n, ← edge_step α r hn hk]
    congr 1; push_cast; ring
  have lo : ∀ k : ℕ, 0 < k → k < (row α r).u + (row α r).v →
      π * ((row α r).d + 2 * (row α r).c) - |y| ≤ dpi (π + (s + 2 * ((i+k : ℕ):ℝ) * (π*α))) := fun k k1 k2 => by
    have h2 := dpi_add_le (edgeD α r ((row α r).u + (row α r).v - k) + y) (-y)
    rw [add_neg_cancel_right, abs_neg] at h2
    rw [ed k k2.le]
    linarith [a3 ((row α r).u + (row α r).v - k) (by omega) (by omega)]
  have fin : ∀ k : ℕ, 0 < k → k < (row α r).u + (row α r).v →
      dpi (π + (s + 2 * ((i+k : ℕ):ℝ) * (π*α))) ≤ π * ((row α r).d + 2 * (row α r).c) - |y| →
      MaxAt (hT α x s) i (i + k) (i + ((row α r).u + (row α r).v)) := fun k k1 k2 h2 => by
    refine ⟨by omega, by omega, fun l l1 l2 l3 => ?_⟩
    unfold hT
    rw [Th_lt hx]
    have h3 := lo (l - i) (by omega) (by omega)
    rw [show i + (l - i) = l by omega] at h3
    exact lt_of_le_of_ne (h2.trans h3) fun h4 => l3 (hinj h4).symm
  constructor <;> intro hσ
  · refine fin (row α r).u (by omega) (by omega) ?_
    rw [ed _ (by omega), show (row α r).u + (row α r).v - (row α r).u = (row α r).v by omega, hv]
    refine (dpi_le _ nv).trans (le_of_eq ?_)
    rcases Plane.sg_cases α r with h3 | h3 <;> rw [h3] at hσ ⊢
    · rw [abs_of_pos (show 0 < y by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_neg (show y < 0 by linarith), abs_of_nonneg (by linarith)]; ring
  · refine fin (row α r).v (by omega) (by omega) ?_
    rw [ed _ (by omega), show (row α r).u + (row α r).v - (row α r).v = (row α r).u by omega, hu]
    refine (dpi_le _ nu).trans (le_of_eq ?_)
    rcases Plane.sg_cases α r with h3 | h3 <;> rw [h3] at hσ ⊢
    · rw [abs_of_neg (show y < 0 by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_pos (show 0 < y by linarith), abs_of_nonpos (by linarith)]; ring

/-! ### Generic offsets -/

/-- s is not of the form nπ + la with integers n and l, a = πα. -/
def Gen (α s : ℝ) : Prop := ∀ n l : ℤ, s ≠ n * π + l * (π*α)

theorem ae_gen (α : ℝ) : ∀ᵐ s : ℝ, Gen α s := by
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun l => ?_
  exact Measure.ae_ne volume _

theorem Gen.shift (h : Gen α s) (m : ℤ) : Gen α (s + m * (2 * (π*α))) := fun n l hs =>
  h n (l - 2 * m) (by push_cast; linear_combination hs)

/-- No edge of a generic orbit lies at π. -/
theorem Gen.ne (h : Gen α s) (l : ℤ) : 0 < dpi (π + (s + 2 * l * (π*α))) := by
  refine lt_of_le_of_ne (dpi_nonneg _) fun h0 => ?_
  obtain ⟨n, hn⟩ := dpi_attained (π + (s + 2 * l * (π*α)))
  rw [← h0] at hn
  have h1 := abs_eq_zero.1 hn.symm
  exact h (2 * n) (-2 * l) (by push_cast; linear_combination h1)

/-- For irrational α no two edges of a generic orbit are equally far from π. -/
theorem Gen.inj (h : Gen α s) (hL : IsLen α ⊤) : Function.Injective fun l : ℤ => dpi (π + (s + 2 * l * (π*α))) := by
  intro l m hlm
  beta_reduce at hlm
  obtain ⟨n, hn⟩ := dpi_attained (π + (s + 2 * l * (π*α)))
  obtain ⟨n', hn'⟩ := dpi_attained (π + (s + 2 * m * (π*α)))
  rw [hn, hn', abs_eq_abs] at hlm
  rcases hlm with h1 | h1
  · by_contra hne
    refine sin_ne hL (sub_ne_zero.2 hne) ?_
    rw [show (((l - m : ℤ) : ℝ)) * (π*α) = ((n - n' : ℤ) : ℝ) * π by push_cast; linear_combination h1 / 2]
    exact Real.sin_int_mul_pi _
  · exact absurd (show s = ((n + n' : ℤ) : ℝ) * π + ((-(l + m) : ℤ) : ℝ) * (π*α) by push_cast; linear_combination h1 / 2) (h _ _)

/-! ### The strict outer segment -/

/-- **A strict segment around a block of edges** (09_segments.tex:155-157): at an irrational angle the edges a, …, b of an orbit
without an edge at π extend to edges I < a and J > b such that both ends are closer to π than every edge between them. -/
theorem outer (hL : IsLen α ⊤) (h0 : ∀ l : ℤ, 0 < dpi (π + (s + 2 * l * (π*α)))) {a b : ℤ} (hab : a ≤ b) :
    ∃ I J : ℤ, I < a ∧ b < J ∧ ∀ l : ℤ, I < l → l < J →
      dpi (π + (s + 2 * I * (π*α))) < dpi (π + (s + 2 * l * (π*α))) ∧
        dpi (π + (s + 2 * J * (π*α))) < dpi (π + (s + 2 * l * (π*α))) := by
  set g : ℤ → ℝ := fun l => dpi (π + (s + 2 * l * (π*α))) with hg
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.Icc a b) g ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩
  rw [Finset.mem_Icc] at hj
  obtain ⟨K, hK⟩ := closer_bounded hL (h0 j)
  obtain ⟨⟨r, r1, -, r2⟩, t, t1, -, t2⟩ := hK (π + (s + 2 * j * (π*α))) le_rfl
  have r3 : g (j + r) < g j := by
    rw [hg]; beta_reduce
    convert r2 using 2; push_cast; ring
  have t3 : g (j - t) < g j := by
    rw [hg]; beta_reduce
    convert t2 using 2; push_cast; ring
  have r4 : b < j + r := by
    by_contra h1
    exact absurd (hmin (j + r) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) (not_le.2 r3)
  have t4 : j - t < a := by
    by_contra h1
    exact absurd (hmin (j - t) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) (not_le.2 t3)
  obtain ⟨J, ⟨J1, J2⟩, J3⟩ := Int.exists_least_of_bdd (P := fun l => b < l ∧ g l < g j) ⟨b, fun l h => h.1.le⟩ ⟨_, r4, r3⟩
  obtain ⟨I, ⟨I1, I2⟩, I3⟩ := Int.exists_greatest_of_bdd (P := fun l => l < a ∧ g l < g j) ⟨a, fun l h => h.1.le⟩ ⟨_, t4, t3⟩
  refine ⟨I, J, I1, J1, fun l l1 l2 => ?_⟩
  have key : g j ≤ g l := by
    by_contra h1
    rw [not_le] at h1
    rcases lt_or_ge l a with h2 | h2
    · exact absurd (I3 l ⟨h2, h1⟩) (by omega)
    rcases lt_or_ge b l with h3 | h3
    · exact absurd (J3 l ⟨h3, h1⟩) (by omega)
    exact absurd (hmin l (Finset.mem_Icc.2 ⟨h2, h3⟩)) (not_le.2 h1)
  exact ⟨I2.trans_le key, J2.trans_le key⟩

/-- **A block of edges lies in a finite strict segment** (09_segments.tex:155-157): for irrational α and generic s, the edges
0, …, B at the offsets s + 2la are the edges M, …, M+B of the orbit that starts at s - 2Ma, and lie in a strict segment (I,J),
which is a smaller segment inside a strict segment (0,J'). -/
theorem block (hL : IsLen α ⊤) (hx : x ≠ 0) (hs : Gen α s) (B : ℕ) : ∃ M I J J' : ℕ, 0 < I ∧ I ≤ M ∧ M + B ≤ J ∧ J ≤ J' ∧
    StrictSeg (hT α x (s - 2 * M * (π*α))) 0 J' ∧ StrictSeg (hT α x (s - 2 * M * (π*α))) I J := by
  obtain ⟨I₁, J₁, a1, a2, a3⟩ := outer hL hs.ne (a := 0) (b := B) (by omega)
  obtain ⟨I₂, J₂, b1, b2, b3⟩ := outer hL hs.ne (a := I₁) (b := J₁) (by omega)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M:ℤ) = -I₂ := ⟨(-I₂).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨I, hI⟩ : ∃ I : ℕ, (I:ℤ) = I₁ - I₂ := ⟨(I₁ - I₂).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, (J:ℤ) = J₁ - I₂ := ⟨(J₁ - I₂).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨J', hJ'⟩ : ∃ J' : ℕ, (J':ℤ) = J₂ - I₂ := ⟨(J₂ - I₂).toNat, Int.toNat_of_nonneg (by omega)⟩
  have e1 : ∀ (l : ℕ) (l' : ℤ), (l:ℤ) = l' - I₂ → s - 2 * M * (π*α) + 2 * l * (π*α) = s + 2 * l' * (π*α) := fun l l' h => by
    have h1 : (l:ℝ) = l' - I₂ := by exact_mod_cast h
    have h2 : (M:ℝ) = -I₂ := by exact_mod_cast hM
    rw [h1, h2]; ring
  refine ⟨M, I, J, J', by omega, by omega, by omega, by omega, ⟨by omega, fun l l1 l2 => ?_⟩, ⟨by omega, fun l l1 l2 => ?_⟩⟩
  · unfold hT
    rw [Th_lt hx, Th_lt hx, e1 l (l + I₂) (by ring), e1 0 I₂ (by simp), e1 J' J₂ hJ']
    exact b3 (l + I₂) (by omega) (by omega)
  · unfold hT
    rw [Th_lt hx, Th_lt hx, e1 l (l + I₂) (by ring), e1 I I₁ hI, e1 J J₁ hJ]
    exact a3 (l + I₂) (by omega) (by omega)

/-! ### The estimates on a finite subdivision -/

/-- A quantity with a negative exponent is smaller than e^{-√N}/14 for large N. -/
theorem sma_sqrt (hN : Tendsto N atTop atTop) {a : ℕ → ℂ} {y : ℝ} (h : Seg.Sma N a y) :
    ∀ᶠ L in atTop, ‖a L‖ ≤ Real.exp (-√(N L)) / 14 := by
  rcases h with h | ⟨h, hy⟩
  · filter_upwards [h] with L hL
    rw [hL, norm_zero]; positivity
  have h14 : (0:ℝ) < 14 := by norm_num
  have hl : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
  have h1 : ∀ᶠ L in atTop, Seg.lg (N L) (a L) < y / 2 := h.2.eventually (gt_mem_nhds (by linarith))
  have h2 := Real.tendsto_sqrt_atTop.comp hN
  filter_upwards [h.1, h1, hN.eventually_gt_atTop 0, h2.eventually_ge_atTop 1,
    h2.eventually_ge_atTop ((1 + Real.log 14) / (-y/2))] with L b1 b2 b3 b4 b5
  rw [Function.comp_apply] at b4 b5
  unfold Seg.lg at b2
  rw [div_lt_iff₀ b3] at b2
  rw [div_le_iff₀ (by linarith)] at b5
  have b6 : √(N L) * √(N L) = N L := Real.mul_self_sqrt b3.le
  have b7 : √(N L) + Real.log 14 ≤ -(y / 2 * N L) := by
    have c1 := mul_le_mul_of_nonneg_right b5 (Real.sqrt_nonneg (N L))
    have c2 := mul_le_mul_of_nonneg_left b4 hl
    have c3 : √(N L) * (-y/2) * √(N L) = -(y / 2 * N L) := by linear_combination (-y/2) * b6
    nlinarith
  rw [le_div_iff₀ h14]
  calc ‖a L‖ * 14 = Real.exp (Real.log ‖a L‖ + Real.log 14) := by
        rw [Real.exp_add, Real.exp_log (norm_pos_iff.2 b1), Real.exp_log h14]
    _ ≤ Real.exp (-√(N L)) := Real.exp_le_exp.2 (by linarith)

/-- At a strict segment A_ij and B_ij do not vanish for large N. -/
theorem ne_at (hL : IsLen α Λ) (h : PtF α H Λ x s N e q) (hx : x ≠ 0) {i j : ℕ} (hs : StrictSeg (hT α x s) i j) :
    ∀ᶠ L in atTop, Fu (e L) (q L) i j ≠ 0 ∧ Fu (e L) (q L) (i+1) (j+1) ≠ 0 := by
  rcases (show i + 1 ≤ j from hs.1).eq_or_lt with h1 | h1
  · refine Eventually.of_forall fun L => ?_
    rw [← h1, Fu_succ (h.hq L), Fu_succ (h.hq L)]
    exact ⟨h.he L _, h.he L _⟩
  · obtain ⟨r, r1, r2, rfl, y, hy, n, hn⟩ := (strict_hT hL hx s h1).1 hs
    obtain ⟨⟨a, -⟩, ⟨b, -⟩⟩ := h.lF r r1 r2 i n y hy hn
    exact a.and b

/-- **The estimates at one strict segment**: let the limits (3.15) hold and let the exponents of a_L and a_R be negative in every
row (`Pos`, Lemma 5.1 for the limits).  Then for large N the quantities ξ, a_L, a_R at the interior maximum are at most
e^{-√N}/14.  The premise that no two edges are equally far from π holds only for irrational α. -/
theorem est_at (hL : IsLen α Λ) (h : PtF α H Λ x s N e q) (hP : ∀ R : ℕ, (R:ℕ∞) ≤ Λ → Pos α H (R+1) x s) (hx : x ≠ 0)
    (hinj : Function.Injective fun l : ℕ => dpi (π + (s + 2 * l * (π*α)))) {i j : ℕ} (hs : StrictSeg (hT α x s) i j)
    (hij : i + 1 < j) : ∃ k, MaxAt (hT α x s) i k j ∧
      ∀ᶠ L in atTop, Est (e L) (q L) (Real.exp (-√(N L)) / 14) i k j := by
  obtain ⟨r, r1, r2, r3, y, hy, n, hn⟩ := (strict_hT hL hx s hij).1 hs
  obtain ⟨cU, cV⟩ := Ptw.tc_row hL h (hP r r2) r1 (Nat.le_succ r) r2
  obtain ⟨y0, g1, g2⟩ := hP r r2 r r1 (Nat.lt_succ_self r) i n y hy hn
  obtain ⟨⟨s1, s2⟩, -, -⟩ := (Ptw.row_step hL h r1 r2 cU cV y0 hy hn).2 g1 g2
  obtain ⟨m1, m2⟩ := max_hT hL hx hinj r1 r2 hy ⟨n, hn⟩
  have fin : ∀ {k : ℕ} {g g' : ℝ}, MaxAt (hT α x s) i k j → Ptw.Small N e q i k j g g' →
      ∀ᶠ L in atTop, Est (e L) (q L) (Real.exp (-√(N L)) / 14) i k j := fun hk hS => by
    filter_upwards [ne_at hL h hx hs, ne_at hL h hx (hs.left hk), ne_at hL h hx (hs.right hk), sma_sqrt h.hN hS.xi,
      sma_sqrt h.hN hS.aL, sma_sqrt h.hN hS.aR] with L a1 a2 a3 a4 a5 a6
    exact ⟨a1.1, a1.2, a2.2, a3.1, a4, a5, a6⟩
  have hne : (row α r).σ * y ≠ 0 :=
    mul_ne_zero (by rcases Plane.sg_cases α r with h2 | h2 <;> rw [h2] <;> norm_num) y0
  subst r3
  rcases lt_or_gt_of_ne hne with h2 | h2
  · exact ⟨_, m2 h2, fin (m2 h2) (s2 h2)⟩
  · exact ⟨_, m1 h2, fin (m1 h2) (s1 h2)⟩

/-- **The estimates on the finite subdivision of an outer segment** (09_segments.tex:150-151), under the premises of `est_at`. -/
theorem ests_at (hL : IsLen α Λ) (h : PtF α H Λ x s N e q) (hP : ∀ R : ℕ, (R:ℕ∞) ≤ Λ → Pos α H (R+1) x s) (hx : x ≠ 0)
    (hinj : Function.Injective fun l : ℕ => dpi (π + (s + 2 * l * (π*α)))) (I J : ℕ) :
    ∀ᶠ L in atTop, Ests (hT α x s) (e L) (q L) (Real.exp (-√(N L)) / 14) I J := by
  have h1 : ∀ i ∈ Finset.range (J+1), ∀ j ∈ Finset.range (J+1), ∀ᶠ L in atTop, StrictSeg (hT α x s) i j → i + 1 < j →
      ∃ k, MaxAt (hT α x s) i k j ∧ Est (e L) (q L) (Real.exp (-√(N L)) / 14) i k j := fun i _ j _ => by
    by_cases h2 : StrictSeg (hT α x s) i j ∧ i + 1 < j
    · obtain ⟨k, hk, h3⟩ := est_at hL h hP hx hinj h2.1 h2.2
      exact h3.mono fun L hL _ _ => ⟨k, hk, hL⟩
    · exact Eventually.of_forall fun L a b => absurd ⟨a, b⟩ h2
  have h2 := (Filter.eventually_all_finset _).2 fun i hi => (Filter.eventually_all_finset _).2 (h1 i hi)
  filter_upwards [h2] with L hL i j _ hj hs hij
  have hij1 := hs.1
  exact hL i (Finset.mem_range.2 (by omega)) j (Finset.mem_range.2 (by omega)) hs hij

open Classical in
/-- **At most one exceptional segment of each length on the good event** (09_segments.tex:151-163): let α be irrational,
0 < α ≤ 1/2, and s generic, and at the orbits that start at s - 2Ma, M ≥ 0, let the limits (3.15) hold along a sequence of samples
and let the exponents of a_L and a_R be negative in every row (`Pos`, Lemma 5.1 for the limits).  Then for given n and D there is
M such that for large N at most one of the segments of length D that start at the edges 0, …, n-1 of the orbit of s, that is at
the edges M, …, M+n-1 of the orbit of s - 2Ma, is strict with |Z - 1| + |W - 1| > e^{-√N}. -/
theorem count_at (hL : IsLen α ⊤) (hx : x ≠ 0) (hs : Gen α s) {e q : ℕ → ℕ → ℕ → ℂ}
    (h : ∀ M : ℕ, PtF α H ⊤ x (s - 2 * M * (π*α)) N (e M) (q M)) (hP : ∀ M R : ℕ, Pos α H R x (s - 2 * M * (π*α))) (n D : ℕ) :
    ∃ M : ℕ, ∀ᶠ L in atTop, (Finset.filter (fun l => StrictSeg (hT α x (s - 2 * M * (π*α))) (M+l) (M+l+D) ∧
      Real.exp (-√(N L)) < dev (e M L) (q M L) (M+l) (M+l+D)) (Finset.range n)).card ≤ 1 := by
  obtain ⟨M, I, J, J', a1, a2, a3, a4, hO, hI⟩ := block hL hx hs (n+D)
  refine ⟨M, ?_⟩
  have hs' : Gen α (s - 2 * M * (π*α)) := by
    have := hs.shift (-(M:ℤ))
    push_cast at this
    rwa [show s + -(M:ℝ) * (2 * (π*α)) = s - 2 * M * (π*α) by ring] at this
  have hinj : Function.Injective fun l : ℕ => dpi (π + (s - 2 * M * (π*α) + 2 * l * (π*α))) := fun l l' hll => by
    exact_mod_cast hs'.inj hL (a₁ := (l:ℤ)) (a₂ := (l':ℤ)) (by beta_reduce at hll ⊢; push_cast; exact hll)
  have h1 : ∀ᶠ L in atTop, Real.exp (-√(N L)) / 14 ≤ 1/32 := by
    have h2 : Tendsto (fun L => Real.exp (-√(N L)) / 14) atTop (𝓝 (0/14)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp (h M).hN))).div_const 14
    rw [zero_div] at h2
    exact (h2.eventually (gt_mem_nhds (show (0:ℝ) < 1/32 by norm_num))).mono fun L hL => hL.le
  filter_upwards [h1, ests_at hL (h M) (fun R _ => hP M (R+1)) hx hinj 0 J'] with L b1 b2
  have h3 := Ests.card_le_one ((h M).hq L) ((h M).he L) b1 b2 hO (Nat.zero_le I) a4 (fun h => by omega) hI a2
    (n := n) (D := D) (by omega) (δ := Real.exp (-√(N L))) (by linarith)
  convert h3

#print axioms max_hT
#print axioms outer
#print axioms block
#print axioms ests_at
#print axioms count_at

end XXZ.AnnalsGibbs.TBA.Ang
end
