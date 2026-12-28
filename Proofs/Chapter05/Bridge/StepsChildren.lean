import Bridge.StepsAngleSeg

/-!
(5.4) at the strict segments of the finite chains with Δ = cos πα, 0 < α ≤ 1/2, along almost every sample sequence
(09_segments.tex:46-141).

For w = x + i(π+s) the edges are H_l = log|sinh((x + i(π+s+2lπα))/2)| = `hT α x s l`, and a segment i < j of length at least two
is strict if both end values exceed every interior value (`StrictSeg`).  F_ij = `Fu`, A_ij = F_ij, B_ij = F_{i+1,j+1},
C_ij = F_{i+1,j}, and ξ, a_L, a_R, Z_ij are the quantities of (5.4) for the split at the interior maximum.  [U] is the limit of
(rL)⁻¹ log|U|.

* `le_max`, `no_tie`, `max_row`: at a generic height a strict segment has exactly one interior maximum, for rational and
  irrational α.
* `lim_C_of`, `kids_zero`: the consequences of (5.4) for one sequence with exponentially small ξ, a_L, a_R.
* `ptF_ae`, `children_at`: the limits (3.15) at all edges of almost every vertical line, and (5.4) at one point.
* `children_plane`: the statements for the finite chains.  There is no premise on the chain.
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
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed)
open Gibbs.Bond (pressure)

/-! ### The interior maximum -/

section Max
variable {α x s : ℝ} {Λ : ℕ∞}

/-- The interior values of the segment of a row are at most the value after u_r steps if σ_r y > 0, and at most the value after
v_r steps if σ_r y < 0, for rational and irrational α. -/
theorem le_max (hL : IsLen α Λ) (hx : x ≠ 0) {r i : ℕ} {y : ℝ} (h1 : 1 ≤ r) (hr : (r:ℕ∞) ≤ Λ) (hy : |y| < π * (row α r).c)
    (hs : ∃ n : ℤ, s + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π)) {k : ℕ}
    (hk : (0 < (row α r).σ * y ∧ k = (row α r).u) ∨ ((row α r).σ * y < 0 ∧ k = (row α r).v)) {l : ℕ} (l1 : 0 < l)
    (l2 : l < (row α r).u + (row α r).v) : hT α x s (i + l) ≤ hT α x s (i + k) := by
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
  have ed : ∀ k : ℕ, k ≤ (row α r).u + (row α r).v →
      dpi (π + (s + 2 * ((i+k : ℕ):ℝ) * (π*α))) = dpi (edgeD α r ((row α r).u + (row α r).v - k) + y) := fun k hk => by
    rw [← dpi_shift (edgeD α r _ + y) n, ← edge_step α r hn hk]
    congr 1; push_cast; ring
  have lo : π * ((row α r).d + 2 * (row α r).c) - |y| ≤ dpi (π + (s + 2 * ((i+l : ℕ):ℝ) * (π*α))) := by
    have h2 := dpi_add_le (edgeD α r ((row α r).u + (row α r).v - l) + y) (-y)
    rw [add_neg_cancel_right, abs_neg] at h2
    rw [ed l l2.le]
    linarith [a3 ((row α r).u + (row α r).v - l) (by omega) (by omega)]
  unfold hT
  rw [← not_lt, Th_lt hx, not_lt]
  refine le_trans ?_ lo
  rcases hk with ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩
  · rw [ed _ (by omega), show (row α r).u + (row α r).v - (row α r).u = (row α r).v by omega, hv]
    refine (dpi_le _ nv).trans (le_of_eq ?_)
    rcases Plane.sg_cases α r with h3 | h3 <;> rw [h3] at hσ ⊢
    · rw [abs_of_pos (show 0 < y by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_neg (show y < 0 by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [ed _ (by omega), show (row α r).u + (row α r).v - (row α r).v = (row α r).u by omega, hu]
    refine (dpi_le _ nu).trans (le_of_eq ?_)
    rcases Plane.sg_cases α r with h3 | h3 <;> rw [h3] at hσ ⊢
    · rw [abs_of_neg (show y < 0 by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_pos (show 0 < y by linarith), abs_of_nonpos (by linarith)]; ring

/-- At a generic height the interior values of a strict segment are different: a tie is a repetition after a period, and then the
left end would be repeated in the interior. -/
theorem no_tie (hx : x ≠ 0) (hg : Gen α s) {i j l k : ℕ} (hs : StrictSeg (hT α x s) i j) (l1 : i < l) (l2 : l < k) (k2 : k < j) :
    hT α x s l ≠ hT α x s k := by
  intro h
  have h1 : dpi (π + (s + 2 * l * (π*α))) = dpi (π + (s + 2 * k * (π*α))) :=
    le_antisymm (not_lt.1 fun h2 => ((Th_lt hx _ _).2 h2).ne h) (not_lt.1 fun h2 => ((Th_lt hx _ _).2 h2).ne h.symm)
  obtain ⟨n, hn⟩ := dpi_attained (π + (s + 2 * l * (π*α)))
  obtain ⟨n', hn'⟩ := dpi_attained (π + (s + 2 * k * (π*α)))
  rw [hn, hn', abs_eq_abs] at h1
  rcases h1 with h1 | h1
  · refine absurd (hs.2 (i + (k - l)) (by omega) (by omega)).1 (not_lt.2 (le_of_eq ?_))
    unfold hT
    rw [← Th_per x (s + 2 * i * (π*α)) (n' - n)]
    congr 1
    rw [Nat.cast_add, Nat.cast_sub l2.le]
    push_cast
    linear_combination h1
  · exact hg (n + n') (-(l + k)) (by push_cast; linear_combination h1 / 2)

/-- **The interior maximum of a strict segment** (09_segments.tex:56-58, 77) at a generic height, for rational and irrational α:
it lies after u_r steps if σ_r y > 0 and after v_r steps if σ_r y < 0. -/
theorem max_row (hL : IsLen α Λ) (hx : x ≠ 0) (hg : Gen α s) {r i : ℕ} {y : ℝ} (h1 : 1 ≤ r) (hr : (r:ℕ∞) ≤ Λ)
    (hy : |y| < π * (row α r).c) (hs : ∃ n : ℤ, s + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π)) {k : ℕ}
    (hk : (0 < (row α r).σ * y ∧ k = (row α r).u) ∨ ((row α r).σ * y < 0 ∧ k = (row α r).v)) :
    MaxAt (hT α x s) i (i + k) (i + ((row α r).u + (row α r).v)) := by
  have hu1 := u_pos α r h1
  have hv1 := v_pos α r
  have k1 : 0 < k ∧ k < (row α r).u + (row α r).v := by rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  have hst : StrictSeg (hT α x s) i (i + ((row α r).u + (row α r).v)) :=
    (strict_hT hL hx s (by omega)).2 ⟨r, h1, hr, rfl, y, hy, hs⟩
  refine ⟨by omega, by omega, fun l l1 l2 l3 => lt_of_le_of_ne ?_ ?_⟩
  · have h2 := le_max hL hx h1 hr hy hs hk (l := l - i) (by omega) (by omega)
    rwa [show i + (l - i) = l by omega] at h2
  · rcases lt_or_gt_of_ne l3 with h | h
    · exact no_tie hx hg hst l1 h (by omega)
    · exact (no_tie hx hg hst (by omega) h l2).symm
end Max

/-! ### (5.4) for one sequence -/

section One
variable {N : ℕ → ℝ} {e q : ℕ → ℕ → ℂ} (hN : Tendsto N atTop atTop) (he : ∀ L l, e L l ≠ 0) (hq : ∀ L l, q L l ≠ 0) {i k j : ℕ}
  {g₁ g₂ : ℝ}

theorem Small_comp (hS : Ptw.Small N e q i k j g₁ g₂) {χ : ℕ → ℕ} (hχ : Tendsto χ atTop atTop) :
    Ptw.Small (N ∘ χ) (e ∘ χ) (q ∘ χ) i k j g₁ g₂ :=
  have h : ∀ {a : ℕ → ℂ} {y : ℝ}, Sma N a y → Sma (N ∘ χ) (a ∘ χ) y := fun h =>
    h.imp (fun h => hχ.eventually h) fun h => ⟨⟨hχ.eventually h.1.1, h.1.2.comp hχ⟩, h.2⟩
  ⟨h hS.xi, h hS.aL, h hS.aR⟩

variable (hik : i < k) (hkj : k < j) (hS : Ptw.Small N e q i k j g₁ g₂)
include hN he hq hik hkj hS

/-- [C_ij] = [B_ik] + [A_kj] - H_k if ξ, a_L, a_R are exponentially small. -/
theorem lim_C_of {A B H : ℝ} (hB : Lm N (fun L => Fu (e L) (q L) (i+1) (k+1)) B) (hA : Lm N (fun L => Fu (e L) (q L) k j) A)
    (hH : Tendsto (fun L => lg (N L) (e L k)) atTop (𝓝 H)) : Lm N (fun L => Fu (e L) (q L) (i+1) j) (B + A - H) := by
  have h1 : Tendsto (fun L => -xi (e L) (q L) i k j) atTop (𝓝 0) := by
    have h3 := (hS.xi.zero hN).neg
    rwa [neg_zero] at h3
  have h2 := ((hB.mul hA).mul (lm_one_add hN h1)).div (⟨Eventually.of_forall fun L => he L k, hH⟩ : Lm N (fun L => e L k) H)
  rw [add_zero] at h2
  refine h2.congr ?_
  filter_upwards [hB.1, hA.1] with L b a
  rw [← sub_eq_add_neg, ← (children (hq L) (he L) hik hkj b a).1, mul_div_cancel_left₀ _ (he L k)]

/-- [Z_ij] ≥ 0 implies [Z_ik] = 0, and [Z_ij] ≤ 0 implies [Z_kj] = 0, if ξ, a_L, a_R are exponentially small and [p_ij] = 0. -/
theorem kids_zero {E E' : ℝ} (hB : ∀ᶠ L in atTop, Fu (e L) (q L) (i+1) (k+1) ≠ 0) (hA : ∀ᶠ L in atTop, Fu (e L) (q L) k j ≠ 0)
    (hp : Lm N (fun L => Seg.p (e L) (q L) i j) 0) (hE : Lm N (fun L => Zl (e L) (q L) i j) E) :
    (Lm N (fun L => Zl (e L) (q L) i k) E' → 0 ≤ E → E' = 0) ∧ (Lm N (fun L => Zl (e L) (q L) k j) E' → E ≤ 0 → E' = 0) := by
  have h1 : Tendsto (fun L => -xi (e L) (q L) i k j) atTop (𝓝 0) := by
    have h3 := (hS.xi.zero hN).neg
    rwa [neg_zero] at h3
  have ids := (hB.and hA).mono fun L h => children (hq L) (he L) hik hkj h.1 h.2
  refine ⟨fun h0 hE0 => child_zero hN hS.aL hE h0 ?_ hE0, fun h0 hE0 => ?_⟩
  · filter_upwards [ids, hE.1] with L g z
    exact g.2.2.2.2.1 fun h => z (by unfold Zl; rw [h, zero_mul, zero_div])
  · have hW : Lm N (fun L => Wr (e L) (q L) i j) (0 - E) := (hp.div hE).congr <| hE.1.mono fun L z => by
      rw [← Z_mul_W (hq L), mul_div_cancel_left₀ _ z]
    have hp2 : Lm N (fun L => Seg.p (e L) (q L) k j) 0 := by
      have h2 := (lm_one_add hN (hS.aR.zero hN)).div (lm_one_add hN h1)
      rw [sub_zero] at h2
      refine h2.congr ?_
      filter_upwards [ids, (lm_one_add hN h1).1] with L g z
      rw [← sub_eq_add_neg] at z ⊢
      rw [g.2.2.2.1, mul_div_cancel_right₀ _ z]
    have hW2 : Lm N (fun L => Wr (e L) (q L) k j) (0 - E') := (hp2.div h0).congr <| h0.1.mono fun L z => by
      rw [← Z_mul_W (hq L), mul_div_cancel_left₀ _ z]
    have h2 := child_zero hN hS.aR hW hW2 (by
      filter_upwards [ids, hW.1] with L g z
      exact g.2.2.2.2.2 fun h => z (by unfold Wr; rw [h, zero_mul, zero_div])) (by linarith)
    linarith
end One

/-! ### One point -/

/-- (5.4) at all strict segments of one generic vertical line at which the limits (3.15) hold and the exponents of a_L and a_R are
negative (`Pos`): the statement of `children_plane` for one sequence. -/
theorem children_at {α x s : ℝ} {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {e q : ℕ → ℕ → ℂ} (hL : IsLen α Λ)
    (h : PtF α H Λ x s N e q) (hP : ∀ R : ℕ, (R:ℕ∞) ≤ Λ → Ang.Pos α H (R+1) x s) (hx : x ≠ 0) (hg : Gen α s) {i j : ℕ}
    (hij : i + 1 < j) (hs : StrictSeg (hT α x s) i j) :
    ∃ k, MaxAt (hT α x s) i k j ∧ ∃ g₁ g₂ A B : ℝ,
      Sma N (fun L => aL (e L) (q L) i k j) (-g₁) ∧ Sma N (fun L => aR (e L) (q L) i k j) (-g₂) ∧
      Sma N (fun L => xi (e L) (q L) i k j) (-(g₁ + g₂)) ∧
      Lm N (fun L => Fu (e L) (q L) (i+1) (k+1)) B ∧ Lm N (fun L => Fu (e L) (q L) k j) A ∧
      Lm N (fun L => Fu (e L) (q L) (i+1) j) (B + A - hT α x s k) ∧
      ∀ χ : ℕ → ℕ, StrictMono χ → ∀ E E' : ℝ, Lm (N ∘ χ) (fun L => Zl (e (χ L)) (q (χ L)) i j) E →
        (Lm (N ∘ χ) (fun L => Zl (e (χ L)) (q (χ L)) i k) E' → 0 ≤ E → E' = 0) ∧
        (Lm (N ∘ χ) (fun L => Zl (e (χ L)) (q (χ L)) k j) E' → E ≤ 0 → E' = 0) := by
  obtain ⟨r, r1, r2, rfl, y, hy, n, hn⟩ := (strict_hT hL hx s hij).1 hs
  obtain ⟨cU, cV⟩ := Ptw.tc_row hL h (hP r r2) r1 (Nat.le_succ r) r2
  obtain ⟨y0, g1, g2⟩ := hP r r2 r r1 (Nat.lt_succ_self r) i n y hy hn
  obtain ⟨⟨s1, s2⟩, -, -⟩ := (Ptw.row_step hL h r1 r2 cU cV y0 hy hn).2 g1 g2
  obtain ⟨tU, tV⟩ := Ptw.ty_row hL h r1 r2
  have hd : (row α r).d = (row α r).A - (row α r).c := rfl
  have hcA : π * (row α r).c ≤ π * (row α r).A :=
    mul_le_mul_of_nonneg_left ((hL.adm r1 r2).inv r le_rfl).c_le Real.pi_pos.le
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  -- [p_ij] = 0
  have hp : Lm N (fun L => Seg.p (e L) (q L) i (i + ((row α r).u + (row α r).v))) 0 := by
    have tD := Ptw.ty_D h r1 r2
    obtain ⟨a, b⟩ := tD.ab i n y hy hn
    obtain ⟨n', hn'⟩ := tD.right hn
    have li : Lm N (fun L => e L i) _ := ⟨Eventually.of_forall fun L => h.he L _, Ptw.edge h hn⟩
    have lj : Lm N (fun L => e L (i + ((row α r).u + (row α r).v))) _ := ⟨Eventually.of_forall fun L => h.he L _, Ptw.edge h hn'⟩
    have h1 := (a.mul b).div (li.mul lj)
    rwa [show ∀ X Y J : ℝ, X + J + (Y - J) - (X + Y) = 0 from fun X Y J => by ring] at h1
  obtain ⟨k, g₁, g₂, A, B, hk, hS, hB, hA⟩ : ∃ (k : ℕ) (g₁ g₂ A B : ℝ), MaxAt (hT α x s) i k (i + ((row α r).u + (row α r).v)) ∧
      Ptw.Small N e q i k (i + ((row α r).u + (row α r).v)) g₁ g₂ ∧ Lm N (fun L => Fu (e L) (q L) (i+1) (k+1)) B ∧
      Lm N (fun L => Fu (e L) (q L) k (i + ((row α r).u + (row α r).v))) A := by
    have hne : (row α r).σ * y ≠ 0 :=
      mul_ne_zero (by rcases Plane.sg_cases α r with h2 | h2 <;> rw [h2] <;> norm_num) y0
    rcases lt_or_gt_of_ne hne with h2 | h2
    · have b : |y + (row α r).σ * π * (row α r).A| < π * (row α r).A ∧
          |y + (row α r).σ * π * (row α r).c| < π * (row α r).c := by
        rcases Plane.sg_cases α r with h3 | h3 <;> rw [h3] at h2 ⊢ <;> constructor <;> rw [abs_lt] <;> constructor <;> linarith
      have h3 : s + 2 * i * (π*α) = (y + (row α r).σ * π * (row α r).A) + -((row α r).σ * π * (row α r).c) + n * (2*π) := by
        rw [hn, hd]; ring
      obtain ⟨n', h4⟩ := tV.right h3
      have h5 := (tV.ab i n _ b.1 h3).2
      have h6 := (tU.ab (i + (row α r).v) n' (y + (row α r).σ * π * (row α r).c) b.2 (by rw [h4]; ring)).1
      rw [Nat.add_assoc, Nat.add_comm (row α r).v (row α r).u] at h6
      exact ⟨_, _, _, _, _, max_row hL hx hg r1 r2 hy ⟨n, hn⟩ (Or.inr ⟨h2, rfl⟩), s2 h2, h5, h6⟩
    · have b : |y - (row α r).σ * π * (row α r).c| < π * (row α r).c ∧
          |y - (row α r).σ * π * (row α r).A| < π * (row α r).A := by
        rcases Plane.sg_cases α r with h3 | h3 <;> rw [h3] at h2 ⊢ <;> constructor <;> rw [abs_lt] <;> constructor <;> linarith
      have h3 : s + 2 * i * (π*α) = (y - (row α r).σ * π * (row α r).c) + (row α r).σ * π * (row α r).A + n * (2*π) := by
        rw [hn, hd]; ring
      obtain ⟨n', h4⟩ := tU.right h3
      have h5 := (tU.ab i n _ b.1 h3).2
      have h6 := (tV.ab (i + (row α r).u) n' (y - (row α r).σ * π * (row α r).A) b.2 (by rw [h4]; ring)).1
      rw [Nat.add_assoc] at h6
      exact ⟨_, _, _, _, _, max_row hL hx hg r1 r2 hy ⟨n, hn⟩ (Or.inl ⟨h2, rfl⟩), s1 h2, h5, h6⟩
  exact ⟨k, hk, g₁, g₂, A, B, hS.aL, hS.aR, hS.xi, hB, hA, lim_C_of h.hN h.he h.hq hk.1 hk.2.1 hS hB hA (h.le k),
    fun χ hχ E E' hE => kids_zero (N := N ∘ χ) (e := e ∘ χ) (q := q ∘ χ) (h.hN.comp hχ.tendsto_atTop) (fun L => h.he _)
      (fun L => h.hq _) hk.1 hk.2.1 (Small_comp hS hχ.tendsto_atTop) (hχ.tendsto_atTop.eventually hB.1)
      (hχ.tendsto_atTop.eventually hA.1) ⟨hχ.tendsto_atTop.eventually hp.1, hp.2.comp hχ.tendsto_atTop⟩ hE⟩

/-! ### (3.15) at all edges of a vertical line -/

/-- Along a sequence for which (3.15) holds at almost every point of the strips, the limits `PtF` hold at almost every point.
With convergent potentials this is `Ang.ptL_ae`. -/
theorem ptF_ae {α : ℝ} {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {e k : ℕ → ℕ → ℂ → ℂ}
    (he : ∀ L, EdgeP (π*α) (e L) (k L)) (hE : ∀ l : ℕ, ∀ᵐ p : ℝ × ℝ, (∀ L, e L l (wL p) ≠ 0) ∧
      Tendsto (fun L => lg (N L) (e L l (wL p))) atTop (𝓝 (Th p.1 (p.2 - π + 2 * l * (π*α)))))
    (hk : ∀ i : ℕ, ∀ᵐ p : ℝ × ℝ, (∀ L, k L i (wL p) ≠ 0) ∧ Tendsto (fun L => lg (N L) (k L i (wL p))) atTop (𝓝 0))
    {Q : ℕ → ℂ → ℂ} (hQ : ∀ L, ∀ᵐ p : ℝ × ℝ, Q L (wL p) ≠ 0)
    (hQp : ∀ L, ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q L (w + (2 * π : ℝ) * Complex.I) = ς * Q L w)
    (hF : ∀ᵐ p : ℝ × ℝ, ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → |p.2| < π * (row α r).c →
      ((∀ᶠ L in atTop, fused (e L) (Q L) (π*α) 0 ((row α r).u + (row α r).v) (wP α r p) ≠ 0) ∧
        Tendsto (fun L => lg (N L) (fused (e L) (Q L) (π*α) 0 ((row α r).u + (row α r).v) (wP α r p))) atTop
          (𝓝 (edgeH α 0 (wP α r p) + JD α H r p.1 p.2))) ∧
      ((∀ᶠ L in atTop, fused (e L) (Q L) (π*α) 1 ((row α r).u + (row α r).v + 1) (wP α r p) ≠ 0) ∧
        Tendsto (fun L => lg (N L) (fused (e L) (Q L) (π*α) 1 ((row α r).u + (row α r).v + 1) (wP α r p))) atTop
          (𝓝 (edgeH α ((row α r).u + (row α r).v) (wP α r p) - JD α H r p.1 p.2)))) :
    ∀ᵐ p : ℝ × ℝ, PtF α H Λ p.1 p.2 N (fun L l => e L l (wL (p.1, π + p.2)))
      (fun L l => Q L (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) := by
  have h1 := ae_all_iff.2 fun l => ae_sh π (hE l)
  have h2 := ae_all_iff.2 fun i => ae_sh π (hk i)
  have h3 := ae_all_iff.2 fun l : ℕ => ae_all_iff.2 fun L => ae_sh (π + (2*(l:ℝ) - 1) * (π*α)) (hQ L)
  have h5 := ae_all_iff.2 fun r : ℕ => ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun n : ℤ =>
    ae_sh (2 * i * (π*α) - (row α r).σ * π * (row α r).d - n * (2*π)) hF
  filter_upwards [h1, h2, h3, h5] with p a1 a2 a3 a5
  have e0 : p.2 + π = π + p.2 := add_comm _ _
  refine ⟨hN, fun L l => by rw [← e0]; exact (a1 l).1 L, fun L l => ?_, fun l => ?_, ?_⟩
  · rw [show wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I = wL (p.1, p.2 + (π + (2*(l:ℝ) - 1) * (π*α))) by
      rw [wL_add]; congr 2; ring]
    exact a3 l L
  · have := (a1 l).2
    rw [show p.2 + π - π + 2 * l * (π*α) = p.2 + 2 * l * (π*α) by ring, e0] at this
    exact this
  · intro r hr hr' i n y hy hs
    obtain rfl : p.2 + (2 * i * (π*α) - (row α r).σ * π * (row α r).d - n * (2*π)) = y := by linear_combination hs
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := a5 r i n r hr hr' hy
    generalize p.2 + (2 * i * (π*α) - (row α r).σ * π * (row α r).d - n * (2*π)) = y at *
    rw [edgeH_zero] at b2
    rw [edgeH_D] at b4
    obtain ⟨m, hm⟩ := wP_eq α r i n hs
    have key : ∀ (a c : ℕ) (L : ℕ), ‖Fu (fun l => e L l (wL (p.1, π + p.2)))
        (fun l => Q L (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) (a+i) (c+i)‖ =
        ‖k L i (wL (p.1, π + p.2)) * fused (e L) (Q L) (π*α) a c (wP α r (p.1, y))‖ := fun a c L => by
      have c1 := fused_tr (Q := Q L) (he L) i a c (wL (p.1, π + p.2))
      rw [hm] at c1
      change ‖fused (e L) (Q L) (π*α) (a+i) (c+i) (wL (p.1, π + p.2))‖ = _
      rw [c1, norm_mul, norm_mul, fused_zper (he L) (hQp L)]
    have k1 := a2 i
    rw [e0] at k1
    have fin : ∀ (a c : ℕ) (ℓ : ℝ), (∀ᶠ L in atTop, fused (e L) (Q L) (π*α) a c (wP α r (p.1, y)) ≠ 0) →
        Tendsto (fun L => lg (N L) (fused (e L) (Q L) (π*α) a c (wP α r (p.1, y)))) atTop (𝓝 ℓ) →
        (∀ᶠ L in atTop, Fu (fun l => e L l (wL (p.1, π + p.2)))
          (fun l => Q L (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) (a+i) (c+i) ≠ 0) ∧
        Tendsto (fun L => lg (N L) (Fu (fun l => e L l (wL (p.1, π + p.2)))
          (fun l => Q L (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) (a+i) (c+i))) atTop (𝓝 ℓ) := by
      intro a c ℓ g1 g2
      refine ⟨g1.mono fun L hL => ?_, ?_⟩
      · rw [← norm_ne_zero_iff, key, norm_ne_zero_iff]; exact mul_ne_zero (k1.1 L) hL
      · have g3 := k1.2.add g2
        rw [zero_add] at g3
        refine g3.congr' (g1.mono fun L hL => ?_)
        exact ((lg_norm (key a c L)).trans (lg_mul (k1.1 L) hL)).symm
    have f1 := fin 0 ((row α r).u + (row α r).v) _ b1 b2
    have f2 := fin 1 ((row α r).u + (row α r).v + 1) _ b3 b4
    rw [Nat.zero_add, Nat.add_comm _ i] at f1
    rw [Nat.add_comm 1 i, show (row α r).u + (row α r).v + 1 + i = i + ((row α r).u + (row α r).v) + 1 by omega] at f2
    exact ⟨f1, f2⟩

/-! ### The finite chains -/

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}

set_option quotPrecheck false in
/-- The edge factors h_l of (eq:edge) at the length L. -/
local notation "𝐡[" L "]" => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L
set_option quotPrecheck false in
/-- The number rL. -/
local notation "𝐍[" L "]" => (((ends per a g).r * L : ℕ) : ℝ)

/-- **(5.4) at the strict segments of the finite chains** (09_segments.tex:46-141), 0 < α ≤ 1/2, at rational and at irrational
angles.  Every subsequence φ of the lengths has a further one ψ such that, for almost every sequence of samples in the product of
the sample spaces and for almost every w = x + i(π+s), the following holds at all strict segments i < j of length at least two.
There is exactly one interior maximum c of the edges H_l.  For large L either a_L = 0, or [a_L] = -g₁ < 0; either a_R = 0, or
[a_R] = -g₂ < 0; either ξ = 0, or [ξ] = -(g₁+g₂) < 0.  The limits [B_ic] and [A_cj] exist, C_ij ≠ 0 for large L, and
[C_ij] = [B_ic] + [A_cj] - H_c.  Along every further subsequence [Z_ij] ≥ 0 implies [Z_ic] = 0, and [Z_ij] ≤ 0 implies
[Z_cj] = 0. -/
theorem children_plane (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
    (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbs per (π*α) a g V b (φ (ψ k)), ∀ᵐ p : ℝ × ℝ,
      ∀ i j : ℕ, i + 1 < j → StrictSeg (hT α p.1 p.2) i j →
      let N := fun k => 𝐍[φ (ψ k)]
      let h := fun k l : ℕ => 𝐡[φ (ψ k)] l (wL (p.1, π + p.2))
      let Q := fun k l : ℕ => Qplane (r (φ (ψ k)) (ω k)) (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)
      ∃ c, MaxAt (hT α p.1 p.2) i c j ∧ ∃ g₁ g₂ A B : ℝ,
        Sma N (fun k => aL (h k) (Q k) i c j) (-g₁) ∧ Sma N (fun k => aR (h k) (Q k) i c j) (-g₂) ∧
        Sma N (fun k => xi (h k) (Q k) i c j) (-(g₁ + g₂)) ∧
        Lm N (fun k => Fu (h k) (Q k) (i+1) (c+1)) B ∧ Lm N (fun k => Fu (h k) (Q k) c j) A ∧
        Lm N (fun k => Fu (h k) (Q k) (i+1) j) (B + A - hT α p.1 p.2 c) ∧
        ∀ χ : ℕ → ℕ, StrictMono χ → ∀ E E' : ℝ, Lm (N ∘ χ) (fun k => Zl (h (χ k)) (Q (χ k)) i j) E →
          (Lm (N ∘ χ) (fun k => Zl (h (χ k)) (Q (χ k)) i c) E' → 0 ≤ E → E' = 0) ∧
          (Lm (N ∘ χ) (fun k => Zl (h (χ k)) (Q (χ k)) c j) E' → E ≤ 0 → E' = 0) := by
  have hL := isLen_len h0 h1
  have hI := data_plane h0 h1 b z
  obtain ⟨ψ, hψ, h2⟩ := seq_plane hF hr h0 h1 hm hν hν' hn hz hI hφ
  refine ⟨ψ, hψ, ?_⟩
  have hgap := fun (j : ℕ) (h3 : 1 ≤ j) (h4 : (j:ℕ∞) ≤ len α) => XiP.gap_ae (gibbs per (π*α) a g V b) hL b z
    (fun j h2 h3 => (hI j h2 h3).harm) (fun j h2 h3 => (hI j h2 h3).zero) (fun j h2 h3 => (hI j h2 h3).normal) (ends per a g) r
    (conj_plane hF hr) (num hn _ _) (lim_plane hF hr h0 h1 hm hν hν' hn hz hI) h3 h4
  have h4 : ∀ᵐ p : ℝ × ℝ, ∀ R : ℕ, (R:ℕ∞) ≤ len α → Ang.Pos α (hE (len α) α b z) (R+1) p.1 p.2 :=
      ae_all_iff.2 fun R => by
    by_cases hR : (R:ℕ∞) ≤ len α
    · filter_upwards [Pos_ae (R := R+1) fun j h5 h6 => hgap j h5 (le_trans (by exact_mod_cast Nat.lt_succ_iff.1 h6) hR)]
        with p hp _ using hp
    · exact ae_of_all _ fun p h => absurd h hR
  have a1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
  have a2 : ∀ᵐ p : ℝ × ℝ, Gen α p.2 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae (ae_gen α)
  have hφ' : Tendsto (fun k => φ (ψ k)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  filter_upwards [h2] with ω hω
  have h3 := ptF_ae (α := α) (Λ := len α) (H := hE (len α) α b z) (N := fun k => 𝐍[φ (ψ k)])
    ((tendsto_natCast_atTop_atTop.comp (ends per a g).tendsto_rL).comp hφ')
    (e := fun k => 𝐡[φ (ψ k)]) (k := fun _ => Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (ends per a g))
    (fun k => Edge.edgeP (ends per a g) (π*α) (φ (ψ k)))
    (fun l => (Edge.lim (ends per a g) α l).mono fun p hp => ⟨fun k => hp.1 _, hp.2.comp hφ'⟩)
    (fun i => (Edge.fac_ae (ends per a g) _ i).mono fun p hp =>
      ⟨fun _ => hp, (edge_fixed (ends per a g).tendsto_rL _).comp hφ'⟩)
    (Q := fun k => Qplane (r (φ (ψ k)) (ω k)))
    (fun k => (ae_not_rootP _).mono fun p hp => (Qplane_lg_wL ((ends per a g).r * φ (ψ k)) _ hp).1) (fun k => Qplane_per _) hω
  filter_upwards [a1, a2, h3, h4] with p b1 b2 b3 b4 i j hij hs
  exact children_at hL b3 b4 b1 b2 hij hs

#print axioms max_row
#print axioms children_at
#print axioms children_plane
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
