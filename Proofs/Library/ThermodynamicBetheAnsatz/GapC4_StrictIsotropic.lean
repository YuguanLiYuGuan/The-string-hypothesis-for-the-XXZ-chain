import AnnalsGibbs.ClaudeTBAPrP
import AnnalsGibbs.ClaudeTBAOrdE
import AnnalsGibbs.ClaudeTBAArith

/-!
Strict segments (09_segments.tex:47-59).  A segment (i,j) of length D = j - i > 1 is strict when both end values of
H_l = log|𝗌(u_l)| exceed every interior value.

For Δ ≥ 1 this holds exactly for |y| < 𝗍, where y is the height of the midpoint u_i + u_j.  In the easy plane it holds
exactly when D = u_r + v_r for a row r of the table and the midpoint has the form x + i(φ_D + y) modulo 2πi with |y| < πc_r,
which is the phase and the strip of (3.15).

Main results.
- `Ang.strict_arcs`: the statement for angles and distances from π.
- `Ang.strict_plane`: 0 < α ≤ 1/2, finite and infinite tables.
- `Ang.strict_isotropic`, `Ang.strict_easyAxis`: Δ = 1 and Δ > 1.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg

/-! ### Distances from π -/

theorem dpi_nonneg (x : ℝ) : 0 ≤ dpi x := by
  obtain ⟨n, hn⟩ := dpi_attained x
  rw [hn]; exact abs_nonneg _

theorem dpi_le_pi (x : ℝ) : dpi x ≤ π := by
  obtain ⟨y, n, hy, rfl⟩ := exists_rep x
  rw [dpi_eq hy]
  nlinarith [Real.pi_pos, abs_nonneg y]

theorem dpi_add_le (x y : ℝ) : dpi (x + y) ≤ dpi x + |y| := by
  obtain ⟨n, hn⟩ := dpi_attained x
  rw [hn]
  refine (dpi_le _ n).trans ?_
  rw [show x + y - π - 2 * π * n = (x - π - 2 * π * n) + y by ring]
  exact abs_add_le _ _

/-- The offset r from π is the distance if |r| ≤ π. -/
theorem dpi_offset {r : ℝ} (hr : |r| ≤ π) (n : ℤ) : dpi (π + r + 2 * π * n) = |r| := by
  have hπ := Real.pi_pos
  have h1 := abs_le.1 hr
  have h2 : 0 ≤ |r| / π := by positivity
  have h3 : |r| / π ≤ 1 := (div_le_one hπ).2 hr
  rw [dpi_shift]
  have e : π * (|r| / π) = |r| := by field_simp
  rcases le_total 0 r with h | h
  · have h4 := dpi_tie (ς := -1) h2 h3 (Or.inr rfl)
    rw [e] at h4
    rw [← h4]; congr 1
    rw [mul_sub, mul_one, mul_left_comm, e, abs_of_nonneg h]; ring
  · have h4 := dpi_tie (ς := 1) h2 h3 (Or.inl rfl)
    rw [e] at h4
    rw [← h4]; congr 1
    rw [mul_sub, mul_one, mul_left_comm, e, abs_of_nonpos h]; ring

/-- cos θ = -cos(dist(θ, π + 2πℤ)). -/
theorem cos_dpi (θ : ℝ) : Real.cos (dpi θ) = -Real.cos θ := by
  obtain ⟨n, hn⟩ := dpi_attained θ
  rw [hn, Real.cos_abs, show θ - π - 2 * π * n = (θ - π) - n * (2 * π) by ring, Real.cos_sub_int_mul_two_pi, Real.cos_sub_pi]

theorem cos_lt_iff (θ θ' : ℝ) : Real.cos θ < Real.cos θ' ↔ dpi θ < dpi θ' := by
  have h := (Real.strictAntiOn_cos.lt_iff_gt (a := dpi θ') (b := dpi θ) ⟨dpi_nonneg _, dpi_le_pi _⟩ ⟨dpi_nonneg _, dpi_le_pi _⟩)
  rw [cos_dpi, cos_dpi] at h
  rw [← h, neg_lt_neg_iff]

variable {α : ℝ} {J : ℕ} {N : ℕ∞}

/-! ### The lengths of the table -/

/-- Every length u_j, v_j > 1 of the table is the sum D_i of an earlier row, with the same remainder and sign. -/
theorem len_row (h : Adm α J) : ∀ j, 1 ≤ j → j ≤ J →
    (1 < (row α j).u → ∃ i, 1 ≤ i ∧ i < j ∧ (row α j).u = (row α i).u + (row α i).v ∧ (row α j).A = (row α i).d ∧
      (row α j).σ = (row α i).σ) ∧
    (1 < (row α j).v → ∃ i, 1 ≤ i ∧ i < j ∧ (row α j).v = (row α i).u + (row α i).v ∧ (row α j).c = (row α i).d ∧
      -(row α j).σ = (row α i).σ)
  | 0 => fun h1 => absurd h1 (by norm_num)
  | 1 => fun _ _ => ⟨fun h1 => absurd h1 (by change ¬ 1 < 1; norm_num), fun h1 => absurd h1 (by change ¬ 1 < 1; norm_num)⟩
  | n+2 => fun _ h2 => by
    obtain ⟨a, b⟩ := len_row h (n+1) (by omega) (by omega)
    have e : row α (n+2) = (row α (n+1)).next := rfl
    rw [e]
    by_cases hs : (row α (n+1)).d < (row α (n+1)).c
    · rw [Step.next_sw _ hs]
      refine ⟨fun h1 => ?_, fun _ => ⟨n+1, by omega, by omega, rfl, rfl, neg_neg _⟩⟩
      obtain ⟨i, i1, i2, i3, i4, i5⟩ := b h1
      exact ⟨i, i1, by omega, i3, i4, i5⟩
    · rw [Step.next_not _ hs]
      refine ⟨fun _ => ⟨n+1, by omega, by omega, rfl, rfl, rfl⟩, fun h1 => ?_⟩
      obtain ⟨i, i1, i2, i3, i4, i5⟩ := b h1
      exact ⟨i, i1, by omega, i3, i4, i5⟩

theorem species_row (hL : IsLen α N) {i : Species} (hi : i.mem N) (h1 : 1 < i.len α) :
    ∃ r : ℕ, 1 ≤ r ∧ (r:ℕ∞) ≤ N ∧ i.len α = (row α r).u + (row α r).v ∧ i.wid α = (row α r).d ∧ i.sg α = (row α r).σ := by
  rcases i with j | j
  · obtain ⟨r, a, b, c, d, e⟩ := (len_row (hL.adm hi.1 hi.2) j hi.1 le_rfl).1 h1
    exact ⟨r, a, (by exact_mod_cast b.le : (r:ℕ∞) ≤ j).trans hi.2, c, d, e⟩
  · obtain ⟨r, a, b, c, d, e⟩ := (len_row (hL.adm hi.1 hi.2.le) j hi.1 le_rfl).2 h1
    exact ⟨r, a, (by exact_mod_cast b.le : (r:ℕ∞) ≤ j).trans hi.2.le, c, d, e⟩

/-! ### Strict segments of angles -/

/-- The edge after k steps of the segment with midpoint φ_D + y. -/
theorem edge_step (α : ℝ) (r : ℕ) {θ y : ℝ} {n : ℤ}
    (h : θ + ((row α r).u + (row α r).v : ℕ) * (π * α) = phD α r + y + 2 * π * n) {k : ℕ} (hk : k ≤ (row α r).u + (row α r).v) :
    θ + 2 * k * (π * α) = edgeD α r ((row α r).u + (row α r).v - k) + y + 2 * π * n := by
  unfold edgeD
  rw [Nat.cast_sub hk]
  have e : Plane.phD α r = phD α r := by
    unfold Plane.phD phU phV tU phD Step.d; ring
  rw [e]
  linear_combination h

/-- The segment with midpoint φ_D + y, |y| < πc_r, is strict. -/
theorem strict_of_strip (h : Adm α J) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ J) {θ y : ℝ} {n : ℤ} (hy : |y| < π * (row α r).c)
    (hθ : θ + ((row α r).u + (row α r).v : ℕ) * (π * α) = phD α r + y + 2 * π * n) {k : ℕ} (hk : 0 < k)
    (hk2 : k < (row α r).u + (row α r).v) :
    dpi θ < dpi (θ + 2 * k * (π * α)) ∧
      dpi (θ + 2 * ((row α r).u + (row α r).v : ℕ) * (π * α)) < dpi (θ + 2 * k * (π * α)) := by
  obtain ⟨a1, a2, a3, -, -⟩ := edge_dist h h1 h2
  have b1 := edge_step α r hθ (k := 0) (Nat.zero_le _)
  have b2 := edge_step α r hθ (k := (row α r).u + (row α r).v) le_rfl
  have b3 := edge_step α r hθ hk2.le
  rw [Nat.sub_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero] at b1
  rw [Nat.sub_self] at b2
  have c1 := dpi_add_le (edgeD α r ((row α r).u + (row α r).v)) y
  have c2 := dpi_add_le (edgeD α r 0) y
  have c3 := dpi_add_le (edgeD α r ((row α r).u + (row α r).v - k) + y) (-y)
  rw [add_neg_cancel_right, abs_neg] at c3
  have c4 := a3 ((row α r).u + (row α r).v - k) (by omega) (by omega)
  rw [b2, b3, b1, dpi_shift, dpi_shift, dpi_shift]
  rw [a2] at c1
  rw [a1] at c2
  constructor <;> nlinarith

/-- The two ends of a segment written as y - r and y + r relative to π, with the distances |y| + |r|. -/
theorem max_offsets (o₀ o₁ : ℝ) : max |o₀| |o₁| = |(o₀ + o₁) / 2| + |(o₁ - o₀) / 2| := by
  rcases le_total 0 o₀ with a | a <;> rcases le_total 0 o₁ with b | b <;> rcases le_total 0 ((o₀ + o₁) / 2) with c | c <;>
    rcases le_total 0 ((o₁ - o₀) / 2) with d | d <;>
    simp only [abs_of_nonneg, abs_of_nonpos, a, b, c, d] <;>
    first
    | (rw [max_eq_left (by linarith)]; linarith)
    | (rw [max_eq_right (by linarith)]; linarith)

/-- 09_segments.tex:50-59 for angles, 0 < α ≤ 1/2, finite and infinite tables.  Let D > 1.  Both ends of the segment θ, θ + 2a,
…, θ + 2Da, a = πα, are closer to π than every interior edge if and only if D = u_r + v_r for a row r and the midpoint is
φ_D + y modulo 2π with |y| < πc_r. -/
theorem strict_arcs (hL : IsLen α N) (θ : ℝ) {D : ℕ} (hD : 1 < D) :
    (∀ k : ℕ, 0 < k → k < D → dpi θ < dpi (θ + 2 * k * (π * α)) ∧ dpi (θ + 2 * D * (π * α)) < dpi (θ + 2 * k * (π * α))) ↔
      ∃ r : ℕ, 1 ≤ r ∧ (r:ℕ∞) ≤ N ∧ D = (row α r).u + (row α r).v ∧
        ∃ y : ℝ, |y| < π * (row α r).c ∧ ∃ n : ℤ, θ + D * (π * α) = phD α r + y + 2 * π * n := by
  have hπ := Real.pi_pos
  constructor
  · intro hs
    obtain ⟨n₀, hn₀⟩ := dpi_attained θ
    obtain ⟨n₁, hn₁⟩ := dpi_attained (θ + 2 * D * (π * α))
    set o₀ := θ - π - 2 * π * n₀ with ho₀
    set o₁ := θ + 2 * D * (π * α) - π - 2 * π * n₁ with ho₁
    set y := (o₀ + o₁) / 2 with hy
    set ρ := (o₁ - o₀) / 2 with hρ
    have hm := max_offsets o₀ o₁
    rw [← hy, ← hρ] at hm
    have p0 : |o₀| ≤ π := hn₀ ▸ dpi_le_pi θ
    have p1 : |o₁| ≤ π := hn₁ ▸ dpi_le_pi _
    have p2 : |y| + |ρ| ≤ π := hm ▸ max_le p0 p1
    have hρπ : |ρ| ≤ π := by linarith [abs_nonneg y]
    -- the interior edges are farther than |y| + |ρ|
    have hin : ∀ k : ℕ, 0 < k → k < D → |y| + |ρ| < dpi (θ + 2 * k * (π * α)) := fun k a b => by
      rw [← hm]
      exact max_lt (hn₀ ▸ (hs k a b).1) (hn₁ ▸ (hs k a b).2)
    -- after the translation by y the two ends are tied
    set θ' := θ - y with hθ'
    have e0 : θ' = π + -ρ + 2 * π * n₀ := by rw [hθ', hy, hρ, ho₀, ho₁]; ring
    have e1 : θ' + 2 * D * (π * α) = π + ρ + 2 * π * n₁ := by rw [hθ', hy, hρ, ho₀, ho₁]; ring
    have d0 : dpi θ' = |ρ| := by rw [e0, dpi_offset (by rwa [abs_neg]), abs_neg]
    have d1 : dpi (θ' + 2 * D * (π * α)) = |ρ| := by rw [e1, dpi_offset hρπ]
    have din : ∀ k : ℕ, 0 < k → k < D → dpi θ' < dpi (θ' + 2 * k * (π * α)) := fun k a b => by
      have h1 := dpi_add_le (θ' + 2 * k * (π * α)) y
      rw [show θ' + 2 * k * (π * α) + y = θ + 2 * k * (π * α) by rw [hθ']; ring] at h1
      rw [d0]; linarith [hin k a b]
    by_cases hc : ∃ n : ℤ, (D:ℝ) * α = n
    · -- the closed segment
      obtain ⟨m, hmα⟩ := hc
      induction N using ENat.recTopCoe with
      | top =>
        exfalso
        have hDR : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
        have hm0 : (0:ℝ) < m := by rw [← hmα]; exact mul_pos hDR hL.pos
        have hm1 : 0 < m := by exact_mod_cast hm0
        obtain ⟨J, hJ⟩ := exists_complete (α := α) m.toNat D (by omega) (by
          have e : ((m.toNat : ℕ) : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm1.le
          rw [e, ← hmα]; field_simp) hL.pos hL.le_half
        have h1 := hL.d_pos J hJ.one_le (ENat.natCast_lt_top J)
        rw [hJ.d_last] at h1
        exact lt_irrefl _ h1
      | coe J =>
        have hC := hL.complete
        obtain ⟨h1, h2⟩ := (closed_arcs hC θ D).1 ⟨by omega, ⟨m, hmα⟩, fun k a b => (hs k a b).1⟩
        have hcJ : (row α J).c = 1 / ((row α J).u + (row α J).v : ℕ) := hC.rational.1
        refine ⟨J, hC.one_le, le_rfl, h1, o₀, ?_, n₀ + m, ?_⟩
        · rw [← hn₀, hcJ]; simpa [div_eq_mul_inv] using h2
        · have h3 : phD α J = π - D * (π * α) := by
            unfold phD; rw [hC.d_last, h1]; push_cast; ring
          rw [h3, ho₀]; push_cast
          linear_combination (2 * π) * hmα
    · -- distinct ends
      have hT : TiedArc α θ' D := ⟨by omega, by rw [d1, d0], fun n hn => hc ⟨n, by
        have : 2 * π * ((D:ℝ) * α - n) = 0 := by linear_combination hn
        have := (mul_eq_zero.1 this).resolve_left (by positivity)
        linarith⟩, din⟩
      obtain ⟨i, hi, hiD, n, hn⟩ := (tied_arcs hL θ' D).1 hT
      obtain ⟨r, r1, r2, r3, r4, r5⟩ := species_row hL hi (by omega)
      have hA := hL.adm r1 r2
      have hI := hA.inv r le_rfl
      have hd0 := hI.d_nonneg
      obtain ⟨mφ, hmφ⟩ := phD_int α r
      rw [r4, r5] at hn
      have hDr : D = (row α r).u + (row α r).v := by omega
      have hmid : θ + ((row α r).u + (row α r).v : ℕ) * (π * α) = phD α r + y + 2 * π * ((n - mφ : ℤ) : ℝ) := by
        have h1 : θ = θ' + y := by rw [hθ']; ring
        have h2 : phD α r = π * (1 - (row α r).σ * (row α r).d) - ((row α r).u + (row α r).v : ℕ) * (π * α) := by
          unfold phD; push_cast; ring
        rw [h1, hn]; push_cast at h2 ⊢
        linear_combination h2 - 2 * hmφ
      refine ⟨r, r1, r2, hDr, y, ?_, n - mφ, by rw [hDr]; exact hmid⟩
      -- |ρ| = πd
      have hρd : |ρ| = π * (row α r).d := by
        have hA1 : (row α r).d ≤ 1 := by have := hI.A_le; have := hI.c_pos; unfold Step.d; linarith
        rw [← d0, hn, dpi_shift, dpi_neg, dpi_tie hd0 hA1 (sg_cases α r)]
      -- the interior edges after u and after v steps
      obtain ⟨-, -, ⟨nu, hu⟩, ⟨nv, hv⟩⟩ := edge_signed hA r1 le_rfl
      have hu1 := u_pos α r r1
      have hv1 := v_pos α r
      have k1 := hin (row α r).v (by omega) (by omega)
      have k2 := hin (row α r).u (by omega) (by omega)
      rw [edge_step α r hmid (by omega), show (row α r).u + (row α r).v - (row α r).v = (row α r).u by omega, hu] at k1
      rw [edge_step α r hmid (by omega), show (row α r).u + (row α r).v - (row α r).u = (row α r).v by omega, hv] at k2
      have q1 : |y| + |ρ| < |(row α r).σ * π * ((row α r).d + 2 * (row α r).c) + y| := by
        refine k1.trans_le ((dpi_le _ (nu + (n - mφ))).trans (le_of_eq ?_))
        congr 1; push_cast; ring
      have q2 : |y| + |ρ| < |-((row α r).σ * π * ((row α r).d + 2 * (row α r).c)) + y| := by
        refine k2.trans_le ((dpi_le _ (nv + (n - mφ))).trans (le_of_eq ?_))
        congr 1; push_cast; ring
      rw [hρd] at q1 q2
      have hc := hI.c_pos
      set M := π * ((row α r).d + 2 * (row α r).c) with hM
      have hM0 : 0 < M := by rw [hM]; positivity
      have hMd : M = π * (row α r).d + 2 * (π * (row α r).c) := by rw [hM]; ring
      have key : |y| + π * (row α r).d < |M + y| ∧ |y| + π * (row α r).d < |-M + y| := by
        rcases sg_cases α r with hσ | hσ <;> rw [hσ] at q1 q2
        · rw [one_mul, ← hM] at q1 q2; exact ⟨q1, q2⟩
        · rw [show -1 * π * ((row α r).d + 2 * (row α r).c) = -M by rw [hM]; ring] at q1 q2
          rw [neg_neg] at q2; exact ⟨q2, q1⟩
      obtain ⟨g1, g2⟩ := key
      have hπd : 0 ≤ π * (row α r).d := by positivity
      rcases le_total 0 y with a | a
      · rw [abs_of_nonneg a] at g2 ⊢
        rcases le_total 0 (-M + y) with b | b
        · rw [abs_of_nonneg b] at g2; linarith
        · rw [abs_of_nonpos b] at g2; linarith
      · rw [abs_of_nonpos a] at g1 ⊢
        rcases le_total 0 (M + y) with b | b
        · rw [abs_of_nonneg b] at g1; linarith
        · rw [abs_of_nonpos b] at g1; linarith
  · rintro ⟨r, r1, r2, rfl, y, hy, n, hn⟩ k hk hk2
    exact strict_of_strip (hL.adm r1 r2) r1 le_rfl hy hn hk hk2

/-! ### Strict segments of log|𝗌(u_l)| -/

/-- 09_segments.tex:52-59, 0 < α ≤ 1/2, finite and infinite tables, x₀ = Re w ≠ 0.  A segment (i,j) of length D = j - i > 1 is
strict for H_l = log|sinh u_l|, u_l = w/2 + lη, η = iπα, if and only if D = u_r + v_r for a row r and the height of the midpoint
u_i + u_j is φ_D + y modulo 2π with |y| < πc_r, the phase and the strip of (3.15). -/
theorem strict_plane (hL : IsLen α N) {w : ℂ} (hw : w.re ≠ 0) {i j : ℕ} (hij : i + 1 < j) :
    StrictSeg (fun l => edgeH α l w) i j ↔ ∃ r : ℕ, 1 ≤ r ∧ (r:ℕ∞) ≤ N ∧ j - i = (row α r).u + (row α r).v ∧
      ∃ y : ℝ, |y| < π * (row α r).c ∧ ∃ n : ℤ, w.im + (i + j) * (π * α) = phD α r + y + 2 * π * n := by
  have hmono : ∀ l l' : ℕ, edgeH α l w < edgeH α l' w ↔ dpi (w.im + 2 * l' * (π * α)) < dpi (w.im + 2 * l * (π * α)) := by
    intro l l'
    have e : ∀ l : ℕ, edgeH α l w = Real.log ((Real.cosh w.re - Real.cos (w.im + 2 * l * (π * α))) / 2) / 2 := by
      intro l
      have h1 : w / 2 + l * ((π * α : ℝ) * Complex.I) = ((w.re : ℂ) + ((w.im + 2 * l * (π * α) : ℝ) : ℂ) * Complex.I) / 2 := by
        conv_lhs => rw [← Complex.re_add_im w]
        push_cast; ring
      unfold edgeH
      rw [h1, log_sinh, UCirc_coe, USin_eq]
    have hc : 1 < Real.cosh w.re := Real.one_lt_cosh.2 hw
    have hp : ∀ θ : ℝ, 0 < (Real.cosh w.re - Real.cos θ) / 2 := fun θ => by linarith [Real.cos_le_one θ]
    rw [e, e, div_lt_div_iff_of_pos_right two_pos, Real.log_lt_log_iff (hp _) (hp _), div_lt_div_iff_of_pos_right two_pos,
      sub_lt_sub_iff_left, cos_lt_iff]
  have h1 := strict_arcs hL (w.im + 2 * i * (π * α)) (D := j - i) (by omega)
  have hc : ((j - i : ℕ) : ℝ) = j - i := Nat.cast_sub (by omega)
  have e1 : w.im + 2 * i * (π * α) + ((j - i : ℕ) : ℝ) * (π * α) = w.im + (i + j) * (π * α) := by rw [hc]; ring
  rw [e1] at h1
  rw [← h1]
  unfold StrictSeg
  simp only [hmono]
  constructor
  · rintro ⟨-, h2⟩ k hk hk2
    obtain ⟨a, b⟩ := h2 (i + k) (by omega) (by omega)
    rw [show w.im + 2 * ((i + k : ℕ) : ℝ) * (π * α) = w.im + 2 * i * (π * α) + 2 * k * (π * α) by push_cast; ring] at a b
    refine ⟨a, ?_⟩
    rw [show w.im + 2 * i * (π * α) + 2 * ((j - i : ℕ) : ℝ) * (π * α) = w.im + 2 * j * (π * α) by rw [hc]; ring]
    exact b
  · intro h2
    refine ⟨by omega, fun l a b => ?_⟩
    obtain ⟨c, d⟩ := h2 (l - i) (by omega) (by omega)
    have hl : ((l - i : ℕ) : ℝ) = l - i := Nat.cast_sub a.le
    rw [show w.im + 2 * i * (π * α) + 2 * ((l - i : ℕ) : ℝ) * (π * α) = w.im + 2 * l * (π * α) by rw [hl]; ring] at c d
    rw [show w.im + 2 * i * (π * α) + 2 * ((j - i : ℕ) : ℝ) * (π * α) = w.im + 2 * j * (π * α) by rw [hc]; ring] at d
    exact ⟨c, d⟩

/-- Heights h + 2lt: both end distances from 0 exceed every interior one exactly if the midpoint is in |y| < t. -/
theorem strict_heights {t h : ℝ} (ht : 0 < t) {i j : ℕ} (hij : i + 1 < j) :
    (∀ l : ℕ, i < l → l < j → |h + 2*l*t| < |h + 2*i*t| ∧ |h + 2*l*t| < |h + 2*j*t|) ↔ |h + (i + j)*t| < t := by
  have hD : (2:ℝ) ≤ j - i := by
    have : (i:ℝ) + 2 ≤ j := by exact_mod_cast (by omega : i + 2 ≤ j)
    linarith
  constructor
  · intro hs
    have h1 := sq_lt_sq.2 (hs (j-1) (by omega) (by omega)).1
    have h2 := sq_lt_sq.2 (hs (i+1) (by omega) (by omega)).2
    rw [Nat.cast_sub (by omega)] at h1
    push_cast at h1 h2
    have p : 0 < ((j:ℝ) - i - 1) * t := mul_pos (by linarith) ht
    rw [abs_lt]
    constructor
    · have h3 : 0 < (((j:ℝ) - i - 1) * t) * (h + (i + j)*t + t) := by nlinarith
      linarith [(pos_iff_pos_of_mul_pos h3).1 p]
    · have h3 : 0 < (((j:ℝ) - i - 1) * t) * (t - (h + (i + j)*t)) := by nlinarith
      linarith [(pos_iff_pos_of_mul_pos h3).1 p]
  · intro hs l a b
    obtain ⟨s1, s2⟩ := abs_lt.1 hs
    have a' : (i:ℝ) + 1 ≤ l := by exact_mod_cast a
    have b' : (l:ℝ) + 1 ≤ j := by exact_mod_cast b
    have q1 : t ≤ ((l:ℝ) - i) * t := by nlinarith
    have q2 : t ≤ ((j:ℝ) - l) * t := by nlinarith
    constructor
    · refine sq_lt_sq.1 ?_
      have h3 : 0 < (((l:ℝ) - i) * t) * (-(h + (i + l)*t)) := mul_pos (by linarith) (by nlinarith)
      nlinarith
    · refine sq_lt_sq.1 ?_
      have h3 : 0 < (((j:ℝ) - l) * t) * (h + (l + j)*t) := mul_pos (by linarith) (by nlinarith)
      nlinarith

/-- 09_segments.tex:50-52 at Δ = 1, x₀ = Re w ≠ 0: for u_l = w/2 + il a segment (i,j) with j - i > 1 is strict if and only if
the height y of the midpoint u_i + u_j satisfies |y| < 1. -/
theorem strict_isotropic {w : ℂ} (hw : w.re ≠ 0) {i j : ℕ} (hij : i + 1 < j) :
    StrictSeg (fun l => Real.log ‖w / 2 + l * Complex.I‖) i j ↔ |w.im + (i + j)| < 1 := by
  have hmono : ∀ l l' : ℕ, Real.log ‖w / 2 + l * Complex.I‖ < Real.log ‖w / 2 + l' * Complex.I‖ ↔
      |w.im + 2*l*1| < |w.im + 2*l'*1| := by
    intro l l'
    have e : ∀ l : ℕ, Real.log ‖w / 2 + l * Complex.I‖ = Real.log ((w.re^2 + (w.im + 2*l*1)^2) / 4) / 2 := by
      intro l
      rw [← ULine_eq]
      unfold ULine
      congr 2
      conv_lhs => rw [← Complex.re_add_im w]
      push_cast; ring
    have hp : ∀ u : ℝ, 0 < (w.re^2 + u^2) / 4 := fun u => by positivity
    rw [e, e, div_lt_div_iff_of_pos_right two_pos, Real.log_lt_log_iff (hp _) (hp _),
      div_lt_div_iff_of_pos_right (by norm_num), add_lt_add_iff_left, sq_lt_sq]
  rw [show w.im + (i + j) = w.im + (i + j) * 1 by rw [mul_one], ← strict_heights one_pos hij]
  unfold StrictSeg
  simp only [hmono]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- 09_segments.tex:50-52 for Δ > 1, 𝗍 > 0, x₀ = Re w not in 2πℤ: for u_l = w/2 + il𝗍 a segment (i,j) with j - i > 1 is
strict if and only if the height y of the midpoint u_i + u_j satisfies |y| < 𝗍. -/
theorem strict_easyAxis {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : Real.cos w.re ≠ 1) {i j : ℕ} (hij : i + 1 < j) :
    StrictSeg (fun l => Real.log ‖Complex.sin (w / 2 + l * (t * Complex.I))‖) i j ↔ |w.im + (i + j) * t| < t := by
  have hmono : ∀ l l' : ℕ, Real.log ‖Complex.sin (w / 2 + l * (t * Complex.I))‖ <
      Real.log ‖Complex.sin (w / 2 + l' * (t * Complex.I))‖ ↔ |w.im + 2*l*t| < |w.im + 2*l'*t| := by
    intro l l'
    have e : ∀ l : ℕ, Real.log ‖Complex.sin (w / 2 + l * (t * Complex.I))‖ =
        Real.log ((Real.cosh (w.im + 2*l*t) - Real.cos w.re) / 2) / 2 := by
      intro l
      rw [← USin_eq]
      unfold USin
      congr 3
      conv_lhs => rw [← Complex.re_add_im w]
      push_cast; ring
    have hc : Real.cos w.re < 1 := lt_of_le_of_ne (Real.cos_le_one _) hw
    have hp : ∀ u : ℝ, 0 < (Real.cosh u - Real.cos w.re) / 2 := fun u => by linarith [Real.one_le_cosh u]
    rw [e, e, div_lt_div_iff_of_pos_right two_pos, Real.log_lt_log_iff (hp _) (hp _),
      div_lt_div_iff_of_pos_right two_pos, sub_lt_sub_iff_right, Real.cosh_lt_cosh]
  rw [← strict_heights ht hij]
  unfold StrictSeg
  simp only [hmono]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

#print axioms strict_arcs
#print axioms strict_plane
#print axioms strict_isotropic
#print axioms strict_easyAxis

end XXZ.AnnalsGibbs.TBA.Ang
end
