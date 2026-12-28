import Original56.DiffPlane
import Original56.EdgePt

/-!
Adjacent edge differences are continuous and piecewise harmonic (13b_precision.tex:95-102), Δ = cos πα < 1, 0 < α ≤ 1/2.

V is the potential of the solution of the string equations with parameters b and z, a = πα, heights are offsets s from π, and
𝒟(x,s) = V(x+i(π+s-a)) - V(x+i(π+s+a)).

* `RowForm`: the formulas for 𝒟 in all rows, at the height zero and at the closest edge; `rowForm_irr`, `rowForm_pot`.
* `RowForm.sides`: 𝒟 is harmonic on both sides of every height; for irrational α the height π is excluded.
* `diff_piecewise_irr`, `diff_piecewise_rat`: with the continuity.
* `edge_piecewise_irr`, `edge_piecewise_rat`: the differences 𝓛_{b+2ka} - 𝓛_b, k ≤ n, are continuous for x ≠ 0 near the height b
  and harmonic on both sides of it; for irrational α none of the n+1 edges has the height π.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang
open Axis (Cyl VC)
open Har (harm_Th harm_height)
variable {α : ℝ} {Λ : ℕ∞} {J : ℕ}

/-! ### One side of a height -/

/-- D(s,x) is harmonic in x + is for t < s < t+δ. -/
def HarmUp (D : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ HarmonicOnNhd (fun w : ℂ => D (t + w.im) w.re) {w | 0 < w.im ∧ w.im < δ}
/-- D(s,x) is harmonic in x + is for t-δ < s < t. -/
def HarmDn (D : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ HarmonicOnNhd (fun w : ℂ => D (t + w.im) w.re) {w | -δ < w.im ∧ w.im < 0}

section Sides
variable {D G : ℝ → ℝ → ℝ} {a b t : ℝ}

theorem up_of (hG : HarmonicOnNhd (fun w : ℂ => G w.re w.im) {w | a < w.im ∧ w.im < b})
    (h : ∀ s x, a < s → s < b → D s x = G x s) (h1 : a ≤ t) (h2 : t < b) : HarmUp D t := by
  refine ⟨b - t, sub_pos.2 h2, harm_on (open_strip _ _) (G := fun w => G w.re (w.im + t)) (fun w hw => ?_)
    ((harm_strip hG t).mono fun w hw => ?_)⟩
  · have h3 : 0 < w.im := hw.1
    have h4 : w.im < b - t := hw.2
    rw [h _ _ (by linarith) (by linarith), add_comm]
  · have h3 : 0 < w.im := hw.1
    have h4 : w.im < b - t := hw.2
    exact ⟨by linarith, by linarith⟩

theorem dn_of (hG : HarmonicOnNhd (fun w : ℂ => G w.re w.im) {w | a < w.im ∧ w.im < b})
    (h : ∀ s x, a < s → s < b → D s x = G x s) (h1 : a < t) (h2 : t ≤ b) : HarmDn D t := by
  refine ⟨t - a, sub_pos.2 h1, harm_on (open_strip _ _) (G := fun w => G w.re (w.im + t)) (fun w hw => ?_)
    ((harm_strip hG t).mono fun w hw => ?_)⟩
  · have h3 : -(t - a) < w.im := hw.1
    have h4 : w.im < 0 := hw.2
    rw [h _ _ (by linarith) (by linarith), add_comm]
  · have h3 : -(t - a) < w.im := hw.1
    have h4 : w.im < 0 := hw.2
    exact ⟨by linarith, by linarith⟩

theorem up_neg (h : ∀ s x, D (-s) x = -D s x) (h1 : HarmDn D t) : HarmUp D (-t) := by
  obtain ⟨δ, h0, h2⟩ := h1
  refine ⟨δ, h0, fun w hw => ?_⟩
  have h3 : 0 < w.im := hw.1
  have h4 : w.im < δ := hw.2
  have k := (harm_conj (h2 (conj w) ⟨by rw [Complex.conj_im]; linarith, by rw [Complex.conj_im]; linarith⟩)).neg
  refine (harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).2 k
  change D (-t + v.im) v.re = -D (t + (conj v).im) (conj v).re
  rw [Complex.conj_im, Complex.conj_re, ← h, neg_add, neg_neg]

theorem dn_neg (h : ∀ s x, D (-s) x = -D s x) (h1 : HarmUp D t) : HarmDn D (-t) := by
  obtain ⟨δ, h0, h2⟩ := h1
  refine ⟨δ, h0, fun w hw => ?_⟩
  have h3 : -δ < w.im := hw.1
  have h4 : w.im < 0 := hw.2
  have k := (harm_conj (h2 (conj w) ⟨by rw [Complex.conj_im]; linarith, by rw [Complex.conj_im]; linarith⟩)).neg
  refine (harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).2 k
  change D (-t + v.im) v.re = -D (t + (conj v).im) (conj v).re
  rw [Complex.conj_im, Complex.conj_re, ← h, neg_add, neg_neg]
end Sides

/-! ### The formulas for 𝒟 in all rows -/

/-- The formulas (5.27), (5.28) and -I_2 for an odd function D(s,x) of period 2π in s. -/
structure RowForm (α : ℝ) (Λ : ℕ∞) (b z : ℝ) (D : ℝ → ℝ → ℝ) : Prop where
  per : ∀ (m : ℤ) (s x : ℝ), D (s + m * (2*π)) x = D s x
  odd : ∀ s x, D (-s) x = -D s x
  strip : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ s x, π * (row α r).A < s → s < π * ((row α r).A + (row α r).c) →
    D s x = rowDiff α (Ang.hE Λ α b z) r x s
  zero : ∀ y x, |y| < π*α → D (y - π) x = -JD α (Ang.hE Λ α b z) 1 x y
  closest : ∀ J : ℕ, Λ = J → ∀ y x, |y| < π * (row α J).c → D y x = JD α (Ang.hE Λ α b z) J x y

theorem rowForm_irr (hL : IsLen α ⊤) (b z : ℝ) : RowForm α ⊤ b z (Dc α (rhoE ⊤ α b z)) where
  per m s x := by
    have e : ∀ w : ℝ, ((s + m * (2*π) + w : ℝ) : Circ) = ((s + w : ℝ) : Circ) := fun w => by
      rw [← sub_eq_zero, ← AddCircle.coe_sub]
      exact (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨m, by rw [zsmul_eq_mul]; ring⟩
    unfold Dc
    refine tsum_congr fun j => ?_
    rw [e, sub_eq_add_neg (s + m * (2*π)), e, ← sub_eq_add_neg]
  odd s x := Dc_neg _ s x
  strip _ h1 _ _ _ h3 h4 := diff_row_irr hL b z h1 h3 h4
  zero _ _ hy := diff_zero_irr hL b z hy
  closest J h := absurd h (ENat.natCast_ne_top J).symm

theorem rowForm_pot (hL : IsLen α Λ) (b z : ℝ) (h : Λ ≠ ⊤ ∨ z ≠ 0) :
    RowForm α Λ b z fun s x => VP (cylE α b z) (s - π*α) x - VP (cylE α b z) (s + π*α) x where
  per m s x := by
    rw [VP_per _ m (show s + m * (2*π) - π*α = s - π*α + m * (2*π) by ring),
      VP_per _ m (show s + m * (2*π) + π*α = s + π*α + m * (2*π) by ring)]
  odd s x := by
    have hμ : (cylE α b z).map reflCyl = cylE α b z := by rw [cylE_eq hL b z]; exact cylT_refl _ _ _ _
    rw [show -s - π*α = -(s + π*α) by ring, show -s + π*α = -(s - π*α) by ring, VP_neg hμ, VP_neg hμ, neg_sub]
  strip _ h1 h2 _ _ h3 h4 := diff_row_pot hL b z h h1 h2 h3 h4
  zero _ _ hy := diff_zero_pot hL b z h hy
  closest J hJ y x hy := by
    subst hJ
    exact diff_closest (IsLen.complete hL) b z hy

/-- The strips π A_r ≤ s < π(A_r+c_r), r ≤ r₀+1, cover πA_{r₀+1} ≤ s < π. -/
theorem row_cover (r₀ : ℕ) (h : ((r₀+1:ℕ):ℕ∞) ≤ Λ) {s : ℝ} (h1 : π * (row α (r₀+1)).A ≤ s) (h2 : s < π) :
    ∃ r : ℕ, 1 ≤ r ∧ (r:ℕ∞) ≤ Λ ∧ π * (row α r).A ≤ s ∧ s < π * ((row α r).A + (row α r).c) := by
  induction r₀ with
  | zero =>
    refine ⟨1, le_rfl, h, h1, ?_⟩
    have e : (row α 1).A + (row α 1).c = 1 := by change 1 - α + α = 1; ring
    rw [e, mul_one]; exact h2
  | succ r₀ ih =>
    by_cases h3 : π * (row α (r₀+1)).A ≤ s
    · exact ih (lt_of_succ h).le h3
    · exact ⟨r₀+1+1, by omega, h, h1, by rw [A_pred α (show 1 ≤ r₀+1 by omega)]; exact not_le.1 h3⟩

section Form
variable {b z : ℝ} {D : ℝ → ℝ → ℝ}

theorem RowForm.sides_closest (hL : IsLen α Λ) (h : RowForm α Λ b z D) {J : ℕ} (hJ : Λ = J) {s : ℝ}
    (hs : |s| < π * (row α J).c) : HarmUp D s ∧ HarmDn D s := by
  have h1 : 1 ≤ J := (hL.last J hJ).1
  have hG : HarmonicOnNhd (fun w : ℂ => JD α (Ang.hE Λ α b z) J w.re w.im)
      {w | -(π * (row α J).c) < w.im ∧ w.im < π * (row α J).c} :=
    (exists_I hL b z h1 hJ.ge).1.mono fun _ hw => abs_lt.2 hw
  have e : ∀ s x, -(π * (row α J).c) < s → s < π * (row α J).c → D s x = JD α (Ang.hE Λ α b z) J x s :=
    fun s x a1 a2 => h.closest J hJ s x (abs_lt.2 ⟨a1, a2⟩)
  obtain ⟨a1, a2⟩ := abs_lt.1 hs
  exact ⟨up_of hG e a1.le a2, dn_of hG e a1 a2.le⟩

theorem RowForm.sides_pos (hL : IsLen α Λ) (h : RowForm α Λ b z D) {s : ℝ} (h0 : 0 < s) (hs : s < π) :
    HarmUp D s ∧ HarmDn D s := by
  have hπ := Real.pi_pos
  by_cases hcl : ∃ J : ℕ, Λ = J ∧ s < π * (row α J).c
  · obtain ⟨J, hJ, h1⟩ := hcl
    exact h.sides_closest hL hJ (by rwa [abs_of_pos h0])
  · obtain ⟨r, h1, h2, h3, h4⟩ : ∃ r : ℕ, 1 ≤ r ∧ (r:ℕ∞) ≤ Λ ∧ π * (row α r).A ≤ s ∧ s < π * ((row α r).A + (row α r).c) := by
      rcases eq_or_ne Λ ⊤ with rfl | hΛ
      · obtain ⟨r, hr⟩ := exists_A_lt hL (show 0 < s / π by positivity)
        rw [lt_div_iff₀ hπ] at hr
        exact row_cover r le_top (by linarith) hs
      · obtain ⟨J, hJ⟩ := ENat.ne_top_iff_exists.1 hΛ
        obtain ⟨j1, j2⟩ := hL.last J hJ.symm
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' j1
        refine row_cover k hJ.le ?_ hs
        rw [(row_data hL j1 hJ.le).2.2.1, j2, add_zero]
        exact not_lt.1 fun h5 => hcl ⟨_, hJ.symm, h5⟩
    refine ⟨up_of (rowDiff_harmonic hL b z h1 h2) (h.strip r h1 h2) h3 h4, ?_⟩
    rcases h3.lt_or_eq with h5 | h5
    · exact dn_of (rowDiff_harmonic hL b z h1 h2) (h.strip r h1 h2) h5 h4.le
    · rcases h2.lt_or_eq with h6 | h6
      · have h7 : ((r+1:ℕ):ℕ∞) ≤ Λ := by push_cast; exact Order.add_one_le_of_lt h6
        have e := A_pred α h1
        have hc := (row_data hL (show 1 ≤ r+1 by omega) h7).1
        refine dn_of (rowDiff_harmonic hL b z (by omega) h7) (h.strip (r+1) (by omega) h7) ?_ (by rw [e]; exact h5.ge)
        rw [← h5, ← e]
        exact mul_lt_mul_of_pos_left (by linarith) hπ
      · obtain ⟨hc, -, hA, -⟩ := row_data hL h1 h2
        rw [(hL.last r h6.symm).2, add_zero] at hA
        have hc' := mul_pos hπ hc
        exact dn_of (a := -(π * (row α r).c)) (b := π * (row α r).c)
          ((exists_I hL b z h1 h2).1.mono fun _ hw => abs_lt.2 hw)
          (fun s x a1 a2 => h.closest r h6.symm s x (abs_lt.2 ⟨a1, a2⟩)) (by linarith) (by rw [← hA]; exact h5.ge)

/-- 𝒟 is harmonic on both sides of every height; for irrational angles the height π is excluded. -/
theorem RowForm.sides (hL : IsLen α Λ) (h : RowForm α Λ b z D) {s₀ : ℝ} (hs : Λ = ⊤ → ((s₀ : ℝ) : Circ) ≠ 0) :
    HarmUp D s₀ ∧ HarmDn D s₀ := by
  have hπ := Real.pi_pos
  obtain ⟨m, ⟨h1, h2⟩, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos s₀ (-π)
  rw [zsmul_eq_mul] at h1 h2
  obtain ⟨s, hs'⟩ : ∃ s, s = s₀ + m * (2*π) := ⟨_, rfl⟩
  rw [← hs'] at h1 h2
  suffices H : HarmUp D s ∧ HarmDn D s by
    have e : (fun w : ℂ => D (s + w.im) w.re) = fun w => D (s₀ + w.im) w.re := funext fun w => by
      rw [hs', add_right_comm, h.per]
    unfold HarmUp HarmDn at H ⊢
    rwa [e] at H
  rcases lt_trichotomy s 0 with h3 | h3 | h3
  · have k := h.sides_pos hL (s := -s) (by linarith) (by linarith)
    have k1 := up_neg h.odd k.2
    have k2 := dn_neg h.odd k.1
    rw [neg_neg] at k1 k2
    exact ⟨k1, k2⟩
  · rcases eq_or_ne Λ ⊤ with h4 | h4
    · refine absurd ?_ (hs h4)
      exact (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨-m, by rw [zsmul_eq_mul]; push_cast; linarith⟩
    · obtain ⟨J, hJ⟩ := ENat.ne_top_iff_exists.1 h4
      refine h.sides_closest hL hJ.symm ?_
      rw [h3, abs_zero]
      exact mul_pos hπ (row_data hL (hL.last J hJ.symm).1 hJ.le).1
  · rcases (show s ≤ π by linarith).lt_or_eq with h4 | h4
    · exact h.sides_pos hL h3 h4
    · have hα := mul_pos hπ hL.pos
      have hG : HarmonicOnNhd (fun w : ℂ => (fun x s => -JD α (Ang.hE Λ α b z) 1 x (s + -π)) w.re w.im)
          {w | π - π*α < w.im ∧ w.im < π + π*α} := by
        refine fun w hw => (harm_height (exists_I hL b z le_rfl (one_le_len hL)).1 (-π) w ?_).neg
        have a1 : π - π*α < w.im := hw.1
        have a2 : w.im < π + π*α := hw.2
        change |w.im + -π| < π*α
        rw [abs_lt]; constructor <;> linarith
      have e : ∀ s x, π - π*α < s → s < π + π*α → D s x =
          (fun x s => -JD α (Ang.hE Λ α b z) 1 x (s + -π)) x s := fun s x a1 a2 => by
        have k := h.per 1 (s + -π - π) x
        rw [show s + -π - π + ((1:ℤ):ℝ) * (2*π) = s by push_cast; ring] at k
        rw [k]
        exact h.zero (s + -π) x (by rw [abs_lt]; constructor <;> linarith)
      exact ⟨up_of hG e (by linarith) (by linarith), dn_of hG e (by linarith) (by linarith)⟩
end Form

/-! ### Continuity and harmonicity near a height -/

/-- D(s,x) is continuous for |s-t| < δ and harmonic in x + is on both sides of s = t. -/
def HarmLoc (D : ℝ → ℝ → ℝ) (t δ : ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => D (t + p.2) p.1) {p | |p.2| < δ} ∧
    HarmonicOnNhd (fun w : ℂ => D (t + w.im) w.re) {w | 0 < w.im ∧ w.im < δ} ∧
    HarmonicOnNhd (fun w : ℂ => D (t + w.im) w.re) {w | -δ < w.im ∧ w.im < 0}

theorem HarmLoc.mono {D : ℝ → ℝ → ℝ} {t δ δ' : ℝ} (h : HarmLoc D t δ) (hδ : δ' ≤ δ) : HarmLoc D t δ' :=
  ⟨h.1.mono fun _ hp => lt_of_lt_of_le hp hδ, h.2.1.mono fun _ hw => ⟨hw.1, hw.2.trans_le hδ⟩,
    h.2.2.mono fun _ hw => ⟨(neg_le_neg hδ).trans_lt hw.1, hw.2⟩⟩

theorem harmLoc_of {D : ℝ → ℝ → ℝ} {t δ : ℝ} (h0 : 0 < δ) (hc : ContinuousOn (fun p : ℝ × ℝ => D (t + p.2) p.1) {p | |p.2| < δ})
    (h : HarmUp D t ∧ HarmDn D t) : ∃ δ : ℝ, 0 < δ ∧ HarmLoc D t δ := by
  obtain ⟨⟨a, a0, ha⟩, c, c0, hc'⟩ := h
  exact ⟨min δ (min a c), lt_min h0 (lt_min a0 c0), hc.mono fun p hp =>
    show |p.2| < δ from lt_of_lt_of_le hp (min_le_left _ _),
    ha.mono fun _ hw => ⟨hw.1, hw.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,
    hc'.mono fun _ hw => ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))).trans_lt hw.1, hw.2⟩⟩

/-- 𝒟 near a height that is not π, irrational angles, every z. -/
theorem diff_piecewise_irr (hL : IsLen α ⊤) (b z : ℝ) {s₀ : ℝ} (hs : ((s₀ : ℝ) : Circ) ≠ 0) : ∃ δ : ℝ, 0 < δ ∧
    ContinuousOn (fun p : ℝ × ℝ => Dc α (rhoE ⊤ α b z) (s₀ + p.2) p.1) {p | |p.2| < δ} ∧
    HarmonicOnNhd (fun w : ℂ => Dc α (rhoE ⊤ α b z) (s₀ + w.im) w.re) {w | 0 < w.im ∧ w.im < δ} ∧
    HarmonicOnNhd (fun w : ℂ => Dc α (rhoE ⊤ α b z) (s₀ + w.im) w.re) {w | -δ < w.im ∧ w.im < 0} := by
  have hU : IsOpen {s : ℝ | ((s : ℝ) : Circ) ≠ 0} := isOpen_compl_singleton.preimage (AddCircle.continuous_mk' (2*π))
  obtain ⟨ε, h0, h1⟩ := Metric.isOpen_iff.1 hU s₀ hs
  refine harmLoc_of h0 ((DcE_cont hL b z).comp (f := fun p : ℝ × ℝ => (s₀ + p.2, p.1)) (by fun_prop) fun p hp => ?_)
    ((rowForm_irr hL b z).sides hL fun _ => hs)
  refine h1 ?_
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; exact hp

/-- 𝒟 near every height, rational angles, every z. -/
theorem diff_piecewise_rat (hJ : Complete α J) (b z s₀ : ℝ) :
    let D := fun x s : ℝ => VP (cylE α b z) (s - π*α) x - VP (cylE α b z) (s + π*α) x
    Continuous (fun p : ℝ × ℝ => D p.1 p.2) ∧ ∃ δ : ℝ, 0 < δ ∧
      HarmonicOnNhd (fun w : ℂ => D w.re (s₀ + w.im)) {w | 0 < w.im ∧ w.im < δ} ∧
      HarmonicOnNhd (fun w : ℂ => D w.re (s₀ + w.im)) {w | -δ < w.im ∧ w.im < 0} := by
  have hΛ : (J:ℕ∞) ≠ ⊤ := ENat.natCast_ne_top J
  have hc := DV_cont hJ.isLen b z (Or.inl hΛ)
  refine ⟨hc.comp (f := fun p : ℝ × ℝ => (p.2, p.1)) (by fun_prop), ?_⟩
  obtain ⟨δ, h0, h1⟩ := harmLoc_of (t := s₀) one_pos (hc.comp (f := fun p : ℝ × ℝ => (s₀ + p.2, p.1)) (by fun_prop)).continuousOn
    ((rowForm_pot hJ.isLen b z (Or.inl hΛ)).sides hJ.isLen fun h => absurd h hΛ)
  exact ⟨δ, h0, h1.2⟩

/-! ### Sums of adjacent differences -/

/-- log|φ| at s+2ka minus log|φ| at s, and the sum of 𝒟(x,s+2ja) + 𝒟(x,s+2(j+1)a) over j < k. -/
def edgeSum (D : ℝ → ℝ → ℝ) (a s : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Th x (s + 2*k*a) - Th x s + ∑ j ∈ Finset.range k, (D (s + 2*j*a) x + D (s + 2*(j+1:ℕ)*a) x)

section Sum
variable {D : ℝ → ℝ → ℝ} {a s₀ : ℝ} {n : ℕ}

theorem edgeSum_zero (D : ℝ → ℝ → ℝ) (a s x : ℝ) : edgeSum D a s 0 x = 0 := by unfold edgeSum; simp

theorem edgeSum_succ (D : ℝ → ℝ → ℝ) (a s : ℝ) (k : ℕ) (x : ℝ) : edgeSum D a s (k+1) x = edgeSum D a s k x +
    (Th x (s + 2*(k+1:ℕ)*a) - Th x (s + 2*k*a) + (D (s + 2*k*a) x + D (s + 2*(k+1:ℕ)*a) x)) := by
  unfold edgeSum; rw [Finset.sum_range_succ]; ring

theorem edgeSum_harm {U : Set ℂ} (h0 : ∀ w ∈ U, w.re ≠ 0)
    (h : ∀ j ≤ n, HarmonicOnNhd (fun w : ℂ => D (s₀ + 2*j*a + w.im) w.re) U) {k : ℕ} (hk : k ≤ n) :
    HarmonicOnNhd (fun w : ℂ => edgeSum D a (s₀ + w.im) k w.re) U := by
  induction k with
  | zero => simp only [edgeSum_zero]; exact fun _ _ => harmonicAt_const _
  | succ k ih =>
    have hT : ∀ c : ℝ, HarmonicOnNhd (fun w : ℂ => Th w.re (s₀ + w.im + c)) U := fun c => by
      have k1 := (harm_Th (s₀ + c)).mono h0
      have e : ∀ y : ℝ, y + (s₀ + c) = s₀ + y + c := fun y => by ring
      simpa only [e] using k1
    have hd : ∀ j ≤ n, HarmonicOnNhd (fun w : ℂ => D (s₀ + w.im + 2*j*a) w.re) U := fun j hj => by
      simpa only [add_right_comm s₀ (2*(j:ℝ)*a)] using h j hj
    simp only [edgeSum_succ]
    exact fun w hw => (ih (by omega) w hw).add (((hT _ w hw).sub (hT _ w hw)).add
      ((hd k (by omega) w hw).add (hd (k+1) hk w hw)))

theorem edgeSum_cont {U : Set (ℝ × ℝ)} (h0 : ∀ p ∈ U, p.1 ≠ 0)
    (h : ∀ j ≤ n, ContinuousOn (fun p : ℝ × ℝ => D (s₀ + 2*j*a + p.2) p.1) U) {k : ℕ} (hk : k ≤ n) :
    ContinuousOn (fun p : ℝ × ℝ => edgeSum D a (s₀ + p.2) k p.1) U := by
  induction k with
  | zero => simp only [edgeSum_zero]; exact continuousOn_const
  | succ k ih =>
    have hT : ∀ c : ℝ, ContinuousOn (fun p : ℝ × ℝ => Th p.1 (s₀ + p.2 + c)) U := fun c => by
      have k1 := (harm_Th (s₀ + c)).continuousOn.comp pt_cont.continuousOn (s := U) fun p hp => by
        change (pt p.1 p.2).re ≠ 0
        rw [pt_re]; exact h0 p hp
      refine k1.congr fun p _ => ?_
      change _ = Th (pt p.1 p.2).re ((pt p.1 p.2).im + (s₀ + c))
      rw [pt_re, pt_im]; congr 1; ring
    have hd : ∀ j ≤ n, ContinuousOn (fun p : ℝ × ℝ => D (s₀ + p.2 + 2*j*a) p.1) U := fun j hj => by
      simpa only [add_right_comm s₀ (2*(j:ℝ)*a)] using h j hj
    simp only [edgeSum_succ]
    exact (ih (by omega)).add (((hT _).sub (hT _)).add ((hd k (by omega)).add (hd (k+1) hk)))

/-- One radius for n+1 heights. -/
theorem common_radius {P : ℕ → ℝ → Prop} (hP : ∀ j δ δ', P j δ → δ' ≤ δ → P j δ') (h : ∀ j ≤ n, ∃ δ : ℝ, 0 < δ ∧ P j δ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j ≤ n, P j δ := by
  induction n with
  | zero =>
    obtain ⟨δ, h0, h1⟩ := h 0 le_rfl
    exact ⟨δ, h0, fun j hj => by rwa [Nat.le_zero.1 hj]⟩
  | succ n ih =>
    obtain ⟨δ, h0, h1⟩ := ih fun j hj => h j (by omega)
    obtain ⟨δ', h0', h1'⟩ := h (n+1) le_rfl
    refine ⟨min δ δ', lt_min h0 h0', fun j hj => ?_⟩
    rcases Nat.lt_or_ge n j with h2 | h2
    · rw [show j = n+1 by omega]; exact hP _ _ _ h1' (min_le_right _ _)
    · exact hP _ _ _ (h1 j h2) (min_le_left _ _)

theorem edgeSum_local (h : ∀ j ≤ n, ∃ δ : ℝ, 0 < δ ∧ HarmLoc D (s₀ + 2*j*a) δ) : ∃ δ : ℝ, 0 < δ ∧ ∀ k ≤ n,
    ContinuousOn (fun p : ℝ × ℝ => edgeSum D a (s₀ + p.2) k p.1) {p | p.1 ≠ 0 ∧ |p.2| < δ} ∧
    HarmonicOnNhd (fun w : ℂ => edgeSum D a (s₀ + w.im) k w.re) {w | w.re ≠ 0 ∧ 0 < w.im ∧ w.im < δ} ∧
    HarmonicOnNhd (fun w : ℂ => edgeSum D a (s₀ + w.im) k w.re) {w | w.re ≠ 0 ∧ -δ < w.im ∧ w.im < 0} := by
  obtain ⟨δ, h0, h1⟩ := common_radius (P := fun j δ => HarmLoc D (s₀ + 2*j*a) δ) (fun _ _ _ k hδ => k.mono hδ) h
  refine ⟨δ, h0, fun k hk => ⟨edgeSum_cont (n := n) (fun p hp => ?_) (fun j hj => (h1 j hj).1.mono fun p hp => ?_) hk,
    edgeSum_harm (n := n) (fun w hw => ?_) (fun j hj => (h1 j hj).2.1.mono fun w hw => ?_) hk,
    edgeSum_harm (n := n) (fun w hw => ?_) (fun j hj => (h1 j hj).2.2.mono fun w hw => ?_) hk⟩⟩
  exacts [hp.1, hp.2, hw.1, hw.2, hw.1, hw.2]
end Sum

theorem edgeDiff_sum (ρ : ℕ → ℝ → ℝ) (s₀ y : ℝ) (k : ℕ) (x : ℝ) :
    edgeDiff α ρ (π + s₀ + y) k x = edgeSum (Dc α ρ) (π*α) (s₀ + y) k x := by
  have e : ∀ c : ℝ, π + s₀ + y + c - π = s₀ + y + c := fun c => by ring
  unfold edgeDiff edgeSum
  rw [add_assoc π s₀ y, add_assoc π (s₀ + y), log_sinh_Th, log_sinh_Th]
  simp only [← add_assoc, e]

theorem edg_sum (μ : Measure Cyl) (x s : ℝ) (k : ℕ) :
    edg α μ x s k - edg α μ x s 0 = edgeSum (fun s x => VP μ (s - π*α) x - VP μ (s + π*α) x) (π*α) s k x := by
  induction k with
  | zero => rw [edgeSum_zero, sub_self]
  | succ k ih =>
    have k1 := LP_adj α μ (s + 2*(k:ℝ)*(π*α)) x
    rw [show s + 2*(k:ℝ)*(π*α) + 2*(π*α) = s + 2*((k+1:ℕ):ℝ)*(π*α) by push_cast; ring] at k1
    rw [edgeSum_succ, ← ih]
    unfold edg
    linarith

/-- **13b_precision.tex:95-103, irrational angles, every z**: n+1 successive edges, none at the height π. -/
theorem edge_piecewise_irr (hL : IsLen α ⊤) (b z : ℝ) {s₀ : ℝ} {n : ℕ}
    (hs : ∀ j ≤ n, ((s₀ + 2 * j * (π*α) : ℝ) : Circ) ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ k ≤ n,
    ContinuousOn (fun p : ℝ × ℝ => edgeDiff α (rhoE ⊤ α b z) (π + s₀ + p.2) k p.1) {p | p.1 ≠ 0 ∧ |p.2| < δ} ∧
    HarmonicOnNhd (fun w : ℂ => edgeDiff α (rhoE ⊤ α b z) (π + s₀ + w.im) k w.re) {w | w.re ≠ 0 ∧ 0 < w.im ∧ w.im < δ} ∧
    HarmonicOnNhd (fun w : ℂ => edgeDiff α (rhoE ⊤ α b z) (π + s₀ + w.im) k w.re) {w | w.re ≠ 0 ∧ -δ < w.im ∧ w.im < 0} := by
  simp only [edgeDiff_sum]
  exact edgeSum_local fun j hj => diff_piecewise_irr hL b z (hs j hj)

/-- **13b_precision.tex:95-103, rational angles, every z.** -/
theorem edge_piecewise_rat (hJ : Complete α J) (b z s₀ : ℝ) (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ k ≤ n,
    ContinuousOn (fun p : ℝ × ℝ => edg α (cylE α b z) p.1 (s₀ + p.2) k - edg α (cylE α b z) p.1 (s₀ + p.2) 0)
      {p | p.1 ≠ 0 ∧ |p.2| < δ} ∧
    HarmonicOnNhd (fun w : ℂ => edg α (cylE α b z) w.re (s₀ + w.im) k - edg α (cylE α b z) w.re (s₀ + w.im) 0)
      {w | w.re ≠ 0 ∧ 0 < w.im ∧ w.im < δ} ∧
    HarmonicOnNhd (fun w : ℂ => edg α (cylE α b z) w.re (s₀ + w.im) k - edg α (cylE α b z) w.re (s₀ + w.im) 0)
      {w | w.re ≠ 0 ∧ -δ < w.im ∧ w.im < 0} := by
  simp only [edg_sum]
  refine edgeSum_local fun j _ => ?_
  obtain ⟨hc, δ, h0, h1⟩ := diff_piecewise_rat hJ b z (s₀ + 2*j*(π*α))
  exact ⟨δ, h0, (hc.comp (f := fun p : ℝ × ℝ => (p.1, s₀ + 2*j*(π*α) + p.2)) (by fun_prop)).continuousOn, h1⟩

end XXZ.AnnalsGibbs.TBA.Original

#print axioms XXZ.AnnalsGibbs.TBA.Original.RowForm.sides
#print axioms XXZ.AnnalsGibbs.TBA.Original.diff_piecewise_irr
#print axioms XXZ.AnnalsGibbs.TBA.Original.diff_piecewise_rat
#print axioms XXZ.AnnalsGibbs.TBA.Original.edge_piecewise_irr
#print axioms XXZ.AnnalsGibbs.TBA.Original.edge_piecewise_rat
