import Original56.RowsPlane

/-!
The jump of B_y at a tie for Δ = cos πα, 0 < α ≤ 1/2 (13b_precision.tex:91-102, 121-167).

At row r the edges -g', -t', t', g' come after 0, v, u+v, u+2v steps, and
B(x,y) = min(𝓛_{g'+y}, 𝓛_{-g'+y}) - max(𝓛_{t'+y}, 𝓛_{-t'+y}) is `tieW`.  The heights are π+πX with X = dG_r, σA_r, -σA_r, -dG_r.

* `DV_eq`: the differences of a continuous version D of 𝓛 are given near x₀ ≠ 0 by the formulas that hold almost everywhere.
* `KinkAt`, `FlatAt`: a height at which ∂_y𝒟 has the jump 2πj, and a pair of heights whose difference of 𝓛 is harmonic, zero on
  the real line and has the normal derivative e.
* `end_corner`, `flat_run`: these data at the end edges ±g' in terms of the row s at the end of the run q → s.
* `tie_jump`: [B_y]/2π = (ρ_r-T_r) + (Δρ-T_s), where Δρ = `dZ` is a particle density or a terminal difference.
* `tie_pos`: B > 0 for small y ≠ 0 implies B > 0 at y = 0, by Hopf's lemma (`Corner.pos`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Ang.Tie Har
open Axis (Cyl VC mC)
open Smooth (mulS mulC Decay)

/-- D(p + y/π, k, x) as a function of w = x + iy. -/
def edgeW (D : ℝ → ℕ → ℝ → ℝ) (p : ℝ) (k : ℕ) (w : ℂ) : ℝ := D (p + w.im / π) k w.re

/-- B(x,y) of 13b_precision.tex:131-134 at row r; the edges -g', -t', t', g' come after 0, v, u+v, u+2v steps. -/
def tieW (α : ℝ) (D : ℝ → ℕ → ℝ → ℝ) (r : ℕ) (w : ℂ) : ℝ :=
  min (edgeW D (offG α r) ((row α r).u + 2 * (row α r).v) w) (edgeW D (offG α r) 0 w) -
    max (edgeW D (offG α r) ((row α r).u + (row α r).v) w) (edgeW D (offG α r) (row α r).v w)

variable {α : ℝ} {Λ : ℕ∞} {J : ℕ}

/-- From almost every point to every point: the differences of D are continuous for x ≠ 0. -/
theorem DV_eq {μ : Measure Cyl} {U : Set ℝ} {G : ℝ → ℝ → Prop} {n : ℕ} {D : ℝ → ℕ → ℝ → ℝ} (hD : DV α μ U G n D) {p : ℝ}
    (hp : p ∈ U) {k₁ k₂ : ℕ} (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n) {x₀ : ℝ} (hx : x₀ ≠ 0) {f : ℂ → ℝ}
    (hf : ∀ᶠ w in 𝓝 (x₀ : ℂ), ContinuousAt f w) {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ᵐ q : ℝ × ℝ, q.2 ≠ 0 → |q.2| < δ →
      LP α μ (π * (p + 2 * k₁ * α) + q.2) q.1 - LP α μ (π * (p + 2 * k₂ * α) + q.2) q.1 = f (pt q.1 q.2)) :
    (fun w => edgeW D p k₁ w - edgeW D p k₂ w) =ᶠ[𝓝 (x₀ : ℂ)] f := by
  have hπ := Real.pi_ne_zero
  have a1 : ∀ᶠ w : ℂ in 𝓝 (x₀ : ℂ), p + w.im / π ∈ U ∧ w.re ≠ 0 ∧ |w.im| < δ := by
    have c1 : ContinuousAt (fun w : ℂ => p + w.im / π) (x₀ : ℂ) := by fun_prop
    have c2 : ContinuousAt (fun w : ℂ => w.re) (x₀ : ℂ) := by fun_prop
    have c3 : ContinuousAt (fun w : ℂ => |w.im|) (x₀ : ℂ) := by fun_prop
    exact (c1.eventually (hD.op.mem_nhds (by simpa using hp))).and
      ((c2.eventually_ne (by simpa using hx)).and (c3.eventually (gt_mem_nhds (by simpa using hδ))))
  have hc : ∀ w : ℂ, p + w.im / π ∈ U → w.re ≠ 0 → ∀ k ≤ n, ContinuousAt (edgeW D p k) w := fun w hU hw k hk => by
    have c := hD.cont _ hU k hk w.re (hD.good _ _ (good_of_ne hw _)) (good_of_ne hw _)
    exact ContinuousAt.comp (g := fun z : ℝ × ℝ => D z.1 k z.2) (f := fun w : ℂ => (p + w.im / π, w.re)) c (by fun_prop)
  have he' : ∀ᵐ y : ℝ, ∀ᵐ x : ℝ, y ≠ 0 → |y| < δ →
      LP α μ (π * (p + 2 * k₁ * α) + y) x - LP α μ (π * (p + 2 * k₂ * α) + y) x = f (pt x y) := by
    rw [Measure.volume_eq_prod] at he
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae he)
  have h0 : ∀ᵐ y : ℝ, y ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [eventually_eventually_nhds.2 a1, hf] with w hw1 hw2
  by_contra hne
  obtain ⟨hU, hw, -⟩ := hw1.self_of_nhds
  have h1 : ∀ᶠ v in 𝓝 w, edgeW D p k₁ v - edgeW D p k₂ v - f v ≠ 0 :=
    (((hc w hU hw k₁ h₁).sub (hc w hU hw k₂ h₂)).sub hw2).eventually_ne (sub_ne_zero.2 hne)
  have h2 : Tendsto (fun q : ℝ × ℝ => pt q.2 q.1) (𝓝 (w.im, w.re)) (𝓝 w) := by
    have h := (pt_cont.comp continuous_swap).tendsto (w.im, w.re)
    simpa only [Function.comp_def, Prod.swap, pt_eta] using h
  have h3 := (h2.eventually (h1.and hw1)).curry_nhds
  obtain ⟨y, hy1, hy2, hy3⟩ :=
    (h3.and_frequently (mem_closure_iff_frequently.1 (Measure.dense_of_ae (he'.and h0) w.im))).exists
  have hyU := hy1.self_of_nhds.2.1
  have hyδ := hy1.self_of_nhds.2.2.2
  simp only [pt_im] at hyU hyδ
  obtain ⟨c, hc'⟩ := hD.ae _ hyU
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ := (hy1.and_frequently
    (mem_closure_iff_frequently.1 (Measure.dense_of_ae (hy2.and ((hc' k₁ h₁).and (hc' k₂ h₂))) w.re))).exists
  refine hx1.1 ?_
  have e : ∀ k : ℕ, π * (p + y / π + 2 * k * α) = π * (p + 2 * k * α) + y := fun k => by field_simp; ring
  rw [e] at hx3 hx4
  rw [← hx2 hy3 hyδ]
  unfold edgeW
  rw [pt_im, pt_re, hx3, hx4]; ring

/-! ### Heights with a jump and pairs of heights -/

/-- 𝒟 at the height π+πX is continuous near x₀, harmonic off the line, and the jump of its normal derivative at x₀ is 2πj. -/
def KinkAt (α : ℝ) (μ : Measure Cyl) (X x₀ j : ℝ) : Prop :=
  ∃ (f : ℂ → ℝ) (P M δ : ℝ), 0 < δ ∧ Corner f x₀ P M ∧ P - M = 2 * π * j ∧
  ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 → |p.2| < δ → DP α μ (π * X + p.2) p.1 = f (pt p.1 p.2)

/-- 𝓛 at π+πX+y minus 𝓛 at π+πX'+y is harmonic near x₀ and zero at y = 0, with the normal derivative e at x₀. -/
def FlatAt (α : ℝ) (μ : Measure Cyl) (X X' x₀ e : ℝ) : Prop := ∃ (g : ℂ → ℝ) (δ : ℝ), 0 < δ ∧ Flat g x₀ e ∧
  ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 → |p.2| < δ → LP α μ (π * X + p.2) p.1 - LP α μ (π * X' + p.2) p.1 = g (pt p.1 p.2)

theorem FlatAt.symm {μ : Measure Cyl} {X X' x₀ e : ℝ} (h : FlatAt α μ X X' x₀ e) : FlatAt α μ X' X x₀ (-e) := by
  obtain ⟨g, δ, hδ, hg, he⟩ := h
  refine ⟨_, δ, hδ, hg.neg, ?_⟩
  filter_upwards [he] with p hp h1 h2
  rw [← hp h1 h2]; ring

theorem LP_off {μ : Measure Cyl} {q X : ℝ} {m : ℤ} (h : q = X + 2 * m) (y x : ℝ) :
    LP α μ (π * q + y) x = LP α μ (π * X + y) x := by
  rw [h, ← LP_per μ (π * X + y) m]; congr 1; ring

/-- The difference of D at two edges with a flat difference of 𝓛. -/
theorem FlatAt.edge {μ : Measure Cyl} {U : Set ℝ} {G : ℝ → ℝ → Prop} {n : ℕ} {D : ℝ → ℕ → ℝ → ℝ} (hD : DV α μ U G n D)
    {p : ℝ} (hp : p ∈ U) {k₁ k₂ : ℕ} (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n) {x₀ : ℝ} (hx : x₀ ≠ 0) {X X' e : ℝ} (h : FlatAt α μ X X' x₀ e)
    {m₁ m₂ : ℤ} (e₁ : p + 2 * k₁ * α = X + 2 * m₁) (e₂ : p + 2 * k₂ * α = X' + 2 * m₂) :
    Flat (fun w => edgeW D p k₁ w - edgeW D p k₂ w) x₀ e := by
  obtain ⟨g, δ, hδ, hg, he⟩ := h
  obtain ⟨_, c⟩ := Corner.of_harmonic hg.harm
  refine hg.of_eq (DV_eq hD hp h₁ h₂ hx c.cont hδ ?_)
  filter_upwards [he] with q hq h1 h2
  rw [LP_off e₁, LP_off e₂, hq h1 h2]

section Heights
variable (hL : IsLen α Λ) (b z : ℝ) {μ : Measure Cyl} (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Ang.hE Λ α b z) μ r)
include hL hR

/-- (5.29) at the exit t_r of a row with a successor. -/
theorem exit_corner {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) < Λ) (x₀ : ℝ) :
    KinkAt α μ (-((row α r).σ * (row α r).A)) x₀ (rhoE Λ α b z r x₀) := by
  have h4 := hL.succ_le h2
  have hc := mul_pos Real.pi_pos (row_data hL (show 1 ≤ r+1 by omega) h4).1
  have e := hL.eq_len
  subst e
  obtain ⟨I, hI1, hI⟩ := Bridge.Steps.exists_lengths hL.pos hL.le_half b z
  obtain ⟨f, hf, he⟩ := exit_kink hL.pos hL.le_half b z hI1 hI h1 h2
  obtain ⟨P, M, c, hj⟩ := hf.corner hc x₀
  refine ⟨f, P, M, _, hc, c, hj, ?_⟩
  filter_upwards [Bridge.Steps.exit_ae hL.pos hL.le_half b z hI1 hI hR] with p hp h5 h6
  rw [he _ _ h5 h6, ← hp r h1 h2 h5 h6]
  unfold DP VP tU
  congr 3 <;> ring

/-- 𝒟 is harmonic at the height zero. -/
theorem zero_corner (h1 : ((1:ℕ):ℕ∞) ≤ Λ) (x₀ : ℝ) : KinkAt α μ (-1) x₀ 0 := by
  have hα := mul_pos Real.pi_pos hL.pos
  have k := (exists_I hL b z le_rfl h1).1 (x₀ : ℂ) (show |(x₀ : ℂ).im| < _ by rw [Complex.ofReal_im, abs_zero]; exact hα)
  obtain ⟨e, c⟩ := Corner.of_harmonic k.neg
  refine ⟨_, e, e, _, hα, c, by ring, ?_⟩
  filter_upwards [zero_ae hL hR] with p hp _ h6
  rw [show π * -1 + p.2 = p.2 - π by ring, hp h6]
  simp only [Pi.neg_apply, pt_re, pt_im]

/-- V(g'-a+y) - V(t'+a+y) is harmonic (13b_precision.tex:148-150). -/
theorem across_at {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (x₀ : ℝ) : ∃ (K : ℂ → ℝ) (δ : ℝ), 0 < δ ∧ HarmonicAt K (x₀ : ℂ) ∧
    ∀ᵐ p : ℝ × ℝ, |p.2| < δ → VP μ (π * -dG α r + p.2 - π*α) p.1 - VP μ (π * -((row α r).σ * (row α r).A) + p.2 + π*α) p.1 =
      K (pt p.1 p.2) := by
  rcases Nat.eq_zero_or_pos r with rfl | h1
  · refine ⟨fun _ => 0, 1, one_pos, harmonicAt_const _, Eventually.of_forall fun p _ => ?_⟩
    have e1 : dG α 0 = 1 * (1 - 2 * α) := rfl
    have e2 : (row α 0).σ * (row α 0).A = 1 * 1 := rfl
    rw [e1, e2, sub_eq_zero]; congr 1; ring
  · have h3 := (lt_of_succ h).le
    have hc := mul_pos Real.pi_pos (row_data hL h1 h3).1
    have b1 := (shift_lt hL h1 h3 (y := 0) (by rwa [abs_zero])).1
    rw [zero_sub] at b1
    refine ⟨_, _, hc, harm_height_at (harm_UV hL b z h1 h3).2 b1 x₀, ?_⟩
    filter_upwards [across_ae hL hR h1 h3] with p hp hy
    have hd : (row α r).d = (row α r).A - (row α r).c := rfl
    rw [pt_re, pt_im, ← sub_eq_add_neg, ← hp hy, hd]
    unfold dG
    congr 2 <;> ring

/-- The difference of 𝓛 at the heights π ± πσA for every row. -/
theorem flat_row {s : ℕ} (h1 : 1 ≤ s) (h2 : (s:ℕ∞) ≤ Λ) {x₀ : ℝ} (hx : x₀ ≠ 0) :
    FlatAt α μ ((row α s).σ * (row α s).A) (-((row α s).σ * (row α s).A)) x₀ (-(2 * π * (row α s).σ * TE α b z s x₀)) := by
  rcases h2.lt_or_eq with h3 | h3
  · have h4 := hL.succ_le h3
    refine ⟨_, _, mul_pos Real.pi_pos (row_data hL (show 1 ≤ s+1 by omega) h4).1, flat_ordinary hL b z h1 h4 hx, ?_⟩
    filter_upwards [psO_ae hL hR h1 h4] with p hp _ hy
    rw [mul_neg, hp hy, pt_re, pt_im]
  · subst h3
    have hJ := IsLen.complete hL
    refine ⟨_, _, mul_pos Real.pi_pos (row_data hL h1 le_rfl).1, flat_terminal hJ b z hx, ?_⟩
    filter_upwards [psT_ae hJ hR] with p hp _ hy
    rw [mul_neg, hp hy, pt_re, pt_im]

/-- The exit and the entrance of the terminal pair. -/
theorem pair_corner (hΛ : Λ = J) (x₀ : ℝ) :
    KinkAt α μ (-((row α J).σ * (row α J).A)) x₀ (rhoE Λ α b z J x₀ - tauE Λ α b z x₀) ∧
      KinkAt α μ ((row α J).σ * (row α J).A) x₀ (tauE Λ α b z x₀ - rhoE Λ α b z J x₀) := by
  subst hΛ
  have hJ := IsLen.complete hL
  obtain ⟨hc, -, hA, -⟩ := row_data hL hJ.one_le le_rfl
  rw [hJ.d_last, add_zero] at hA
  have hπc := mul_pos Real.pi_pos hc
  obtain ⟨f, hf, he⟩ := pair_kink hJ b z
  obtain ⟨P, M, c, hj⟩ := hf.corner hπc x₀
  have c0 : |(0:ℝ)| < π * (row α J).c := by rwa [abs_zero]
  obtain ⟨hU, hV⟩ := harm_UV hL b z hJ.one_le le_rfl
  obtain ⟨e, c'⟩ := Corner.of_harmonic ((harm_height_at hU c0 x₀).add (harm_height_at hV (by rwa [hA]) x₀))
  constructor
  · refine ⟨f, P, M, _, hπc, c, hj, ?_⟩
    filter_upwards [pair_ae hJ hR] with p hp h5 h6
    rw [he _ _ h5 h6, ← hp h5 h6]
    congr 1; ring
  · refine ⟨_, _, _, _, hπc, c'.add (c.const_mul (-1)), by linear_combination -hj, ?_⟩
    filter_upwards [pair_ae hJ hR, pair_sum_ae hJ hR] with p hp hs h5 h6
    have h7 := hs h6
    rw [hp h5 h6] at h7
    simp only [Pi.add_apply, pt_re, pt_im, add_zero]
    rw [he _ _ h5 h6, show π * ((row α J).σ * (row α J).A) + p.2 = p.2 + (row α J).σ * π * (row α J).A by ring]
    linear_combination h7
end Heights

/-! ### The end edges -/

open Classical in
/-- M_{g'-a} - M_{g'+a} at the end of the run q → s: a particle density or a difference of the two terminal ones. -/
def dZ (α : ℝ) (Λ : ℕ∞) (b z : ℝ) (q s : ℕ) (x : ℝ) : ℝ :=
  if (row α s).σ = (row α q).σ then rhoE Λ α b z s x - (if Λ = s then tauE Λ α b z x else 0)
  else tauE Λ α b z x - rhoE Λ α b z s x

theorem rho_lt (hL : IsLen α Λ) (b z : ℝ) {s : ℕ} (h1 : 1 ≤ s) (h2 : (s:ℕ∞) ≤ Λ) (x : ℝ) : rhoE Λ α b z s x < TE α b z s x :=
  mul_lt_of_lt_one_right (eq_pos hL b z s h1 h2 x).1 (thE_mem Λ α b z s x).2

theorem tau_mem (hL : IsLen α Λ) (b z : ℝ) {s : ℕ} (h : Λ = s) (x : ℝ) : 0 < tauE Λ α b z x ∧ tauE Λ α b z x < TE α b z s x := by
  subst h
  have hT := (eq_pos hL b z s (hL.last s rfl).1 le_rfl x).1
  exact ⟨mul_pos hT (thm_mem _ _ _ _).1, mul_lt_of_lt_one_right hT (thm_mem _ _ _ _).2⟩

/-- 13b_precision.tex:158-160: the end difference is less than T_Z. -/
theorem dZ_le (hL : IsLen α Λ) (b z : ℝ) {q s : ℕ} (h1 : 1 ≤ q) (h : Run α Λ q s) (x : ℝ) : dZ α Λ b z q s x < TE α b z s x := by
  have h2 : 1 ≤ s := h1.trans h.lt.le
  have h3 := rho_lt hL b z h2 h.le x
  unfold dZ
  split_ifs with h4 h5
  · linarith [(tau_mem hL b z h5 x).1]
  · linarith
  · rcases h.fin with h5 | h5
    · exact absurd h5.1 h4
    · linarith [(tau_mem hL b z h5.1 x).2, (eq_pos hL b z s h2 h.le x).2]

section Jump
variable (hL : IsLen α Λ) (b z : ℝ) {μ : Measure Cyl} (hμ : μ.map reflCyl = μ)
  (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Ang.hE Λ α b z) μ r)

section
include hL hR

/-- The jump of ∂_y𝒟 at the end edge g' of a run. -/
theorem end_corner {r s : ℕ} (h : Run α Λ (r+1) s) (x₀ : ℝ) : KinkAt α μ (-dG α r) x₀ (dZ α Λ b z (r+1) s x₀) := by
  have h1 : 1 ≤ s := by have := h.lt; omega
  rw [dG_next, ← h.A_eq]
  by_cases h4 : (row α s).σ = (row α (r+1)).σ
  · unfold dZ
    rw [ite_eq_left h4, ← h4]
    by_cases h5 : Λ = s
    · rw [ite_eq_left h5]; exact (pair_corner hL b z hR h5 x₀).1
    · rw [ite_eq_right h5, sub_zero]; exact exit_corner hL b z hR h1 (lt_of_le_of_ne h.le (Ne.symm h5)) x₀
  · rcases h.fin with h5 | h5
    · exact absurd h5.1 h4
    · unfold dZ
      rw [ite_eq_right h4, ← neg_mul, ← h5.2.1]
      exact (pair_corner hL b z hR h5.1 x₀).2

/-- The normal derivative of the difference at the two end edges has the absolute value 2πT_s. -/
theorem flat_run {r s : ℕ} (h : Run α Λ (r+1) s) {x₀ : ℝ} (hx : x₀ ≠ 0) :
    ∃ e, FlatAt α μ (-dG α r) (dG α r) x₀ e ∧ |e| = 2 * π * TE α b z s x₀ := by
  have h1 : 1 ≤ s := by have := h.lt; omega
  have hf := flat_row hL b z hR h1 h.le hx
  have hT := (eq_pos hL b z s h1 h.le x₀).1
  have ha : |-(2 * π * (row α s).σ * TE α b z s x₀)| = 2 * π * TE α b z s x₀ := by
    have h0 : 0 < 2 * π * TE α b z s x₀ := by positivity
    rw [abs_neg, show 2 * π * (row α s).σ * TE α b z s x₀ = (row α s).σ * (2 * π * TE α b z s x₀) by ring, sg_abs', abs_of_pos h0]
  rw [dG_next, ← h.A_eq]
  have h2 : (row α s).σ = (row α (r+1)).σ ∨ (row α s).σ = -(row α (r+1)).σ := h.fin.imp (fun h => h.1) fun h => h.2.1
  rcases h2 with h3 | h3
  · exact ⟨_, h3 ▸ hf.symm, by rw [← h3, abs_neg, ha]⟩
  · refine ⟨_, ?_, ha⟩
    have h4 : (row α (r+1)).σ = -(row α s).σ := by rw [h3, neg_neg]
    rw [h4, neg_mul, neg_neg]
    exact hf
end

variable {U : Set ℝ} {G : ℝ → ℝ → Prop} {n : ℕ} {D : ℝ → ℕ → ℝ → ℝ} (hD : DV α μ U G n D)

section
include hL hR hD

/-- The corner of B at the tie from the jumps at the edges t', g' and the normal derivative e at the end edges. -/
theorem tie_main {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (hn : (row α r).u + 2 * (row α r).v ≤ n) (hU : offG α r ∈ U)
    {x₀ : ℝ} (hx : x₀ ≠ 0)
    {j e : ℝ} (hj : KinkAt α μ (-dG α r) x₀ j) (he : FlatAt α μ (-dG α r) (dG α r) x₀ e) :
    ∃ P M : ℝ, Corner (tieW α D r) x₀ P M ∧
      P - M = 2 * π * ((if r = 0 then 0 else rhoE Λ α b z r x₀ - TE α b z r x₀) + j) - |e| := by
  obtain ⟨n₀, n₁, n₂, n₃, s0, s1, s2, s3⟩ := steps_tie hL h
  have hZ := he.edge hD hU hn (Nat.zero_le n) hx s3 (m₂ := n₀) (by rw [Nat.cast_zero, mul_zero, zero_mul, add_zero]; exact s0)
  -- the difference at the edges ±t'
  have hUU : ∃ jU eU, KinkAt α μ (-((row α r).σ * (row α r).A)) x₀ jU ∧
      Flat (fun w => edgeW D (offG α r) ((row α r).u + (row α r).v) w - edgeW D (offG α r) (row α r).v w) x₀ eU ∧
      2 * π * jU - |eU| = 2 * π * (if r = 0 then 0 else rhoE Λ α b z r x₀ - TE α b z r x₀) := by
    rcases Nat.eq_zero_or_pos r with rfl | h1
    · refine ⟨0, 0, ?_, ?_, by simp⟩
      · have e2 : (row α 0).σ * (row α 0).A = 1 := show (1:ℝ) * 1 = 1 from one_mul 1
        rw [e2]; exact zero_corner hL b z hR h x₀
      · refine (Flat.null x₀).of_eq (Eventually.of_forall fun w => ?_)
        show edgeW D (offG α 0) 1 w - edgeW D (offG α 0) 1 w = 0
        exact sub_self _
    · have h3 := lt_of_succ h
      have hT := (eq_pos hL b z r h1 h3.le x₀).1
      have h0 : 0 < 2 * π * TE α b z r x₀ := by positivity
      refine ⟨_, _, exit_corner hL b z hR h1 h3 x₀,
        (flat_row hL b z hR h1 h3.le hx).symm.edge hD hU (by omega) (by omega) hx s2 s1, ?_⟩
      rw [ite_eq_right (by omega : ¬ r = 0), neg_neg,
        show 2 * π * (row α r).σ * TE α b z r x₀ = (row α r).σ * (2 * π * TE α b z r x₀) by ring, sg_abs', abs_of_pos h0]
      ring
  obtain ⟨jU, eU, ⟨f, P, M, δ, hδ, hf, hfj, hfe⟩, hFU, hjU⟩ := hUU
  obtain ⟨f', P', M', δ', hδ', hf', hfj', hfe'⟩ := hj
  obtain ⟨K, δ₁, hδ₁, hK, hKe⟩ := across_at hL b z hR h x₀
  obtain ⟨t, ht⟩ := Corner.of_harmonic ((harm_Th_at hx (π * -dG α r)).sub (harm_Th_at hx (π * -((row α r).σ * (row α r).A))))
  obtain ⟨k, hk⟩ := Corner.of_harmonic hK
  have hC := ((ht.add hf).add hf').add (hk.const_mul (-2))
  have hL13 := hC.congr (DV_eq hD hU hn (show (row α r).u + (row α r).v ≤ n by omega) hx hC.cont
    (lt_min hδ (lt_min hδ' hδ₁)) (by
      filter_upwards [hfe, hfe', hKe] with p h1 h2 h3 h4 h5
      obtain ⟨h6, h7⟩ := lt_min_iff.1 h5
      obtain ⟨h7, h8⟩ := lt_min_iff.1 h7
      rw [LP_off s3, LP_off s2, ← h1 h4 h6, ← h2 h4 h7, ← h3 h8]
      simp only [Pi.sub_apply, pt_re, pt_im]
      unfold LP DP
      rw [add_comm p.2, add_comm p.2]
      ring))
  obtain ⟨P₁, M₁, c, hc⟩ := tie_corner hL13 hZ hFU
  exact ⟨P₁, M₁, c, by linear_combination hc + hfj + hfj' + hjU⟩

end

include hL hμ hR hD

/-- **The jump of B_y** (13b_precision.tex:151-161).  The bracket M_{t'-a} - M_{t'+a} of the line measures
is inserted as ρ_r, and as 0 for the length two (r = 0); M_{g'-a} - M_{g'+a} is inserted as `dZ`, s is the row of the exit g'. -/
theorem tie_jump {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (hn : (row α r).u + 2 * (row α r).v ≤ n) (hU : offG α r ∈ U)
    {x₀ : ℝ} (hx : x₀ ≠ 0) :
    ∃ P M : ℝ, Corner (tieW α D r) x₀ P M ∧
      (((r+1:ℕ):ℕ∞) = Λ → (P - M) / (2*π) = if r = 0 then 0 else rhoE Λ α b z r x₀ - TE α b z r x₀) ∧
      ∀ s : ℕ, Run α Λ (r+1) s → (P - M) / (2*π) =
        (if r = 0 then 0 else rhoE Λ α b z r x₀ - TE α b z r x₀) + (dZ α Λ b z (r+1) s x₀ - TE α b z s x₀) := by
  have hπ : 2 * π ≠ 0 := by positivity
  have key : ∀ s : ℕ, Run α Λ (r+1) s → ∃ P M : ℝ, Corner (tieW α D r) x₀ P M ∧ (P - M) / (2*π) =
      (if r = 0 then 0 else rhoE Λ α b z r x₀ - TE α b z r x₀) + (dZ α Λ b z (r+1) s x₀ - TE α b z s x₀) := fun s hs => by
    obtain ⟨e, he, ha⟩ := flat_run hL b z hR hs hx
    obtain ⟨P, M, c, hc⟩ := tie_main hL b z hR hD h hn hU hx (end_corner hL b z hR hs x₀) he
    refine ⟨P, M, c, ?_⟩
    rw [hc, ha, div_eq_iff hπ]; ring
  rcases h.lt_or_eq with h1 | h1
  · obtain ⟨s, hs⟩ := run_exists hL (Nat.le_add_left 1 r) h1
    obtain ⟨P, M, c, -⟩ := key s hs
    refine ⟨P, M, c, fun h2 => absurd h2 h1.ne, fun s' hs' => ?_⟩
    obtain ⟨P', M', c', hj⟩ := key s' hs'
    obtain ⟨e1, e2⟩ := c.unique c'
    rw [e1, e2, hj]
  · subst h1
    have hJ := IsLen.complete hL
    have h0 : dG α r = 0 := by rw [dG_next, hJ.d_last, mul_zero]
    have hc := mul_pos Real.pi_pos (row_data hL hJ.one_le le_rfl).1
    obtain ⟨e, c0⟩ := Corner.of_harmonic (harm_height_at (exists_I hL b z hJ.one_le le_rfl).1 (C := 0) (by rwa [abs_zero]) x₀)
    have k0 : KinkAt α μ (-dG α r) x₀ 0 := by
      refine ⟨_, e, e, _, hc, c0, by ring, ?_⟩
      filter_upwards [top_ae hJ hR] with p hp _ hy
      rw [h0, neg_zero, mul_zero, zero_add, hp hy, pt_re, pt_im, add_zero]
    have f0 : FlatAt α μ (-dG α r) (dG α r) x₀ 0 := by
      refine ⟨_, 1, one_pos, Flat.null x₀, Eventually.of_forall fun p _ _ => ?_⟩
      rw [h0, neg_zero, sub_self]
    obtain ⟨P, M, c, hj⟩ := tie_main hL b z hR hD h hn hU hx k0 f0
    refine ⟨P, M, c, fun _ => ?_, fun s hs => ?_⟩
    · rw [hj, div_eq_iff hπ, abs_zero]; ring
    · have h2 : s ≤ r + 1 := by exact_mod_cast hs.le
      exact absurd hs.lt (by omega)

/-- **B > 0 at the tie** (13b_precision.tex:161-166). -/
theorem tie_pos {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (hn : (row α r).u + 2 * (row α r).v ≤ n) (hU : offG α r ∈ U) {x₀ : ℝ} (hx : x₀ ≠ 0)
    (hoff : ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < tieW α D r w) : 0 < tieW α D r x₀ := by
  obtain ⟨P, M, c, h1, h2⟩ := tie_jump hL b z hμ hR hD h hn hU hx
  have hu : (if r = 0 then 0 else rhoE Λ α b z r x₀ - TE α b z r x₀) ≤ 0 := by
    split_ifs with h0
    · exact le_rfl
    · linarith [rho_lt hL b z (show 1 ≤ r by omega) (lt_of_succ h).le x₀]
  refine c.pos ?_ hoff
  have hj : (P - M) / (2*π) ≤ 0 := by
    rcases h.lt_or_eq with h3 | h3
    · obtain ⟨s, hs⟩ := run_exists hL (Nat.le_add_left 1 r) h3
      rw [h2 s hs]
      linarith [dZ_le hL b z (Nat.le_add_left 1 r) hs x₀]
    · rw [h1 h3]; exact hu
  have := (div_le_iff₀ (by positivity : 0 < 2*π)).1 hj
  linarith
end Jump

end XXZ.AnnalsGibbs.TBA.Original

#print axioms XXZ.AnnalsGibbs.TBA.Original.DV_eq
#print axioms XXZ.AnnalsGibbs.TBA.Original.dZ_le
#print axioms XXZ.AnnalsGibbs.TBA.Original.tie_jump
#print axioms XXZ.AnnalsGibbs.TBA.Original.tie_pos
