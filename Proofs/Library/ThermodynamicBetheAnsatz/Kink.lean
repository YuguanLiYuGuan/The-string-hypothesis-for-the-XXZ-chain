import AnnalsGibbs.ClaudeTBAStrJ
import AnnalsGibbs.ClaudeTBADet
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
The measures on the lines at rational angles (13_matching.tex, "Determination of the line measures").  The relations (5.3) of all
rows determine S(θ-a) - S(θ+a) for every phase θ, and this difference is the same for the strings.  Hence the difference of the
two line measures is constant on the orbits of the rotation by 2a.  The potential near the phase π - a, that is (5.27), fixes it
on the two orbits that contain the vertices of the strings.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Species Raw

variable {α : ℝ} {J : ℕ} {Λ : ℕ∞} {H T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {μ : Measure Cyl}

/-! ### Relations for S -/

theorem ae_swap2 {P : ℝ × ℝ → Prop} (h : ∀ᵐ p, P p) : ∀ᵐ y : ℝ, ∀ᵐ x : ℝ, P (x, y) := by
  rw [Measure.volume_eq_prod] at h
  have h1 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h1

theorem SS_real_cont (q : ℝ) (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] (a : ℝ) :
    Continuous fun y : ℝ => SS q m ((π + (y + a) : ℝ) : Circ) :=
  (SS_cont q m).comp ((AddCircle.continuous_mk' (2*π)).comp (by fun_prop))

/-- A difference of potentials given by an inverse transform, as a relation for S at every height of the closed strip. -/
theorem SS_of_mulS [IsFiniteMeasure μ] {a₁ a₂ b : ℝ} {Φ : ℝ → ℂ} (hb : 0 < b) (hd : Decay b Φ) (hc : Continuous Φ)
    (h : ∀ᵐ p : ℝ × ℝ, |p.2| < b → ((VP μ (p.2 + a₁) p.1 - VP μ (p.2 + a₂) p.1 : ℝ) : ℂ) = mulS Φ p.2 p.1)
    {q : ℝ} (hq : q ≠ 0) {y : ℝ} (hy : |y| ≤ b) :
    SS q (mC μ) ((π + (y + a₁) : ℝ) : Circ) - SS q (mC μ) ((π + (y + a₂) : ℝ) : Circ) = -(Real.sinh (q * y) : ℂ) * Φ q := by
  have hπ := Real.pi_pos
  have h1 : ∀ᵐ y : ℝ, |y| < b → SS q (mC μ) ((π + (y + a₁) : ℝ) : Circ) - SS q (mC μ) ((π + (y + a₂) : ℝ) : Circ) =
      -(Real.sinh (q * y) : ℂ) * Φ q := by
    filter_upwards [ae_swap2 h] with y h2 hy
    obtain ⟨i1, i2⟩ := VC_tr μ ((π + (y + a₁) : ℝ) : Circ) ((π + (y + a₂) : ℝ) : Circ)
    have h3 := ft_of_inverse (G := fun κ => ((π * shc y κ : ℝ) : ℂ) * Φ κ) i1 (mulS_int0 hd hy.le)
      (h2.mono fun x hx => hx hy) (q := q)
      ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul (shc_cont hq y))).mul hc.continuousAt)
    rw [i2 q hq] at h3
    beta_reduce at h3
    unfold shc at h3
    rw [ite_eq_right hq] at h3
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    push_cast at h3 ⊢
    field_simp at h3
    linear_combination -h3
  have c1 := (SS_real_cont q (mC μ) a₁).sub (SS_real_cont q (mC μ) a₂)
  have c2 : Continuous fun y : ℝ => -(Real.sinh (q * y) : ℂ) * Φ q := by fun_prop
  have h2 : EqOn (fun y : ℝ => SS q (mC μ) ((π + (y + a₁) : ℝ) : Circ) - SS q (mC μ) ((π + (y + a₂) : ℝ) : Circ))
      (fun y : ℝ => -(Real.sinh (q * y) : ℂ) * Φ q) (Ioo (-b) b) := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ)) ?_ isOpen_Ioo c1.continuousOn c2.continuousOn
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    filter_upwards [h1] with y hy hy2
    exact hy (abs_lt.2 hy2)
  have h3 := h2.closure c1 c2
  rw [closure_Ioo (by linarith)] at h3
  exact h3 (abs_le.1 hy)

/-- S(s-a) - S(s+a) = -comb(s) for s in the interval of the row r+1. -/
theorem off_SS [IsFiniteMeasure μ] (hL : IsLen α Λ) (hD : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ r) {r : ℕ}
    (hΛ : ((r+1:ℕ):ℕ∞) ≤ Λ) {s : ℝ} (h1 : π * (row α (r+1)).A < s) (h2 : s < π * ((row α (r+1)).A + (row α (r+1)).c))
    {q : ℝ} (hq : q ≠ 0) :
    SS q (mC μ) ((π + (s - π*α) : ℝ) : Circ) - SS q (mC μ) ((π + (s + π*α) : ℝ) : Circ) = -comb α (hh H q) q s (r+1) := by
  have hπ := Real.pi_pos
  have hU := uRow hL hD r hΛ
  have hd := hD (r+1) (by omega) hΛ
  have hc := mul_pos hπ (hL.c_pos (show 1 ≤ r+1 by omega) hΛ)
  have hcA := mul_le_mul_of_nonneg_left ((hL.adm (show 1 ≤ r+1 by omega) hΛ).inv (r+1) le_rfl).c_le hπ.le
  rw [mul_add] at h2
  have b1 : |s - π * (row α (r+1)).A| ≤ π * (row α (r+1)).c := by rw [abs_le]; constructor <;> linarith
  have b2 : |s - π * (row α (r+1)).c| ≤ π * (row α (r+1)).A := by rw [abs_le]; constructor <;> linarith
  have b3 : |s - π * ((row α (r+1)).A + (row α (r+1)).c)| ≤ π * (row α (r+1)).c := by
    rw [abs_le, mul_add]; constructor <;> linarith
  have e1 := SS_of_mulS (a₁ := -((row α (r+1)).σ * π * (row α (r+1)).A) - π*α) (a₂ := (row α (r+1)).σ * π * (row α (r+1)).A + π*α)
    hc hU.dU hU.cU (hU.eU.mono fun p hp hy => by
      rw [← hp hy, ← add_assoc, show p.2 + (-((row α (r+1)).σ * π * (row α (r+1)).A) - π*α) =
        p.2 - (row α (r+1)).σ * π * (row α (r+1)).A - π*α by ring]) hq b1
  have e2 := SS_of_mulS (a₁ := (row α (r+1)).σ * π * (row α (r+1)).c - π*α) (a₂ := -((row α (r+1)).σ * π * (row α (r+1)).c) + π*α)
    (hc.trans_le hcA) hU.dV hU.cV (hU.eV.mono fun p hp hy => by
      rw [← hp hy, ← add_sub_assoc, show p.2 + (-((row α (r+1)).σ * π * (row α (r+1)).c) + π*α) =
        p.2 - (row α (r+1)).σ * π * (row α (r+1)).c + π*α by ring]) hq b2
  have e3 := SS_of_mulS (a₁ := -((row α (r+1)).σ * π * (row α (r+1)).d) - π*α) (a₂ := (row α (r+1)).σ * π * (row α (r+1)).d + π*α)
    hc hd.dD hd.cD (hd.eD.mono fun p hp hy => by
      rw [← hp hy, ← add_assoc, show p.2 + (-((row α (r+1)).σ * π * (row α (r+1)).d) - π*α) =
        p.2 - (row α (r+1)).σ * π * (row α (r+1)).d - π*α by ring]) hq b3
  have e4 : -comb α (hh H q) q s (r+1) = -(Real.sinh (q * (s - π * (row α (r+1)).A)) : ℂ) * XUh α H (r+1) q +
      -(Real.sinh (q * (s - π * (row α (r+1)).c)) : ℂ) * XVh α H (r+1) q -
        -(Real.sinh (q * (s - π * ((row α (r+1)).A + (row α (r+1)).c))) : ℂ) * XDh α H (r+1) q := by
    unfold comb XUh XVh XDh; ring
  rw [e4, ← e1, ← e2, ← e3]
  rcases Plane.sg_cases α (r+1) with hσ | hσ <;> rw [hσ]
  · rw [show s - π * (row α (r+1)).A + (1 * π * (row α (r+1)).A + π*α) = s + π*α by ring,
      show s - π * (row α (r+1)).c + (1 * π * (row α (r+1)).c - π*α) = s - π*α by ring,
      show s - π * ((row α (r+1)).A + (row α (r+1)).c) + (-(1 * π * (row α (r+1)).d) - π*α) =
        s - π * (row α (r+1)).A + (-(1 * π * (row α (r+1)).A) - π*α) by unfold Step.d; ring,
      show s - π * ((row α (r+1)).A + (row α (r+1)).c) + (1 * π * (row α (r+1)).d + π*α) =
        s - π * (row α (r+1)).c + (-(1 * π * (row α (r+1)).c) + π*α) by unfold Step.d; ring]
    ring
  · rw [show s - π * (row α (r+1)).A + (-((-1) * π * (row α (r+1)).A) - π*α) = s - π*α by ring,
      show s - π * (row α (r+1)).c + (-((-1) * π * (row α (r+1)).c) + π*α) = s + π*α by ring,
      show s - π * ((row α (r+1)).A + (row α (r+1)).c) + (-((-1) * π * (row α (r+1)).d) - π*α) =
        s - π * (row α (r+1)).c + ((-1) * π * (row α (r+1)).c - π*α) by unfold Step.d; ring,
      show s - π * ((row α (r+1)).A + (row α (r+1)).c) + ((-1) * π * (row α (r+1)).d + π*α) =
        s - π * (row α (r+1)).A + ((-1) * π * (row α (r+1)).A + π*α) by unfold Step.d; ring]
    ring

/-! ### The comparison with the strings -/

section Comp
local notation "ℋ" => Plane.holes (J:ℕ∞) T ρ τ
variable (hJ : Complete α J) (C : Plane.Competitor α J T ρ τ) (hD : ∀ r : ℕ, 1 ≤ r → r ≤ J → DRow α (Plane.holes (J:ℕ∞) T ρ τ) μ r)
include hJ C hD

/-- The last row: S(y-a) - S(y+a) = -sinh(qy) X_s for |y| ≤ πc. -/
theorem last_SS [IsFiniteMeasure μ] {q : ℝ} (hq : q ≠ 0) {y : ℝ} (hy : |y| ≤ π * (row α J).c) :
    SS q (mC μ) ((π + (y - π*α) : ℝ) : Circ) - SS q (mC μ) ((π + (y + π*α) : ℝ) : Circ) = -(Real.sinh (q * y) : ℂ) * XDh α ℋ J q := by
  have hd := hD J hJ.one_le le_rfl
  have hc := mul_pos Real.pi_pos (hJ.isLen.c_pos hJ.one_le le_rfl)
  have h1 := SS_of_mulS (a₁ := -(π*α)) (a₂ := π*α) hc hd.dD hd.cD (hd.eD.mono fun p hp hy => by
    rw [← hp hy, hJ.d_last, mul_zero, sub_zero, add_zero, ← sub_eq_add_neg]) hq hy
  rwa [← sub_eq_add_neg] at h1

/-- Every offset in (0,π) other than the πA_r lies below πA_J or in one of the intervals of the rows. -/
theorem S_agree [IsFiniteMeasure μ] {q : ℝ} (hq : q ≠ 0) {s : ℝ} (h0 : 0 < s) (h1 : s < π) (hs : ∀ r : ℕ, r < J → s ≠ π * (row α (r+1)).A) :
    SS q (mC μ) ((π + (s - π*α) : ℝ) : Circ) - SS q (mC μ) ((π + (s + π*α) : ℝ) : Circ) =
      SS q (strJ α J ρ τ) ((π + (s - π*α) : ℝ) : Circ) - SS q (strJ α J ρ τ) ((π + (s + π*α) : ℝ) : Circ) := by
  classical
  have hπ := Real.pi_pos
  have hL := hJ.isLen
  have hJ1 := hJ.one_le
  rw [SS_strJ hJ C hq h0.le h1.le]
  have hD' : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ (J:ℕ∞) → DRow α ℋ μ r := fun r a b => hD r a (by exact_mod_cast b)
  rcases lt_or_ge s (π * (row α J).A) with h2 | h2
  · rw [← C.last_gF hJ q h2, last_SS hJ C hD hq (by rw [abs_of_pos h0, hJ.c_eq]; exact h2.le), neg_mul]
    rfl
  · have h3 : ∃ r : ℕ, r < J ∧ π * (row α (r+1)).A < s := by
      refine ⟨J - 1, by omega, lt_of_le_of_ne ?_ (hs _ (by omega)).symm⟩
      rwa [show J - 1 + 1 = J by omega]
    obtain ⟨h4, h5⟩ := Nat.find_spec h3
    have h6 : s < π * ((row α (Nat.find h3 + 1)).A + (row α (Nat.find h3 + 1)).c) := by
      rcases Nat.eq_zero_or_pos (Nat.find h3) with h7 | h7
      · rw [h7, zero_add]
        have e : (row α 1).A + (row α 1).c = 1 := by change 1 - α + α = 1; ring
        rw [e, mul_one]; exact h1
      · have h8 := Nat.find_min h3 (show Nat.find h3 - 1 < Nat.find h3 by omega)
        have e : Nat.find h3 - 1 + 1 = Nat.find h3 := by omega
        rw [A_pred α h7]
        rw [e] at h8
        have h9 := hs (Nat.find h3 - 1) (by omega)
        rw [e] at h9
        exact lt_of_le_of_ne (not_lt.1 fun h => h8 ⟨by omega, h⟩) h9
    rw [← C.comb_gF hJ q h4 h5 h6]
    exact off_SS hL hD' (by exact_mod_cast h4) h5 h6 hq

/-- S(θ+a) - S(θ-a) is the same for μ and for the strings, at every phase θ. -/
theorem S_shift [IsFiniteMeasure μ] (hμ : μ.map reflCyl = μ) {q : ℝ} (hq : q ≠ 0) (θ : Circ) :
    SS q (mC μ) (θ + ((2 * (π*α) : ℝ) : Circ)) - SS q (strJ α J ρ τ) (θ + ((2 * (π*α) : ℝ) : Circ)) =
      SS q (mC μ) θ - SS q (strJ α J ρ τ) θ := by
  haveI := strJ_fin hJ C
  have hπ := Real.pi_pos
  -- the offsets in [0,π]
  have h1 : ∀ s ∈ Icc (0:ℝ) π, SS q (mC μ) ((π + (s - π*α) : ℝ) : Circ) - SS q (mC μ) ((π + (s + π*α) : ℝ) : Circ) =
      SS q (strJ α J ρ τ) ((π + (s - π*α) : ℝ) : Circ) - SS q (strJ α J ρ τ) ((π + (s + π*α) : ℝ) : Circ) := by
    have c : ∀ (m : Measure (Circ × ℝ)) [IsFiniteMeasure m], Continuous fun s : ℝ =>
        SS q m ((π + (s - π*α) : ℝ) : Circ) - SS q m ((π + (s + π*α) : ℝ) : Circ) := fun m _ => by
      have h2 := (SS_real_cont q m (-(π*α))).sub (SS_real_cont q m (π*α))
      exact h2
    have h2 : EqOn (fun s : ℝ => SS q (mC μ) ((π + (s - π*α) : ℝ) : Circ) - SS q (mC μ) ((π + (s + π*α) : ℝ) : Circ))
        (fun s : ℝ => SS q (strJ α J ρ τ) ((π + (s - π*α) : ℝ) : Circ) - SS q (strJ α J ρ τ) ((π + (s + π*α) : ℝ) : Circ)) (Ioo 0 π) := by
      refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ)) ?_ isOpen_Ioo (c _).continuousOn (c _).continuousOn
      refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
      have h3 : ∀ᵐ s : ℝ, ∀ r : ℕ, s ≠ π * (row α (r+1)).A := ae_all_iff.2 fun r => Measure.ae_ne volume _
      filter_upwards [h3] with s hs hs2
      exact S_agree hJ C hD hq hs2.1 hs2.2 fun r _ => hs r
    have h3 := h2.closure (c _) (c _)
    rw [closure_Ioo hπ.ne] at h3
    exact h3
  -- the offsets in [-π,π]
  have h2 : ∀ s : ℝ, |s| ≤ π → SS q (mC μ) ((π + (s - π*α) : ℝ) : Circ) - SS q (mC μ) ((π + (s + π*α) : ℝ) : Circ) =
      SS q (strJ α J ρ τ) ((π + (s - π*α) : ℝ) : Circ) - SS q (strJ α J ρ τ) ((π + (s + π*α) : ℝ) : Circ) := by
    intro s hs
    rcases le_total 0 s with h3 | h3
    · exact h1 s ⟨h3, (le_abs_self s).trans hs⟩
    · have h4 := h1 (-s) ⟨by linarith, (neg_le_abs s).trans hs⟩
      have h5 := SS_strJ_odd hJ C q (-s)
      rw [neg_neg] at h5
      have e : ∀ x y : ℝ, y = -x → SS q (mC μ) ((π + x : ℝ) : Circ) = SS q (mC μ) ((π + y : ℝ) : Circ) := fun x y hxy => by
        rw [← SS_neg (mC_refl hμ) q ((π + x : ℝ) : Circ), ← AddCircle.coe_neg]
        congr 1
        exact coe_eq (-1) (by rw [hxy]; push_cast; ring)
      rw [h5, ← h4, e (s - π*α) (-s + π*α) (by ring), e (s + π*α) (-s - π*α) (by ring)]
      ring
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  change SS q (mC μ) ((t : Circ) + ((2 * (π*α) : ℝ) : Circ)) - SS q (strJ α J ρ τ) ((t : Circ) + ((2 * (π*α) : ℝ) : Circ)) =
      SS q (mC μ) (t : Circ) - SS q (strJ α J ρ τ) (t : Circ)
  obtain ⟨y, n, hy, e⟩ := exists_rep (t - π + π*α)
  have h3 := h2 (π * y) (by rw [abs_mul, abs_of_pos hπ]; nlinarith)
  have e1 : ((π + (π * y - π*α) : ℝ) : Circ) = (t : Circ) := coe_eq (-n) (by push_cast; linear_combination -e)
  have e2 : ((π + (π * y + π*α) : ℝ) : Circ) = (t : Circ) + ((2 * (π*α) : ℝ) : Circ) := by
    rw [← AddCircle.coe_add]; exact coe_eq (-n) (by push_cast; linear_combination -e)
  rw [e1, e2] at h3
  linear_combination -h3

theorem S_orbit [IsFiniteMeasure μ] (hμ : μ.map reflCyl = μ) {q : ℝ} (hq : q ≠ 0) (k : ℤ) (θ : Circ) :
    SS q (mC μ) (θ + ((k * (2 * (π*α)) : ℝ) : Circ)) - SS q (strJ α J ρ τ) (θ + ((k * (2 * (π*α)) : ℝ) : Circ)) =
      SS q (mC μ) θ - SS q (strJ α J ρ τ) θ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, show θ + ((((k:ℤ) + 1 : ℤ) : ℝ) * (2 * (π*α)) : ℝ) = θ + (((k:ℤ):ℝ) * (2 * (π*α)) : ℝ) + ((2 * (π*α) : ℝ) : Circ) by
      rw [add_assoc, ← AddCircle.coe_add]; congr 2; push_cast; ring]
    exact S_shift hJ C hD hμ hq _
  | pred k ih =>
    rw [← ih, show θ + (((-(k:ℤ) : ℤ) : ℝ) * (2 * (π*α)) : ℝ) = θ + (((-(k:ℤ) - 1 : ℤ) : ℝ) * (2 * (π*α)) : ℝ) + ((2 * (π*α) : ℝ) : Circ) by
      rw [add_assoc, ← AddCircle.coe_add]; congr 2; push_cast; ring]
    exact (S_shift hJ C hD hμ hq _).symm

/-- The difference of the line measures is constant on the orbits of the rotation by 2a. -/
theorem ML_orbit [IsFiniteMeasure μ] (hμ : μ.map reflCyl = μ) {q : ℝ} (hq : q ≠ 0) (k : ℤ) (θ : Circ) :
    ML q (mC μ) (θ + ((k * (2 * (π*α)) : ℝ) : Circ)) - ML q (strJ α J ρ τ) (θ + ((k * (2 * (π*α)) : ℝ) : Circ)) =
      ML q (mC μ) θ - ML q (strJ α J ρ τ) θ := by
  haveI := strJ_fin hJ C
  have l1 := fun θ => (SS_kink hq (mC μ) θ).sub (SS_kink hq (strJ α J ρ τ) θ)
  have h1 := tendsto_nhds_unique ((l1 (θ + ((k * (2 * (π*α)) : ℝ) : Circ))).congr fun b => by
    have e1 := S_orbit hJ C hD hμ hq k θ
    have e2 := S_orbit hJ C hD hμ hq k (θ - (b : Circ))
    have e3 := S_orbit hJ C hD hμ hq k (θ + (b : Circ))
    rw [show θ + ((k * (2 * (π*α)) : ℝ) : Circ) - (b : Circ) = θ - (b : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ) by abel,
      show θ + ((k * (2 * (π*α)) : ℝ) : Circ) + (b : Circ) = θ + (b : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ) by abel, ← sub_div]
    rw [show 2 * SS q (mC μ) (θ + ((k * (2 * (π*α)) : ℝ) : Circ)) - SS q (mC μ) (θ - (b : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ)) -
        SS q (mC μ) (θ + (b : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ)) -
      (2 * SS q (strJ α J ρ τ) (θ + ((k * (2 * (π*α)) : ℝ) : Circ)) - SS q (strJ α J ρ τ) (θ - (b : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ)) -
        SS q (strJ α J ρ τ) (θ + (b : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ))) =
      2 * SS q (mC μ) θ - SS q (mC μ) (θ - (b : Circ)) - SS q (mC μ) (θ + (b : Circ)) -
        (2 * SS q (strJ α J ρ τ) θ - SS q (strJ α J ρ τ) (θ - (b : Circ)) - SS q (strJ α J ρ τ) (θ + (b : Circ))) by
      linear_combination 2 * e1 - e2 - e3, sub_div]) (l1 θ)
  have hq' : (2 * q : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hq)
  exact mul_left_cancel₀ hq' (by linear_combination h1)

end Comp

#print axioms SS_of_mulS
#print axioms off_SS
#print axioms S_shift
#print axioms ML_orbit
end XXZ.AnnalsGibbs.TBA.Ang
end
