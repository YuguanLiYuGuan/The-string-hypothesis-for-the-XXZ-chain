import Original56.StripB
import Original56.Kinks
import Bridge.StepsAngleJump

/-!
(5.29) for Δ = cos πα, 0 < α ≤ 1/2, from the distributional Laplacian (13_matching.tex:1-39).

μ is a finite measure on the cylinder with the potential V, μ_θ = `lineM (mC μ) θ`, 𝒟(x,ϑ) = V(x+i(ϑ-a)) - V(x+i(ϑ+a)), a = πα.
Row r has the lengths u, v, D = u+v, the widths A = c+d and c, and the sign σ; t_r = π(1-σA) is its exit.

* `exit_kink`: 𝒟(x,t_r+y) of (5.28), `exitD`, is continuous, harmonic for y ≠ 0, and the jump of ∂_y𝒟 at y = 0 is 2πρ_r.
  The v terms cancel, the two D terms are evaluated at the offsets ±πc and the other terms on the midlines.
* `exit_lap`: (5.29) from the formula for 𝒟 near the exit, with all its members, and μ_{t_r-a+y} = μ_{t_r+a+y} for y ≠ 0.
* `flat_lap`: μ_{ϑ-a} = μ_{ϑ+a} where the comparison in (5.28) is unchanged.
* `Jumps`: these equations and the invariance under complex conjugation; `jumps_of_rows`: they hold for every finite conjugation
  invariant measure whose potential satisfies (5.3) in all rows; `Jumps.entrance`: the opposite jump at the entrance.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Har Bridge.Steps
open Axis (Cyl VC mC)
open Smooth (mulS mulC Decay)
open scoped LogQuad

/-- |mulC Φ y| is bounded on the closed strip. -/
theorem mulC_bound {b : ℝ} {Φ : ℝ → ℂ} (h : Decay b Φ) : ∃ C, ∀ x y : ℝ, |y| ≤ b → |(mulC Φ y x).re| ≤ C := by
  refine ⟨(2 * π)⁻¹ * ∫ κ : ℝ, Real.cosh (b * κ) * ‖Φ κ‖, fun x y hy => (Complex.abs_re_le_norm _).trans ?_⟩
  unfold mulC
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) h.2 (ae_of_all _ fun κ => ?_)
  have h1 := cosh_strip (w := (y : ℂ)) (b := b) (by simpa using hy) κ
  simp only [norm_mul, norm_osc', mul_one]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  convert h1 using 2
  push_cast; ring

/-- The inverse transform J(x,y) of (π sinh(yκ)/κ)Φ(κ) on the strip |y| < t. -/
theorem wall_of_decay {t : ℝ} (ht : 0 < t) {Φ : ℝ → ℂ} (hd : Decay t Φ)
    (hh : HarmonicOnNhd (fun w : ℂ => Jf Φ w.re w.im) {w | |w.im| < t}) :
    Wall t (Jf Φ) (fun x => (mulC Φ 0 x).re) fun x => (mulC Φ t x).re := by
  obtain ⟨C, hC⟩ := mulC_bound hd
  have h0 : |(0:ℝ)| < t := by rwa [abs_zero]
  have hn : {y : ℝ | |y| < t} ∈ 𝓝 (0:ℝ) := (isOpen_lt continuous_abs continuous_const).mem_nhds h0
  have hl : Ioo (-t) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (by linarith)
  refine ⟨⟨hh, Jf_zero Φ, ⟨π * C, fun x y hy => ?_⟩, fun x => ?_⟩, fun x => ?_⟩
  · rw [(Jf_deriv hd x hy).deriv, abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left (hC x y hy.le) Real.pi_pos.le
  · have h1 : Tendsto (fun y => π * (mulC Φ y x).re) (𝓝 0) (𝓝 (π * (mulC Φ 0 x).re)) :=
      ((mulC_ana hd x h0).continuousAt.tendsto).const_mul _
    refine h1.congr' ?_
    filter_upwards [hn] with y hy using (Jf_deriv hd x hy).deriv.symm
  · have h1 : Tendsto (fun y => π * (mulC Φ y x).re) (𝓝[<] t) (𝓝 (π * (mulC Φ t x).re)) := by
      refine (((mulC_re_cont hd x t (show |t| ≤ t from (abs_of_pos ht).le)).mono
        (fun y hy => (abs_lt.2 hy).le : Ioo (-t) t ⊆ {y : ℝ | |y| ≤ t})).tendsto.mono_left ?_).const_mul _
      exact nhdsWithin_le_iff.2 hl
    refine h1.congr' ?_
    filter_upwards [hl] with y hy using (Jf_deriv hd x (abs_lt.2 hy)).deriv.symm

variable {α : ℝ}

section Rows
variable (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ} (hI1 : ∀ x y, I 1 x y = 0)
  (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I ((row α j).u + (row α j).v)))
include h0 h1 hI1 hI

/-- **𝒟 near an exit** (13_matching.tex:17-38): the function (5.28) has a kink at y = 0 and the jump of its normal derivative is
πσ(2C_cX_D - X_u - X_{D+v}) = 2πρ_r. -/
theorem exit_kink {r : ℕ} (h2 : 1 ≤ r) (h3 : (r:ℕ∞) < len α) :
    ∃ f : ℂ → ℝ, Kink (π * (row α (r+1)).c) f (rhoE (len α) α b z r) ∧
      ∀ x y : ℝ, y ≠ 0 → |y| < π * (row α (r+1)).c → f (pt x y) = exitD α I r x y := by
  have hL := isLen_len h0 h1
  have hπ := Real.pi_pos
  have hr := eq_reg hL b z
  have h4 := hL.succ_le h3
  obtain ⟨hc, hd, hA, -⟩ := row_data hL h2 h3.le
  have hc' := mul_pos hπ (row_data hL (show 1 ≤ r+1 by omega) h4).1
  have hπc := mul_pos hπ hc
  have hd0 := mul_nonneg hπ.le hd
  have hA' : π * (row α r).A = π * (row α r).c + π * (row α r).d := by rw [hA, mul_add]
  obtain ⟨m1, m2⟩ := next_c_le hL r
  have m1' := mul_le_mul_of_nonneg_left m1 hπ.le
  obtain ⟨dU, dV⟩ := decUV hL hr r h2 h3.le
  obtain ⟨hU, hV⟩ := harm_UV hL b z h2 h3.le
  have wU := wall_of_decay hπc dU hU
  have wD := wall_of_decay hπc (decD hL hr h2 h3.le) (exists_I hL b z h2 h3.le).1
  have wE := wall_of_decay hc' (decD hL hr (show 1 ≤ r+1 by omega) h4) (exists_I hL b z (show 1 ≤ r+1 by omega) h4).1
  have hσ := Plane.sg_cases α r
  obtain ⟨f, hf, he⟩ := edge_kink_sign hc' m1' (wU.toMid.mono m1') wD wE.toMid (fun x y _ => Jf_odd _ x y) hσ
  have hg : HarmonicOnNhd (fun w : ℂ => Jf (XVh α (hE (len α) α b z) r) w.re (w.im + -((row α r).σ * (π * (row α r).d))))
      {w | |w.im| < π * (row α (r+1)).c} := fun w hw => by
    refine harm_height hV _ w ?_
    obtain ⟨h5, h6⟩ := abs_lt.1 (show |w.im| < π * (row α (r+1)).c from hw)
    show |w.im + -((row α r).σ * (π * (row α r).d))| < π * (row α r).A
    rcases hσ with h | h <;> rw [h] <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨_, by convert hf.add hc' (kink_of_harm hc' hg) using 2 with x; rw [add_zero, row_real h0 h1 b z h2 h3],
    fun x y h5 h6 => ?_⟩
  obtain ⟨e1, e2⟩ := exitD_eq h0 h1 b z hI1 hI h2 h3 x h6
  have h7 : (row α r).σ * y ≠ 0 := mul_ne_zero (by rcases hσ with h | h <;> rw [h] <;> norm_num) h5
  show f (pt x y) + Jf (XVh α (hE (len α) α b z) r) (pt x y).re ((pt x y).im + -((row α r).σ * (π * (row α r).d))) = _
  rw [he x y h5 h6, pt_re, pt_im, ← sub_eq_add_neg]
  rcases lt_or_gt_of_ne h7 with h8 | h8
  · rw [ite_eq_left h8, e1 h8]; ring
  · rw [ite_eq_right (not_lt.2 h8.le), e2 h8]; ring

/-- **(5.29) from the Laplacian** (13_matching.tex:17-39).  μ is a finite measure on the cylinder with its two ends and V its
potential; near the exit t_r of a row r with a successor V(x+i(t_r+y-a)) - V(x+i(t_r+y+a)) is given by (5.28).  Then
μ_{t_r-a} - μ_{t_r+a} is (P-M)/2π dx, where P and M are the limits of ∂_y𝒟(x,t_r+y) at y = 0⁺ and y = 0⁻, and
(P-M)/2π = σ/2(2C_cX_D - X_u - X_{D+v}) = ρ_r at every x.  At the other heights of the strip the two restrictions agree. -/
theorem exit_lap {μ : Measure Cyl} [IsFiniteMeasure μ] {r : ℕ} (h2 : 1 ≤ r) (h3 : (r:ℕ∞) < len α)
    (hV : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 → |p.2| < π * (row α (r+1)).c →
      VC μ ((tU α r + p.2 - π*α : ℝ) : Circ) p.1 - VC μ ((tU α r + p.2 + π*α : ℝ) : Circ) p.1 = exitD α I r p.1 p.2) :
    (∃ P M : ℝ → ℝ, (∀ x, Tendsto (deriv (exitD α I r x)) (𝓝[>] 0) (𝓝 (P x)) ∧
        Tendsto (deriv (exitD α I r x)) (𝓝[<] 0) (𝓝 (M x)) ∧
        (P x - M x) / (2*π) = (row α r).σ / 2 * (2 * (mulC (XS α b z r) (π * (row α r).c) x).re -
          deriv (I (row α r).u x) 0 / π - deriv (I ((row α r).u + (row α r).v + (row α r).v) x) 0 / π) ∧
        (P x - M x) / (2*π) = rhoE (len α) α b z r x) ∧
      lineM (mC μ) ((tU α r - π*α : ℝ) : Circ) =
        lineM (mC μ) ((tU α r + π*α : ℝ) : Circ) + Plane.dens fun x => (P x - M x) / (2*π)) ∧
    ∀ y, |y| < π * (row α (r+1)).c → y ≠ 0 →
      lineM (mC μ) ((tU α r - π*α + y : ℝ) : Circ) = lineM (mC μ) ((tU α r + π*α + y : ℝ) : Circ) := by
  have hL := isLen_len h0 h1
  have hπ := Real.pi_pos
  have C := eqComp hL b z
  have h4 := hL.succ_le h3
  obtain ⟨hc, -, hA, hA1⟩ := row_data hL (show 1 ≤ r+1 by omega) h4
  have hd' := (row_data hL (show 1 ≤ r+1 by omega) h4).2.1
  have hc' := mul_pos hπ hc
  have hle : π * (row α (r+1)).c ≤ π := by nlinarith
  obtain ⟨f, hf, he⟩ := exit_kink h0 h1 b z hI1 hI h2 h3
  have hn : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae (Measure.ae_ne volume 0)
  obtain ⟨k1, k2⟩ := strip_plane μ (ϑ₁ := tU α r - π*α) (ϑ₂ := tU α r + π*α) hc' hle hf (C.int_ρ r h2 h3.le)
    ((C.ρ_mem r h2 h3.le).mono fun x hx => hx.1) (by
      filter_upwards [hV, hn] with q h5 h6 h7
      rw [he q.1 q.2 h6 h7, ← h5 h6 h7, sub_add_eq_add_sub, add_right_comm])
  obtain ⟨P, M, h5⟩ := exitD_sides h0 h1 b z hI1 hI h2 h3
  have h6 : ∀ x, (P x - M x) / (2*π) = rhoE (len α) α b z r x := fun x => (h5 x).2.2.1.trans (h5 x).2.2.2
  refine ⟨⟨P, M, fun x => ⟨(h5 x).1, (h5 x).2.1, (h5 x).2.2.1, h6 x⟩, ?_⟩, k2⟩
  rw [k1, show (fun x => (P x - M x) / (2*π)) = rhoE (len α) α b z r from funext h6]

/-- **No jump where the comparison is unchanged** (13_matching.tex:15-17, 76-77): the function in (5.28) is harmonic there. -/
theorem flat_lap {μ : Measure Cyl} [IsFiniteMeasure μ] {r : ℕ} (h2 : 1 ≤ r) (h3 : (r:ℕ∞) ≤ len α)
    (hV : ∀ᵐ p : ℝ × ℝ, π * (row α r).A < p.2 → p.2 < π * ((row α r).A + (row α r).c) →
      VC μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 - VC μ ((π + (p.2 + π*α) : ℝ) : Circ) p.1 =
        I (row α r).u p.1 (p.2 - π * (row α r).A) + I (row α r).v p.1 (p.2 - π * (row α r).c) -
          I ((row α r).u + (row α r).v) p.1 (p.2 - π * ((row α r).A + (row α r).c)))
    {s : ℝ} (h4 : π * (row α r).A < s) (h5 : s < π * ((row α r).A + (row α r).c)) :
    lineM (mC μ) ((π + (s - π*α) : ℝ) : Circ) = lineM (mC μ) ((π + (s + π*α) : ℝ) : Circ) := by
  have hL := isLen_len h0 h1
  have hπ := Real.pi_pos
  obtain ⟨hc, hd, hA, hA1⟩ := row_data hL h2 h3
  set r' := min (s - π * (row α r).A) (π * ((row α r).A + (row α r).c) - s) with hr'
  have m1 : r' ≤ s - π * (row α r).A := min_le_left _ _
  have m2 : r' ≤ π * ((row α r).A + (row α r).c) - s := min_le_right _ _
  have m0 : 0 < r' := lt_min (by linarith) (by linarith)
  have m3 : r' ≤ π := by nlinarith
  have hh := harm_shift (edge_harmonic h0 h1 b z hI1 hI h2 h3) ((s:ℂ) * Complex.I)
  have K := kink_of_harm m0 (hh.mono fun w hw => by
    obtain ⟨h6, h7⟩ := abs_lt.1 (show |w.im| < r' from hw)
    show π * (row α r).A < (w + (s:ℂ) * Complex.I).im ∧ (w + (s:ℂ) * Complex.I).im < π * ((row α r).A + (row α r).c)
    rw [show (w + (s:ℂ) * Complex.I).im = w.im + s by simp]
    constructor <;> linarith)
  have h6 := (strip_plane μ (ϑ₁ := π + (s - π*α)) (ϑ₂ := π + (s + π*α)) m0 m3 K (integrable_zero _ _ _)
    (Eventually.of_forall fun _ => le_rfl) (by
      filter_upwards [ae_sh s hV] with q h7 h8
      obtain ⟨h9, h10⟩ := abs_lt.1 h8
      have h11 := h7 (show π * (row α r).A < q.2 + s by linarith) (show q.2 + s < _ by linarith)
      rw [show (pt q.1 q.2 + (s:ℂ) * Complex.I).re = q.1 by simp [pt], show (pt q.1 q.2 + (s:ℂ) * Complex.I).im = q.2 + s by
        simp [pt]]
      rw [← h11, show π + (q.2 + s - π*α) = π + (s - π*α) + q.2 by ring,
        show π + (q.2 + s + π*α) = π + (s + π*α) + q.2 by ring])).1
  rw [h6]
  unfold Plane.dens
  simp

end Rows

/-! ### The equations for the restrictions of one measure -/

/-- The restriction of a measure invariant under conjugation, by push-forward. -/
theorem line_refl {m : Measure (Circ × ℝ)} (hm : m.map (fun p : Circ × ℝ => (-p.1, p.2)) = m) (θ : Circ) :
    lineM m (-θ) = lineM m θ := by
  have h1 : Measurable fun p : Circ × ℝ => (-p.1, p.2) := measurable_fst.neg.prodMk measurable_snd
  have h2 : MeasurableSet {p : Circ × ℝ | p.1 = -θ} := measurable_fst (measurableSet_singleton _)
  have e1 : (fun p : Circ × ℝ => (-p.1, p.2)) ⁻¹' {p | p.1 = -θ} = {p | p.1 = θ} := Set.ext fun p => neg_inj
  have e2 : (Prod.snd ∘ fun p : Circ × ℝ => (-p.1, p.2)) = Prod.snd := rfl
  unfold lineM
  conv_lhs => rw [← hm]
  rw [Measure.restrict_map h1 h2, Measure.map_map measurable_snd h1, e1, e2]

/-- The equations (5.29) at the exits of the rows r < Λ, the equality of the restrictions where the comparison in (5.28) is
unchanged, and the symmetry. -/
structure Jumps (α : ℝ) (Λ : ℕ∞) (ρ : ℕ → ℝ → ℝ) (m : Measure (Circ × ℝ)) : Prop where
  refl : ∀ θ : Circ, lineM m (-θ) = lineM m θ
  exit : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) < Λ →
    lineM m ((tU α r - π*α : ℝ) : Circ) = lineM m ((tU α r + π*α : ℝ) : Circ) + Plane.dens (ρ r)
  flat : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ s : ℝ, π * (row α r).A < s → s < π * ((row α r).A + (row α r).c) →
    lineM m ((π + (s - π*α) : ℝ) : Circ) = lineM m ((π + (s + π*α) : ℝ) : Circ)

/-- **The opposite jump at the entrance** (13_matching.tex:39), by complex conjugation. -/
theorem Jumps.entrance {Λ : ℕ∞} {ρ : ℕ → ℝ → ℝ} {m : Measure (Circ × ℝ)} (h : Jumps α Λ ρ m) {r : ℕ} (h1 : 1 ≤ r)
    (h2 : (r:ℕ∞) < Λ) :
    lineM m ((-tU α r + π*α : ℝ) : Circ) = lineM m ((-tU α r - π*α : ℝ) : Circ) + Plane.dens (ρ r) := by
  rw [show ((-tU α r + π*α : ℝ) : Circ) = -((tU α r - π*α : ℝ) : Circ) by rw [← AddCircle.coe_neg]; congr 1; ring,
    show ((-tU α r - π*α : ℝ) : Circ) = -((tU α r + π*α : ℝ) : Circ) by rw [← AddCircle.coe_neg]; congr 1; ring, h.refl, h.refl]
  exact h.exit r h1 h2

/-- **The equations hold for every finite measure invariant under conjugation whose potential satisfies (5.3) in all rows**, with
the densities ρ_r of the solution of (4.22) at (b,z). -/
theorem jumps_of_rows (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) {μ : Measure Cyl} [IsFiniteMeasure μ] (hμ : μ.map reflCyl = μ)
    (hD : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DRow α (Ang.hE (len α) α b z) μ j) :
    Jumps α (len α) (rhoE (len α) α b z) (mC μ) := by
  have hL := isLen_len h0 h1
  have hπ := Real.pi_pos
  obtain ⟨I, hI1, hI⟩ := exists_lengths h0 h1 b z
  have h5 := exit_ae h0 h1 b z hI1 hI hD
  obtain ⟨b1, b2⟩ := mulS_rows h0 h1 b z hI1 hI
  refine ⟨line_refl (mC_refl hμ), fun r h2 h3 => ?_, fun r h2 h3 s h4 h6 => ?_⟩
  · obtain ⟨⟨P, M, h6, h7⟩, -⟩ := exit_lap h0 h1 b z hI1 hI h2 h3 (h5.mono fun p hp h8 h9 => hp r h2 h3 h8 h9)
    rw [h7]
    congr 2
    exact funext fun x => (h6 x).2.2.2
  · refine flat_lap h0 h1 b z hI1 hI h2 h3 ?_ h4 h6
    filter_upwards [off_eq hL hD] with p hp h7 h8
    obtain ⟨r, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    have hc := mul_pos hπ (hL.c_pos h2 h3)
    have hcA := mul_le_mul_of_nonneg_left ((hL.adm h2 h3).inv (r+1) le_rfl).c_le hπ.le
    have h9 := hp r h3 h7 h8
    rw [mul_add] at h8
    rw [← (b2 r h3 _ _).1 (by rw [abs_lt]; constructor <;> linarith),
      ← (b2 r h3 _ _).2 (by rw [abs_lt]; constructor <;> linarith),
      ← b1 (r+1) h2 h3 _ _ (by rw [abs_lt, mul_add]; constructor <;> linarith)] at h9
    exact_mod_cast h9

#print axioms exit_lap
#print axioms jumps_of_rows

end XXZ.AnnalsGibbs.TBA.Original
