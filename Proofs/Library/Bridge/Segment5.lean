import StringsIX.MixIXResult
import StringsIX.LineIXFinish
import StringsIX.OppIXPrimitiveTogether
import AnnalsGibbs.ClaudeTBAThmR
import AnnalsGibbs.ClaudeTBAOdd
import AnnalsGibbs.ClaudeTBAGapC4
import AnnalsGibbs.ClaudeTBASrcP
import AnnalsGibbs.ClaudeTBAAsgA

/-!
Interface with StringsIX: the limit measure of the finite chains at rational angles is the string measure (1.6).

`Candidate hs d ν b z κ` are the properties proved in StringsIX for the weak limits κ of the root measures: the relation (5.3) at
all strict lengths with the rates of the finite chain, and (5.23) at almost every point.  Here they are translated into `Ang.Diff`
and `Ang.EdgeV` for the image of κ on the cylinder (`toCyl`).  If the rates at the lengths D_r are the functions I_r of (4.28) and
the odd part is that of (5.24), then κ is the measure of the strings (`rows_of_candidate`).

Points e^{x+iθ} of the sphere correspond to (θ,x) on the cylinder, 0 and ∞ to the ends x = -∞ and x = +∞.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rows
open Axis Ang
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection (limitPotential projectedKernel chart kernel source measurable_chart
  differential)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### The kernel -/

/-- The point x + iθ of the cylinder for e^{x+iθ}, with the ends Re = -∞ at 0 and Re = +∞ at ∞. -/
def toC : ℂ ⊕ Unit → Cyl
  | .inl z => if z = 0 then .inr false else .inl (((Complex.arg z : ℝ) : Circ), Real.log ‖z‖)
  | .inr _ => .inr true

/-- `toC` on the sphere. -/
def toCyl (z : OnePoint ℂ) : Cyl := toC (chart z)

theorem toC_meas : Measurable toC := by
  have h1 : Measurable fun z : ℂ => (if z = 0 then .inr false else .inl (((Complex.arg z : ℝ) : Circ), Real.log ‖z‖) : Cyl) := by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    refine measurable_inl.comp ((AddCircle.continuous_mk' _).measurable.comp Complex.measurable_arg |>.prodMk ?_)
    exact Real.measurable_log.comp measurable_norm
  have h2 : toC = Sum.elim (fun z : ℂ => (if z = 0 then .inr false else .inl (((Complex.arg z : ℝ) : Circ), Real.log ‖z‖) : Cyl))
      fun _ => .inr true := by
    ext x; rcases x with z | u <;> rfl
  rw [h2]
  exact measurable_fun_sum h1 measurable_const

theorem toCyl_meas : Measurable toCyl := toC_meas.comp measurable_chart

theorem chart_coe (z : ℂ) : chart (z : OnePoint ℂ) = .inl z := rfl
theorem chart_infty : chart (OnePoint.infty) = .inr () := rfl

/-- Both kernels are log|sinh((w-w')/2)| - |Re w'|/2 + log 2. -/
theorem kernel_eq (w : ℂ) (z : OnePoint ℂ) :
    projectedKernel id w (chart z) = kerCyl ((w.im : ℝ) : Circ) w.re (toCyl z) := by
  induction z using OnePoint.rec with
  | infty =>
    change -((id w).re / 2) = -w.re / 2
    simp only [id]; ring
  | coe z =>
    unfold toCyl
    rw [chart_coe]
    by_cases hz : z = 0
    · subst hz
      have h1 : toC (.inl 0) = .inr false := by simp [toC]
      rw [h1]
      change (if (0:ℂ) = 0 then (id w).re / 2 else kernel (id w) (Complex.log 0)) = w.re / 2
      rw [ite_eq_left rfl]; rfl
    · have h1 : toC (.inl z) = .inl (((Complex.arg z : ℝ) : Circ), Real.log ‖z‖) := by simp [toC, hz]
      rw [h1]
      change (if z = 0 then (id w).re / 2 else kernel (id w) (Complex.log z)) =
        UCirc ((w.im : ℝ) - ((Complex.arg z : ℝ) : Circ)) (w.re - Real.log ‖z‖) - (|Real.log ‖z‖| / 2 - Real.log 2)
      rw [ite_eq_right hz, ← AddCircle.coe_sub, ← Lim.log_sinh]
      unfold kernel source
      rw [Complex.log_re]
      congr 4
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]

/-- The potential of StringsIX is the potential V(θ,x) of the image on the cylinder, θ = Im w, x = Re w. -/
theorem V_eq (κ : FiniteMeasure (OnePoint ℂ)) (w : ℂ) : XXZ.StringsIX.Resonance.Opp.Absolute.V κ w =
    VC ((κ : Measure (OnePoint ℂ)).map toCyl) ((w.im : ℝ) : Circ) w.re := by
  unfold VC
  rw [integral_map toCyl_meas.aemeasurable (Lim.meas_kerCyl _ _).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun z => kernel_eq w z)

/-! ### The vertical derivative -/

theorem diff_point (W z : ℂ) (hz : z ≠ 0) :
    (Complex.exp W * Complex.I / (Complex.exp W - z)).re =
      kV (((W.im : ℝ) : Circ) - ((Complex.arg z : ℝ) : Circ)) (W.re - Real.log ‖z‖) := by
  rw [← AddCircle.coe_sub, kV_coe]
  set X := W.re - Real.log ‖z‖ with hX
  set Θ := W.im - Complex.arg z with hΘ
  have h2 : W = Complex.log z + (X + Θ * Complex.I) := by
    apply Complex.ext <;> simp [X, Θ, Complex.log_re, Complex.log_im]
  set E := Complex.exp (X + Θ * Complex.I) with hE
  have h3 : Complex.exp W = z * E := by
    conv_lhs => rw [h2, Complex.exp_add, Complex.exp_log hz]
  have h4 : Complex.exp W * Complex.I / (Complex.exp W - z) = E * Complex.I / (E - 1) := by
    rw [h3, show z * E * Complex.I = z * (E * Complex.I) by ring, show z * E - z = z * (E - 1) by ring, mul_div_mul_left _ _ hz]
  have h5 : E.re = Real.exp X * Real.cos Θ := by rw [hE, Complex.exp_re]; simp
  have h6 : E.im = Real.exp X * Real.sin Θ := by rw [hE, Complex.exp_im]; simp
  have h7 : Complex.normSq (E - 1) = Real.exp X * (2 * (Real.cosh X - Real.cos Θ)) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, h5, h6, sub_zero]
    rw [Real.cosh_eq]
    have h8 : Real.exp X * Real.exp (-X) = 1 := by rw [← Real.exp_add]; simp
    have h9 := Real.sin_sq_add_cos_sq Θ
    linear_combination (Real.exp X)^2 * h9 - h8
  have h10 : (E * Complex.I).re = -(Real.exp X * Real.sin Θ) := by simp [h6]
  have h11 : (E * Complex.I).im = Real.exp X * Real.cos Θ := by simp [h5]
  rw [h4, Complex.div_re, h7, h10, h11]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, h5, h6, sub_zero]
  rw [← add_div, show -(Real.exp X * Real.sin Θ) * (Real.exp X * Real.cos Θ - 1) +
    Real.exp X * Real.cos Θ * (Real.exp X * Real.sin Θ) = Real.exp X * Real.sin Θ by ring,
    mul_div_mul_left _ _ (Real.exp_pos X).ne']

theorem kV_shift_meas (θ : Circ) (x : ℝ) : Measurable fun p : Circ × ℝ => kV (θ - p.1) (x - p.2) := by
  have h : Measurable fun p : Circ × ℝ => ((θ - p.1, x - p.2) : Circ × ℝ) :=
    (measurable_const.sub measurable_fst).prodMk (by fun_prop)
  have h0 := KVl.kV_meas.comp h
  exact h0

/-- The derivative of the potential in the phase, shifted by -it. -/
theorem gradV_eq (κ : FiniteMeasure (OnePoint ℂ)) (t : ℝ) (w : ℂ) : XXZ.StringsIX.Resonance.Opp.Absolute.gradV κ t Complex.I w =
    KV ((κ : Measure (OnePoint ℂ)).map toCyl) ((w.im - t : ℝ) : Circ) w.re := by
  set μ := (κ : Measure (OnePoint ℂ)).map toCyl
  let g : Cyl → ℝ := Sum.elim (fun p => kV (((w.im - t : ℝ) : Circ) - p.1) (w.re - p.2)) fun _ => 0
  have hg : Measurable g := measurable_fun_sum (kV_shift_meas _ _) measurable_const
  have h1 : ∫ q, g q ∂μ = KV μ ((w.im - t : ℝ) : Circ) w.re := by
    have h2 : ∫ q in range (Sum.inl : Circ × ℝ → Cyl), g q ∂μ = ∫ q, g q ∂μ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_
      rcases q with p | b
      · exact absurd (mem_range_self p) hq
      · rfl
    rw [← h2, ← inl_emb.map_comap, inl_emb.integral_map]; rfl
  rw [← h1, integral_map toCyl_meas.aemeasurable hg.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e1 : (w - Complex.I * t).im = w.im - t := by simp
  have e2 : (w - Complex.I * t).re = w.re := by simp
  change differential id Complex.I (w - Complex.I * t) (chart z) = g (toCyl z)
  induction z using OnePoint.rec with
  | infty =>
    change -((id Complex.I).re / 2) = 0
    simp
  | coe z =>
    unfold toCyl
    rw [chart_coe]
    change (Complex.exp (w - Complex.I * t) * Complex.I / (Complex.exp (w - Complex.I * t) - z)).re - Complex.I.re / 2 =
      g (toC (.inl z))
    rw [Complex.I_re, zero_div, sub_zero]
    by_cases hz : z = 0
    · subst hz
      have h3 : toC (.inl 0) = .inr false := by simp [toC]
      rw [h3, sub_zero, mul_comm, mul_div_assoc, div_self (Complex.exp_ne_zero _), mul_one]
      exact Complex.I_re
    · have h3 : toC (.inl z) = .inl (((Complex.arg z : ℝ) : Circ), Real.log ‖z‖) := by simp [toC, hz]
      rw [h3, diff_point _ _ hz, e1, e2]; rfl

/-! ### Complex conjugation -/

/-- Complex conjugation on the sphere. -/
def conjS (z : OnePoint ℂ) : OnePoint ℂ := OnePoint.map (starRingEnd ℂ) z

theorem conjS_meas : Measurable conjS :=
  (OnePoint.continuous_map Complex.continuous_conj (by
    rw [coclosedCompact_eq_cocompact]
    exact Complex.conjCLE.toHomeomorph.isClosedEmbedding.tendsto_cocompact)).measurable

theorem toCyl_conj (z : OnePoint ℂ) : toCyl (conjS z) = reflCyl (toCyl z) := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change toC (.inl ((starRingEnd ℂ) z)) = reflCyl (toC (.inl z))
    by_cases hz : z = 0
    · subst hz; simp [toC, reflCyl]
    · have h1 : (starRingEnd ℂ) z ≠ 0 := by simpa using hz
      have h2 : toC (.inl z) = .inl (((Complex.arg z : ℝ) : Circ), Real.log ‖z‖) := by simp [toC, hz]
      have h3 : toC (.inl ((starRingEnd ℂ) z)) =
          .inl (((Complex.arg ((starRingEnd ℂ) z) : ℝ) : Circ), Real.log ‖(starRingEnd ℂ) z‖) := by
        simp only [toC, h1, ite_false]
      rw [h2, h3, Complex.norm_conj, Complex.arg_conj]
      refine congrArg Sum.inl (Prod.ext ?_ rfl)
      change (((if Complex.arg z = π then π else -Complex.arg z : ℝ)) : Circ) = -((Complex.arg z : ℝ) : Circ)
      split_ifs with h
      · rw [h, ← AddCircle.coe_neg, ← sub_eq_zero, ← AddCircle.coe_sub]
        exact (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨1, by rw [one_zsmul]; ring⟩
      · rw [AddCircle.coe_neg]

theorem kerCyl_refl (θ : Circ) (x : ℝ) (q : Cyl) : kerCyl θ x (reflCyl q) = kerCyl (-θ) x q := by
  rcases q with ⟨a, v⟩ | b
  · change UCirc (θ - -a) (x - v) - _ = UCirc (-θ - a) (x - v) - _
    rw [show θ - -a = -(-θ - a) by abel, UCirc_neg]
  · cases b <;> rfl

/-- A measure whose potential is invariant under conjugation is invariant under conjugation. -/
theorem refl_of_pot (κ : FiniteMeasure (OnePoint ℂ))
    (h : ∀ᵐ w : ℂ, limitPotential κ (projectedKernel id) ((starRingEnd ℂ) w) = limitPotential κ (projectedKernel id) w) :
    ((κ : Measure (OnePoint ℂ)).map toCyl).map reflCyl = (κ : Measure (OnePoint ℂ)).map toCyl := by
  let κ' : FiniteMeasure (OnePoint ℂ) := κ.map conjS
  have hκ : (κ' : Measure (OnePoint ℂ)) = (κ : Measure (OnePoint ℂ)).map conjS := FiniteMeasure.toMeasure_map _ _
  have h1 : κ' = κ := by
    refine XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.hyperbolic_formula.unique (c := 0) ?_ ?_
    · unfold XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.mass
      rw [hκ, measureReal_def, measureReal_def, Measure.map_apply conjS_meas MeasurableSet.univ, preimage_univ]
    · filter_upwards [h] with w hw
      rw [add_zero, ← hw]
      unfold limitPotential
      have hm : Measurable fun z : OnePoint ℂ => projectedKernel id w (chart z) := by
        simp only [kernel_eq]; exact (Lim.meas_kerCyl _ _).comp toCyl_meas
      rw [hκ, integral_map conjS_meas.aemeasurable hm.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [kernel_eq, kernel_eq, toCyl_conj, kerCyl_refl, Complex.conj_re, Complex.conj_im, AddCircle.coe_neg]
  have h2 : (κ : Measure (OnePoint ℂ)).map conjS = κ := by rw [← hκ, h1]
  rw [Measure.map_map meas_reflCyl toCyl_meas, show reflCyl ∘ toCyl = toCyl ∘ conjS from funext fun z => (toCyl_conj z).symm,
    ← Measure.map_map toCyl_meas conjS_meas, h2]

/-! ### From `Candidate` to (5.3) and (5.27) -/

section Bridge
open XXZ.StringsIX.Resonance XXZ.StringsIX.Resonance.Opp.Absolute XXZ.StringsIX.Resonance.Opp.Primitive
open XXZ.StringsIX.Resonance.Opp.General (physicalRate same_area)
open XXZ.StringsIX.Resonance.Opp
open XXZ.AnnalsGibbs.TBA.Plane XXZ.AnnalsGibbs.TBA.Seg XXZ.AnnalsGibbs.TBA.Lim
open XXZ.StringsIX.Segment.Plane (Schedule)

/-- The points (x, θ mod 2π) of StringsIX. -/
abbrev Pt := XXZ.StringsIX.Segment.Plane.Point

/-- Almost every point of the cylinder gives almost every point of its cover, shifted in the phase by a. -/
theorem ae_plane {P : Pt → Prop} (h : ∀ᵐ x ∂(General.horizontal.prod General.angular), P x) (a : ℝ) :
    ∀ᵐ p : ℝ × ℝ, P (p.1, ((p.2 + a : ℝ) : Circ)) := by
  have h1 : ∀ᵐ x : Pt, P x := same_area.ae_le h
  have h2 : ∀ᵐ p : ℝ × ℝ, P (p.1, ((p.2 : ℝ) : Circ)) := by
    rw [Measure.volume_eq_prod] at h1 ⊢
    exact ((QuasiMeasurePreserving.id (volume : Measure ℝ)).prodMap KVl.coe_qmp).ae h1
  refine (ae_shift2 (-a) h2).mono fun p hp => ?_
  rwa [sub_neg_eq_add] at hp

theorem dim_two {α : ℝ} {r : ℕ} (h1 : 1 ≤ r) : 2 ≤ Src.dimD α r := by
  have h := Src.dimD_mono (α := α) le_rfl h1
  rwa [(Src.thermal_row α).1] at h

/-- The edge heights H_l agree. -/
theorem height_eq' (α : ℝ) (w : ℂ) (l : ℕ) : XXZ.StringsIX.Segment.Plane.H (π*α) (cylindrical w) l = edgeH α l w := by
  rw [height_formula]
  have h1 : w / 2 + l * ((π * α : ℝ) * Complex.I) = ((w.re : ℂ) + ((w.im + 2 * l * (π * α) : ℝ) : ℂ) * Complex.I) / 2 := by
    conv_lhs => rw [← Complex.re_add_im w]
    push_cast; ring
  unfold edgeH
  rw [h1, Ang.log_sinh, UCirc_coe, USin_eq, Real.log_sqrt, show w.im + l * (2 * (π*α)) = w.im + 2 * l * (π*α) by ring]
  linarith [Real.one_le_cosh w.re, Real.cos_le_one (w.im + l * (2 * (π*α)))]

/-- The segments of the rows are the strict segments used in `Candidate.tests`. -/
theorem test_row {α : ℝ} {Λ : ℕ∞} (hL : IsLen α Λ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) {w : ℂ} {y : ℝ} (hx : w.re ≠ 0)
    (hw : w.im = Ang.phD α r + y - Src.dimD α r * (π*α)) (hy : |y| < π * (row α r).c) :
    XXZ.StringsIX.Segment.Plane.test (π*α) (Src.dimD α r) (cylindrical w) := by
  have h3 : 2 ≤ Src.dimD α r := dim_two h1
  have h4 : StrictSeg (fun l => edgeH α l w) 0 (Src.dimD α r) := by
    refine (strict_plane hL hx (by omega)).2 ⟨r, h1, h2, rfl, y, hy, 0, ?_⟩
    rw [hw]; push_cast; ring
  refine ⟨h4.1, fun k a b => ?_⟩
  have h5 := h4.2 k a b
  have e0 := height_eq' α w 0
  simp only [height_eq']
  exact h5

/-- The gap of `Candidate.tests` in terms of the potential V(θ,x). -/
theorem gap_VC (κ : FiniteMeasure (OnePoint ℂ)) (t : ℝ) (D : ℕ) (w : ℂ) :
    XXZ.StringsIX.Segment.Plane.Family.gapAt κ (General.Frames.displacement t) D (cylindrical w) =
      VC ((κ : Measure (OnePoint ℂ)).map toCyl) ((w.im + (2*D-1)*t : ℝ) : Circ) w.re -
        VC ((κ : Measure (OnePoint ℂ)).map toCyl) ((w.im + t : ℝ) : Circ) w.re := by
  have h : ∀ j : ℕ, limitPotential κ (projectedKernel id)
      (2 * XXZ.StringsIX.Segment.Plane.spectral (cylindrical w) + General.Frames.displacement t j) =
        VC ((κ : Measure (OnePoint ℂ)).map toCyl) ((w.im + (2*j-1)*t : ℝ) : Circ) w.re := fun j => by
    have h1 : Complex.exp (2 * XXZ.StringsIX.Segment.Plane.spectral (cylindrical w) + General.Frames.displacement t j) =
        Complex.exp (w + ((2*j-1)*t : ℝ) * Complex.I) := by
      rw [Complex.exp_add, lift_exp, ← Complex.exp_add]
      unfold General.Frames.displacement
      congr 1; push_cast; ring
    rw [potential_shift κ h1]
    refine (V_eq κ _).trans ?_
    have e1 : (w + ((2*j-1)*t : ℝ) * Complex.I).im = w.im + (2*j-1)*t := by simp
    have e2 : (w + ((2*j-1)*t : ℝ) * Complex.I).re = w.re := by simp
    rw [e1, e2]
  unfold XXZ.StringsIX.Segment.Plane.Family.gapAt
  rw [h, h]
  congr 3
  push_cast; ring

variable {c : XXZ.StringsIX.Resonance.Model} {hs : c.strip} {κ : FiniteMeasure (OnePoint ℂ)}
  {d : Schedule General.Route.Interval} {ν b z : ℝ} {α : ℝ} {J : ℕ}

/-- (M1) for one row: the integrated rate at the length D_r is I_r. -/
def RateRow (c : XXZ.StringsIX.Resonance.Model) (d : Schedule General.Route.Interval) (z α : ℝ) (I : ℕ → ℝ → ℝ → ℝ) (r : ℕ) :
    Prop :=
  ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → p.1 ≠ 0 → physicalRate c.t d (General.Route.field z) (Src.dimD α r) General.Route.last
    (cylindrical (p.1 + (Ang.phD α r + p.2 - Src.dimD α r * (π*α) : ℝ) * Complex.I)) = I r p.1 p.2

/-- (5.3) for the rows of the table, for the image of κ on the cylinder. -/
theorem diff_of_candidate (hL : IsLen α (J:ℕ∞)) (hα : c.t = π * α) (hc : Candidate hs d ν b z κ) {I : ℕ → ℝ → ℝ → ℝ}
    (M1 : ∀ r : ℕ, 1 ≤ r → r ≤ J → RateRow c d z α I r) : Diff (J:ℕ∞) α I ((κ : Measure (OnePoint ℂ)).map toCyl) := by
  intro r h1 h2
  have h2' : r ≤ J := by exact_mod_cast h2
  filter_upwards [ae_plane hc.tests (Ang.phD α r - Src.dimD α r * (π*α)), M1 r h1 h2', ae_fst_ne] with p hp hm hx hy
  set w : ℂ := p.1 + (Ang.phD α r + p.2 - Src.dimD α r * (π*α) : ℝ) * Complex.I with hw
  have e1 : w.re = p.1 := by simp [hw]
  have e2 : w.im = Ang.phD α r + p.2 - Src.dimD α r * (π*α) := by simp [hw]
  have e3 : ((p.1, ((p.2 + (Ang.phD α r - Src.dimD α r * (π*α)) : ℝ) : Circ)) : Pt) = cylindrical w := by
    unfold cylindrical
    rw [e1, e2, show p.2 + (Ang.phD α r - Src.dimD α r * (π*α)) = Ang.phD α r + p.2 - Src.dimD α r * (π*α) by ring]
  rw [e3, hα] at hp
  have h3 := hp (Src.dimD α r) (test_row hL h1 h2 (by rw [e1]; exact hx) e2 hy)
  have h4 : Src.dimD α r ≠ 1 := by have := dim_two (α := α) h1; omega
  rw [gap_VC, XXZ.StringsIX.Segment.Plane.normalized, ite_eq_right h4, ← hα, hm hy hx, e1, e2, hα] at h3
  have h5 : ((Src.dimD α r : ℕ) : ℝ) = (row α r).u + (row α r).v := by unfold Src.dimD; push_cast; rfl
  rw [show Ang.phD α r + p.2 + ((row α r).u + (row α r).v - 1) * (π*α) =
      Ang.phD α r + p.2 - Src.dimD α r * (π*α) + (2 * Src.dimD α r - 1) * (π*α) by rw [h5]; ring,
    show Ang.phD α r + p.2 - ((row α r).u + (row α r).v - 1) * (π*α) =
      Ang.phD α r + p.2 - Src.dimD α r * (π*α) + π*α by rw [h5]; ring]
  exact h3

/-- D_J α = p. -/
theorem num_eq (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J) : (Src.dimD α J : ℝ) * α = c.p := by
  have h := c.hp
  rw [hα, hsJ] at h
  have h1 : π * ((Src.dimD α J : ℝ) * α) = π * c.p := by rw [mul_comm π (c.p:ℝ), ← h]; ring
  exact mul_left_cancel₀ Real.pi_ne_zero h1

/-- At the length s the first edge is at the height π + y modulo 2π. -/
theorem cyl_last (hJ : Complete α J) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J) (x y : ℝ) :
    cylindrical (x + (Ang.phD α J + y - Src.dimD α J * (π*α) : ℝ) * Complex.I) = cylindrical (x + (π + y : ℝ) * Complex.I) := by
  have h1 := num_eq hα hsJ
  have h2 : Ang.phD α J + y - Src.dimD α J * (π*α) = π + y - 2 * π * c.p := by
    have h3 : ((Src.dimD α J : ℕ) : ℝ) = (row α J).u + (row α J).v := by unfold Src.dimD; push_cast; rfl
    unfold Ang.phD
    rw [hJ.d_last, ← h3, ← h1]; ring
  unfold cylindrical
  refine Prod.ext (by simp) ?_
  change ((((x : ℂ) + (Ang.phD α J + y - Src.dimD α J * (π*α) : ℝ) * Complex.I).im : ℝ) : Circ) =
    ((((x : ℂ) + (π + y : ℝ) * Complex.I).im : ℝ) : Circ)
  rw [show ((x : ℂ) + (Ang.phD α J + y - Src.dimD α J * (π*α) : ℝ) * Complex.I).im = π + y - 2 * π * c.p by rw [h2]; simp,
    show ((x : ℂ) + (π + y : ℝ) * Complex.I).im = π + y by simp, ← sub_eq_zero, ← AddCircle.coe_sub]
  exact (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨-(c.p:ℤ), by rw [zsmul_eq_mul]; push_cast; ring⟩

/-- (5.21) with the local means μ_0, μ_s in place of (5.24). -/
theorem atEdge_eq (b z : ℝ) (w : ℂ) (hw : w ∈ central c.s) : atEdge hs b z w hw =
    (((c.onStrip w hw.1).jSite - (show (c.onStrip w hw.1).strip from ⟨hs.1, hw.2⟩).meanOpp b z) -
      returns c b z (coordinate w)) / 2 := by
  rw [returns_on c b z hw]
  change ((c.onStrip w hw.1).jSite - (show (c.onStrip w hw.1).strip from ⟨hs.1, hw.2⟩).meanOpp b z +
    (c.onStrip w hw.1).mu true b z (Real.cos c.t) - (c.onStrip w hw.1).mu false b z (Real.cos c.t)) / 2 = _
  ring

/-- The derivative in the height. -/
theorem vert {u : ℂ → ℝ} {m : ℂ} {x y : ℝ} (h : Direction u m (x + (π + y : ℝ) * Complex.I)) :
    HasDerivAt (fun y' : ℝ => u (x + (π + y' : ℝ) * Complex.I)) (-m.im) y := by
  have h1 := h Complex.I
  rw [Complex.mul_I_re] at h1
  have h2 := HasDerivAt.comp_sub_const y y (by rw [sub_self]; exact h1)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y' => ?_)
  change u (x + (π + y' : ℝ) * Complex.I) = u (x + (π + y : ℝ) * Complex.I + (y' - y : ℝ) * Complex.I)
  congr 1; push_cast; ring

theorem im_half (a u : ℝ) (S : ℂ) : ((1/2 : ℂ) * ((a : ℂ) - Complex.I * ((-u : ℝ) : ℂ) - S)).im = (u - S.im) / 2 := by
  rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul, Complex.sub_im, Complex.sub_im,
    Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re]
  ring

theorem im_half' (U S : ℂ) : ((U - S) / 2).im = (U.im - S.im) / 2 := by
  rw [show (U - S) / 2 = ((1/2 : ℝ) : ℂ) * (U - S) by push_cast; ring, Complex.im_ofReal_mul, Complex.sub_im]
  ring

/-- The imaginary part of (5.21). -/
theorem calP_im' {s : ℝ} {I : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {x y : ℝ} {U : ℂ}
    (h : HasDerivAt (fun y' => Real.log ‖Complex.sinh (wL (x, π + y') / 2)‖ + I x y') (-U.im) y) :
    (calP s I W x y).im = (U.im - (((s/2 : ℝ) : ℂ) * ∫ u : ℝ, (W u : ℂ) * Complex.tanh (s * (wL (x, y) - u) / 2)).im) / 2 := by
  unfold calP
  rw [h.deriv, im_half]

/-- The integral in (5.24) in the notation of `calP`. -/
theorem odd_calP (s : ℝ) (W : ℝ → ℝ) (u : ℂ) : XXZ.StringsIX.Odd.value (s / 2) W u =
    ((s/2 : ℝ) : ℂ) * ∫ v : ℝ, (W v : ℂ) * Complex.tanh (s * (u - v) / 2) := by
  unfold XXZ.StringsIX.Odd.value
  refine congrArg (fun q : ℂ => ((s/2 : ℝ) : ℂ) * q) (integral_congr_ae (Eventually.of_forall fun v => ?_))
  refine congrArg (fun q : ℂ => (W v : ℂ) * Complex.tanh q) ?_
  push_cast; ring

/-- (5.27) for the limit measure, from the rate at the length s and (5.24). -/
theorem edge_of_candidate (hJ : Complete α J) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J)
    {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} (C : Plane.Competitor α J T ρ τ) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : Prim (J:ℕ∞) α (Plane.holes (J:ℕ∞) T ρ τ) I) (hc : Candidate hs d ν b z κ) (hdb : d.coupling General.Route.last = b)
    (hD : Data (π / c.s) (field hs b z)) (M1 : RateRow c d z α I J)
    (M2 : ∀ u ∈ band (π / c.s), returns c b z u = XXZ.StringsIX.Odd.value (c.s / 2) (fun x => T J x - ρ J x - τ x) u) :
    EdgeV α J T ρ τ ((κ : Measure (OnePoint ℂ)).map toCyl) := by
  obtain ⟨hcs, -⟩ := hJ.rational
  have hcJ : (row α J).c = 1 / c.s := by rw [hcs, hsJ]; rfl
  have hπc : π * (row α J).c = π / c.s := by rw [hcJ]; ring
  have hmem : ∀ x y : ℝ, x ≠ 0 → |y| < π * (row α J).c → (x + (π + y : ℝ) * Complex.I : ℂ) ∈ central c.s := fun x y hx hy => by
    refine ⟨by simpa using hx, ?_⟩
    rw [hπc] at hy
    simpa using hy
  -- the correction is I_J
  have h1 : ∀ᵐ x : ℝ, x ≠ 0 → ∀ y : ℝ, |y| < π * (row α J).c → correction hs b z (x + (π + y : ℝ) * Complex.I) = I J x y := by
    have h2 : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c → p.1 ≠ 0 →
        correction hs b z (p.1 + (π + p.2 : ℝ) * Complex.I) = I J p.1 p.2 := by
      filter_upwards [M1] with p hp hy hx
      have h3 := hp hy hx
      rw [cyl_last hJ hα hsJ, ← hsJ] at h3
      have h4 := rate_last hs hdb z (hmem _ _ hx hy)
      have h5 : c.s ≠ 1 := by have := c.two_le; omega
      rw [XXZ.StringsIX.Segment.Plane.normalized, ite_eq_right h5, h3] at h4
      exact h4.symm
    rw [Measure.volume_eq_prod] at h2
    filter_upwards [Measure.ae_ae_of_ae_prod h2] with x hx hx0
    have hU : IsOpen {y : ℝ | |y| < π * (row α J).c} := isOpen_lt continuous_abs continuous_const
    have e1 : ContinuousOn (fun y : ℝ => correction hs b z (x + (π + y : ℝ) * Complex.I)) {y : ℝ | |y| < π * (row α J).c} :=
      fun y hy => (vert (correction_direction (c := c.onStrip _ (hmem x y hx0 hy).1) ⟨hs.1, (hmem x y hx0 hy).2⟩
        hD)).continuousAt.continuousWithinAt
    have e2 : ContinuousOn (I J x) {y : ℝ | |y| < π * (row α J).c} := fun y hy =>
      (hI.deriv J hJ.one_le le_rfl x y hy).continuousAt.continuousWithinAt
    exact fun y hy => Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' hU.measurableSet).2
      (hx.mono fun y h hy => h hy hx0)) hU e1 e2 hy
  -- the derivative of the potential of the limit measure
  have h2 : ∀ᵐ p : ℝ × ℝ, ∀ hw : (p.1 + (π + p.2 : ℝ) * Complex.I : ℂ) ∈ central c.s,
      gradV κ c.t Complex.I (p.1 + (π + p.2 : ℝ) * Complex.I) = -(atEdge hs b z _ hw).im := by
    have h3 := (MeasurePreserving.symm Complex.measurableEquivRealProd
      Complex.volume_preserving_equiv_real_prod).quasiMeasurePreserving.ae (terminal_derivatives hc.node)
    refine (ae_shift2 (-π) h3).mono fun p hp hw => ?_
    have e : Complex.measurableEquivRealProd.symm (p.1, p.2 - -π) = p.1 + (π + p.2 : ℝ) * Complex.I := by
      apply Complex.ext <;> simp [add_comm]
    rw [e] at hp
    exact (hp hw).2
  refine edge_of_KV hJ C (hI.deriv J hJ.one_le le_rfl) ?_
  have h1' : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 → ∀ y : ℝ, |y| < π * (row α J).c →
      correction hs b z (p.1 + (π + y : ℝ) * Complex.I) = I J p.1 y := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae h1
  filter_upwards [h1', h2] with p hp1 hp2 hy hx
  have hw := hmem p.1 p.2 hx hy
  have k1 := hp2 hw
  rw [gradV_eq] at k1
  have e1 : (p.1 + (π + p.2 : ℝ) * Complex.I : ℂ).im = π + p.2 := by simp
  have e2 : (p.1 + (π + p.2 : ℝ) * Complex.I : ℂ).re = p.1 := by simp
  rw [e1, e2, hα, show π + p.2 - π*α = π + (p.2 - π*α) by ring] at k1
  rw [k1, atEdge_eq]
  -- the vertical derivative of the source and of I_J
  have k2 := vert (potential_direction (c := c.onStrip _ hw.1) ⟨hs.1, hw.2⟩ hD)
  have k3 : HasDerivAt (fun y' => Real.log ‖Complex.sinh (wL (p.1, π + y') / 2)‖ + I J p.1 y')
      (-((c.onStrip _ hw.1).jSite - (show (c.onStrip _ hw.1).strip from ⟨hs.1, hw.2⟩).meanOpp b z).im) p.2 := by
    refine k2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with y' hy'
    rw [← hp1 hx y' hy']
    rfl
  -- the odd part
  have k4 : coordinate (p.1 + (π + p.2 : ℝ) * Complex.I) = wL (p.1, p.2) := by
    unfold coordinate wL; push_cast; ring
  have k5 := M2 _ (from_central hw)
  have k7 : ((((row α J).u + (row α J).v : ℕ) : ℝ)) = c.s := by rw [hsJ]; rfl
  rw [k4, odd_calP] at k5
  rw [k4, k5, calP_im' k3, k7, im_half']

open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection in
/-- The limit of the samples is invariant under complex conjugation. -/
theorem refl_of_strong {per : Bool} {a g : ℝ} {G : General.Frames per c.t a g} (h : Strong hs G d ν b z)
    (k : Candidate hs d ν b z κ) :
    ((κ : Measure (OnePoint ℂ)).map toCyl).map reflCyl = (κ : Measure (OnePoint ℂ)).map toCyl := by
  obtain ⟨u, m, ρ, e, ht, -⟩ := h (fun _ => True) (Frequently.of_forall fun _ => trivial)
  have he : ρ = κ := (candidate e ht).unique k
  subst he
  exact refl_of_pot _ (limit_reflection (p := 1) (length := fun n => (u n).1) (sector := fun n => ((u n).2.1 : ℕ))
    (rows := fun _ => passes per) (D := fun n => equation per (u n).1 (u n).2.1 c.t a g (G.F _ _ (u n).2.2))
    (c := fun n => G.Q _ _ (u n).2.2) (fun n => General.Frames.Extracted.potential e n) (fun n => (G.fixed _ _ (u n).2.2).2)
    (fun n z => G.q_analytic (u n) z) (General.Frames.Extracted.weak e) hyperbolic_measurable
    fun r => hyperbolic_lp (by norm_num) r)

/-- **(1.6) for a measure with the properties proved for the weak limits of the chains**, from the rates at the lengths D_r and
(5.24). -/
theorem strings_of_candidate (hJ : Complete α J) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J)
    {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} (C : Plane.Competitor α J T ρ τ) (hr : Reg (J:ℕ∞) (Plane.holes (J:ℕ∞) T ρ τ))
    {I : ℕ → ℝ → ℝ → ℝ} (hI : Prim (J:ℕ∞) α (Plane.holes (J:ℕ∞) T ρ τ) I) (hc : Candidate hs d ν b z κ)
    (hdb : d.coupling General.Route.last = b) (hD : Data (π / c.s) (field hs b z))
    (M1 : ∀ r : ℕ, 1 ≤ r → r ≤ J → RateRow c d z α I r)
    (M2 : ∀ u ∈ band (π / c.s), returns c b z u = XXZ.StringsIX.Odd.value (c.s / 2) (fun x => T J x - ρ J x - τ x) u)
    (M3 : ν ≤ nuS α J ρ τ)
    (M4 : ((κ : Measure (OnePoint ℂ)).map toCyl).map reflCyl = (κ : Measure (OnePoint ℂ)).map toCyl) :
    (κ : Measure (OnePoint ℂ)).map toCyl = (Plane.target α J ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl) := by
  have h0 := diff_of_candidate hJ.isLen hα hc M1
  refine strings_rational hJ C hr (fun r h1 h2 => dRow hJ.isLen hr hI h0 h1 (by exact_mod_cast h2))
    (edge_of_candidate hJ hα hsJ C hI hc hdb hD (M1 J hJ.one_le le_rfl) M2) M4 ?_
  have h1 : (κ : Measure (OnePoint ℂ)).real univ = ν := hc.total
  rw [measureReal_def, Measure.map_apply toCyl_meas MeasurableSet.univ, preimage_univ, ← measureReal_def, h1]
  exact M3

/-! ### Back to the sphere, and the row data -/

/-- The inverse of `toCyl`: (θ,x) ↦ e^{x+iθ}. -/
def toSph : Cyl → OnePoint ℂ
  | .inl p => (((Real.exp p.2 : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ) : ℂ)
  | .inr true => OnePoint.infty
  | .inr false => ((0 : ℂ) : OnePoint ℂ)

theorem toSph_meas : Measurable toSph := by
  have h1 : Continuous fun p : Circ × ℝ => ((((Real.exp p.2 : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ) : ℂ) : OnePoint ℂ) := by
    refine OnePoint.continuous_coe.comp ?_
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd)).mul
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst))
  have h2 : toSph = Sum.elim (fun p : Circ × ℝ => ((((Real.exp p.2 : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ) : ℂ) : OnePoint ℂ))
      fun b => cond b OnePoint.infty ((0 : ℂ) : OnePoint ℂ) := by
    ext q; rcases q with p | b
    · rfl
    · cases b <;> rfl
  rw [h2]
  exact measurable_fun_sum h1.measurable Measurable.of_discrete

theorem toSph_toCyl (q : OnePoint ℂ) : toSph (toCyl q) = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe q =>
    change toSph (toC (.inl q)) = q
    by_cases hq : q = 0
    · subst hq
      have h1 : toC (.inl 0) = .inr false := by simp [toC]
      rw [h1]; rfl
    · have h1 : toC (.inl q) = .inl (((Complex.arg q : ℝ) : Circ), Real.log ‖q‖) := by simp [toC, hq]
      rw [h1]
      change ((((Real.exp (Real.log ‖q‖) : ℝ) : ℂ) * (AddCircle.toCircle ((Complex.arg q : ℝ) : Circ) : ℂ) : ℂ) : OnePoint ℂ) = q
      rw [toCircle_coe, Real.exp_log (norm_pos_iff.2 hq), Complex.norm_mul_exp_arg_mul_I]

open XXZ.StringsIX.LineMeasures.Cylinder (Base imageAt embed) in
theorem imageAt_eq (θ : Circ) (x : ℝ) : imageAt θ x = toSph (Sum.inl (θ, x)) := by
  unfold imageAt
  have h1 := XXZ.StringsIX.Segment.Plane.spectral_re (x, θ)
  have h2 := XXZ.StringsIX.Segment.Plane.spectral_im (x, θ)
  set v := XXZ.StringsIX.Segment.Plane.spectral (x, θ)
  change ((Complex.exp (2 * v) : ℂ) : OnePoint ℂ) = ((((Real.exp x : ℝ) : ℂ) * (AddCircle.toCircle θ : ℂ) : ℂ) : OnePoint ℂ)
  congr 1
  have h3 : 2 * v = ((x : ℝ) : ℂ) + ((2 * v.im : ℝ) : ℂ) * Complex.I := by
    have h1' : 2 * v.re = x := h1
    apply Complex.ext <;> simp [h1']
  have h2' : ((2 * v.im : ℝ) : Circ) = θ := h2
  rw [h3, Complex.exp_add, ← toCircle_coe, h2', Complex.ofReal_exp]

section Rows
open XXZ.StringsIX.LineMeasures.Cylinder (Base imageAt embed)
open XXZ.StringsIX.LineMeasures (Rows.model Rows.row)

/-- The centre measure ρ(x)dx on x ≠ 0. -/
def rowM (ρ : ℝ → ℝ) : Measure Base := (volume.withDensity fun x => ENNReal.ofReal (ρ x)).comap Subtype.val

theorem base_emb : MeasurableEmbedding (Subtype.val : Base → ℝ) :=
  MeasurableEmbedding.subtype_coe (measurableSet_singleton (0:ℝ)).compl

theorem rowM_map (ρ : ℝ → ℝ) {Y : Type*} [MeasurableSpace Y] {f : ℝ → Y} (hf : Measurable f) :
    (rowM ρ).map (fun x : Base => f x.val) = (volume.withDensity fun x => ENNReal.ofReal (ρ x)).map f := by
  have h1 : (rowM ρ).map (Subtype.val : Base → ℝ) = volume.withDensity fun x => ENNReal.ofReal (ρ x) := by
    unfold rowM
    rw [base_emb.map_comap]
    have h2 : ∀ᵐ x ∂(volume.withDensity fun x => ENNReal.ofReal (ρ x)), x ≠ 0 :=
      (withDensity_absolutelyContinuous volume _).ae_le (Measure.ae_ne volume (0:ℝ))
    exact Measure.restrict_eq_self_of_ae_mem (h2.mono fun x hx => ⟨⟨x, hx⟩, rfl⟩)
  rw [show (fun x : Base => f x.val) = f ∘ Subtype.val from rfl, ← Measure.map_map hf measurable_subtype_coe, h1]

instance (ρ : ℝ → ℝ) : NullSingletonClass (rowM ρ) := ⟨fun x => by
  unfold rowM
  rw [base_emb.comap_apply, image_singleton]
  exact (withDensity_absolutelyContinuous volume _) (measure_singleton _)⟩

theorem row_term (θ : Circ) (ρ : ℝ → ℝ) : (rowM ρ).map (embed θ) =
    (volume.withDensity fun x => ENNReal.ofReal (ρ x)).map fun x => toSph (Sum.inl (θ, x)) := by
  have hf : Measurable fun x : ℝ => toSph (Sum.inl (θ, x)) :=
    toSph_meas.comp (measurable_inl.comp (measurable_const.prodMk measurable_id))
  rw [← rowM_map ρ hf]
  congr 1
  funext x
  exact imageAt_eq θ x.val

/-- The initial phase of the species i. -/
def rowU (α : ℝ) (i : Species) : Circ := ((angle α i 0 : ℝ) : Circ)

/-- (1.6) in the two notations: the measure of the strings of all species of the table. -/
theorem target_rows {Λ : ℕ∞} {t : ℝ} (hα : t = π * α) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) :
    ((Plane.target α Λ ρ τ).map fun p => toSph (Sum.inl (p.2, p.1))) =
      Rows.model embed (fun i : Sp Λ => rowU α i.1) ((2 * t : ℝ) : Circ) (fun i => i.1.len α) (fun i => rowM (spd ρ τ i.1)) := by
  have hm : Measurable fun p : ℝ × Circ => toSph (Sum.inl (p.2, p.1)) := toSph_meas.comp (measurable_inl.comp measurable_swap)
  have hpt : ∀ (i : Sp Λ) (k : ℕ), Measurable fun x : ℝ => ((x, ((angle α i.1 k : ℝ) : Circ)) : ℝ × Circ) :=
    fun i k => by fun_prop
  unfold Plane.target
  rw [Asg.strT_map _ _ _ hpt hm]
  unfold Raw.strT Rows.model
  congr 1
  funext i
  unfold Rows.row
  rw [Measure.sum_fintype]
  have e : ∀ k : Fin (i.1.len α), (rowM (spd ρ τ i.1)).map (embed (rowU α i.1 + (k.val+1) • ((2 * t : ℝ) : Circ))) =
      (volume.withDensity fun x => ENNReal.ofReal (spd ρ τ i.1 x)).map
        fun x => toSph (Sum.inl (((angle α i.1 (k.val+1) : ℝ) : Circ), x)) := fun k => by
    have h1 : rowU α i.1 + (k.val+1) • ((2 * t : ℝ) : Circ) = ((angle α i.1 (k.val+1) : ℝ) : Circ) := by
      unfold rowU
      rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add, hα]
      congr 1
      unfold angle
      rw [nsmul_eq_mul]; push_cast; ring
    rw [h1, row_term]
  rw [Finset.sum_congr rfl fun k _ => e k, Fin.sum_univ_eq_sum_range (fun k => (volume.withDensity fun x =>
    ENNReal.ofReal (spd ρ τ i.1 x)).map fun x => toSph (Sum.inl (((angle α i.1 (k+1) : ℝ) : Circ), x))) (i.1.len α)]
  refine Finset.sum_nbij' (fun k => k - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro k hk; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [show k - 1 + 1 = k by omega]

theorem len_pos {Λ : ℕ∞} (i : Sp Λ) : 0 < i.1.len α := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | U j => exact u_pos α j hi.1
  | V j => exact v_pos α j

theorem rowM_fin {Λ : ℕ∞} (hL : IsLen α Λ) {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} (C : Plane.Competitor α Λ T ρ τ) (i : Sp Λ) :
    IsFiniteMeasure (rowM (spd ρ τ i.1)) := by
  have h1 : Integrable (spd ρ τ i.1) := (Dn_of_competitor hL C).int i (len_pos i)
  have h2 : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (spd ρ τ i.1 x)) :=
    isFiniteMeasure_withDensity_ofReal h1.2
  refine ⟨?_⟩
  unfold rowM
  rw [base_emb.comap_apply]
  exact measure_lt_top _ _

/-- The hypothesis `he` of `FarIXPhysical.assigned_of_edges` and `Opp.Absolute.assigned_ensembles`: the limit measure κ is the
measure of the strings.  `C`, `hr`, `hI`: a solution of (4.18)-(4.22) with regular holes and the functions I_r of (4.28).
`M1`: the rates of the chain at the lengths D_r are I_r.  `M2`: (5.24).  `M3`: the strings have at least the mass of κ.
`M4`: conjugation symmetry. -/
theorem rows_of_candidate (hJ : Complete α J) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J)
    {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} (C : Plane.Competitor α J T ρ τ) (hr : Reg (J:ℕ∞) (Plane.holes (J:ℕ∞) T ρ τ))
    {I : ℕ → ℝ → ℝ → ℝ} (hI : Prim (J:ℕ∞) α (Plane.holes (J:ℕ∞) T ρ τ) I) (hc : Candidate hs d ν b z κ)
    (hdb : d.coupling General.Route.last = b) (hD : Data (π / c.s) (field hs b z))
    (M1 : ∀ r : ℕ, 1 ≤ r → r ≤ J → RateRow c d z α I r)
    (M2 : ∀ u ∈ band (π / c.s), returns c b z u = XXZ.StringsIX.Odd.value (c.s / 2) (fun x => T J x - ρ J x - τ x) u)
    (M3 : ν ≤ nuS α J ρ τ)
    (M4 : ((κ : Measure (OnePoint ℂ)).map toCyl).map reflCyl = (κ : Measure (OnePoint ℂ)).map toCyl) :
    (κ : Measure (OnePoint ℂ)) =
      Rows.model embed (fun i : Sp (J:ℕ∞) => rowU α i.1) (inc c) (fun i => i.1.len α) (fun i => rowM (spd ρ τ i.1)) := by
  have h1 := strings_of_candidate hJ hα hsJ C hr hI hc hdb hD M1 M2 M3 M4
  have h2 : (κ : Measure (OnePoint ℂ)) = ((κ : Measure (OnePoint ℂ)).map toCyl).map toSph := by
    rw [Measure.map_map toSph_meas toCyl_meas, show toSph ∘ toCyl = id from funext toSph_toCyl, Measure.map_id]
  have h3 : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  rw [h2, h1, Measure.map_map toSph_meas h3]
  exact target_rows hα ρ τ


end Rows

end Bridge

#print axioms gradV_eq
#print axioms refl_of_pot
#print axioms strings_of_candidate
#print axioms rows_of_candidate

end XXZ.AnnalsGibbs.TBA.Bridge.Rows
end
