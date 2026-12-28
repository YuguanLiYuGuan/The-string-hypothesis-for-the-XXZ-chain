import Bridge.Segment5
import StringsIX.VertHotLimit
import StringsIX.AllIXConclusion
import StringsIX.OppIXPrimitiveStrict
import StringsIX.SplitIXDerThermal
import AnnalsGibbs.ClaudeTBAHarm
import AnnalsGibbs.ClaudeTBASplitC3

/-!
Theorem A(i), (ii) for the actual chains, Δ = cos πα, 0 < α ≤ 1/2, both kinds of ends, for the laws with M_L/L → ν and for the
full Gibbs law.

StringsIX proves (5.3) and, at rational angles, (5.23) for the weak limits of the root measures.  The limit measure is identified
here with the measure (1.6) of the solution of the TBA equations (4.22) (Lemma 4.5), and the theorems of StringsIX on the
assignment of roots to strings apply.  Premises of the final theorems `thmA_actual_mid`, `thmA_actual_irrational_mid`:

* `hr`: Rellich's theorem on analytic eigenvectors of normal families (published; rational angles only);
* `hc`: exponential clustering of thermal states in the form of Bergamaschi and Chen (preprint; not needed at b = 0);
* `hP`: the pressure of the chain is the function P of (4.27), p = P;
* `hmid` = `Mid428`: the boundary values (P3), Im d_{D_r}(x) = πf_{D_r}(x);
* `h524` = `Returns524`: the odd part (5.24) (rational angles only).

The last two are needed at the z with p_z(b,z) = ν - 1/2 only.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rows
open Axis Ang Plane Seg Lim
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Rellich)
open XXZ.StringsIX.Resonance XXZ.StringsIX.Resonance.Opp XXZ.StringsIX.Resonance.Opp.Absolute
open XXZ.StringsIX.Resonance.Opp.Primitive
open XXZ.StringsIX.Resonance.Opp.General (physicalRate)
open XXZ.StringsIX.Segment.Plane (Schedule)
open XXZ.StringsIX.LineMeasures.Cylinder (Base embed)
open XXZ.StringsIX.LineMeasures (Rows.model Rows.row)
open XXZ.AnnalsGibbs.Gibbs.Bond (pressure)
open XXZ.StringsIX.Resonance.Model (BergamaschiChen uniformBulk)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {c : XXZ.StringsIX.Resonance.Model} {hs : c.strip} {κ : FiniteMeasure (OnePoint ℂ)}
  {d : Schedule General.Route.Interval} {ν b z : ℝ} {α : ℝ} {J : ℕ} {Λ : ℕ∞}

/-! ### The strings of the solution at (b,z) -/

/-- The members of a string of the species i have the phases startS α i + k·2πα, 1 ≤ k ≤ lenS α i. -/
abbrev startS (α : ℝ) (i : Sp Λ) : Circ := rowU α i.1

/-- The step 2πα between the phases of neighbouring members of a string. -/
abbrev stepS (α : ℝ) : Circ := ((2 * (π*α) : ℝ) : Circ)

/-- The length of the strings of the species i. -/
abbrev lenS (α : ℝ) (i : Sp Λ) : ℕ := i.1.len α

/-- The measure of the centres of the species i for the solution of the TBA equations at (b,z), with the density ρ_j of (4.22). -/
abbrev centS (Λ : ℕ∞) (α b z : ℝ) (i : Sp Λ) : Measure Base := rowM (spd (rhoE Λ α b z) (tauE Λ α b z) i.1)

/-! ### The rates at the end of the schedule -/

open Classical in
/-- `physicalRate` at the end of the schedule, a function of (b,z) only: ½(H_D - H_0) + ∫_0^y Im d_D(x+iv) dv. -/
def rateAt (t b z : ℝ) (D : ℕ) (p : Pt) : ℝ := if h : Nonempty (General.Cut t p (D-2)) then h.some.rate b z else 0

theorem physicalRate_last (hdb : d.coupling General.Route.last = b) (t z : ℝ) (D : ℕ) (p : Pt) :
    physicalRate t d (General.Route.field z) D General.Route.last p = rateAt t b z D p := by
  unfold physicalRate rateAt
  rw [hdb, field_final]

/-- (4.28) for the actual rates: ½(H_D - H_0) + ∫_0^y Im d_D = I_{D_r}(x,y) for every row r ≤ Λ, almost everywhere. -/
def Rates428 (α : ℝ) (Λ : ℕ∞) (b z : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → p.1 ≠ 0 →
    rateAt (π*α) b z (Src.dimD α r) (cylindrical (p.1 + (Ang.phD α r + p.2 - Src.dimD α r * (π*α) : ℝ) * Complex.I)) =
      JD α (hE Λ α b z) r p.1 p.2

/-- **(5.24) for the chain**: μ_0(w) - μ_s(w) = (s/2)∫W(v) tanh(s(u-v)/2) dv for w = u + iπ, Re u ≠ 0, |Im u| < π/s, with
W = T_J - ρ_J - τ.  `returns c b z u` is μ_0 - μ_s for the sums μ_a of the local expectations (5.17). -/
def Returns524 (c : XXZ.StringsIX.Resonance.Model) (α : ℝ) (J : ℕ) (b z : ℝ) : Prop :=
  ∀ u ∈ band (π / c.s), returns c b z u = XXZ.StringsIX.Odd.value (c.s / 2) (WE α J b z) u

/-! ### (4.28) from the values on the midline -/

section Mid
open XXZ.Step61.Site.Fusion.Spin.MetricForm.Line (phase)
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.StringsIX.SplitIX (interior_of_strip)

/-- The condition of a strict segment of length M+2 in the strip of the phase 0 or π. -/
def SineC (M : ℕ) (t : ℝ) (bit : Bool) : Prop := ∀ k : ℕ, 0 < k → k ≤ M+1 →
  0 < Real.cos (phase bit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t)

theorem phase_cases (bit : Bool) : (bit = false ∧ phase bit = 0) ∨ (bit = true ∧ phase bit = π) := by
  cases bit
  · left; exact ⟨rfl, by simp [phase]⟩
  · right; exact ⟨rfl, by simp [phase]⟩

theorem same_bit {M : ℕ} {t : ℝ} {a b : Bool} (ha : SineC M t a) (hb : SineC M t b) : a = b := by
  have h1 := ha 1 one_pos (by omega)
  have h2 := hb 1 one_pos (by omega)
  rcases phase_cases a with ⟨ra, pa⟩ | ⟨ra, pa⟩ <;> rcases phase_cases b with ⟨rb, pb⟩ | ⟨rb, pb⟩
  · rw [ra, rb]
  · rw [pa, Real.cos_zero] at h1; rw [pb, Real.cos_pi] at h2; linarith
  · rw [pa, Real.cos_pi] at h1; rw [pb, Real.cos_zero] at h2; linarith
  · rw [ra, rb]

/-- One height of the strip of the row r, by phase, sines and distances. -/
theorem row_cut (hL : IsLen α Λ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) {y : ℝ} (hy : |y| < π * (row α r).c) :
    ∃ bit : Bool, SineC (Src.dimD α r - 2) (π*α) bit ∧ ∃ δ : ℝ, (∀ k : ℕ, 0 < k → k ≤ Src.dimD α r - 2 + 1 → ∀ j : ℤ,
      δ ≤ |k*(π*α) - j*π|) ∧ ∃ n : ℤ, |Ang.phD α r + y - phase bit + 2*π*n| < δ := by
  have hd := dim_two (α := α) h1
  set W : ℂ := (1:ℝ) + (Ang.phD α r + y - Src.dimD α r * (π*α) : ℝ) * Complex.I with hW
  have e1 : W.re = 1 := by simp [hW]
  have e2 : W.im = Ang.phD α r + y - Src.dimD α r * (π*α) := by simp [hW]
  have h3 := test_row hL h1 h2 (w := W) (by rw [e1]; exact one_ne_zero) e2 hy
  rw [show Src.dimD α r = Src.dimD α r - 2 + 2 by omega] at h3
  obtain ⟨X⟩ := General.Cut.obtain_cut (by change W.re ≠ 0; rw [e1]; exact one_ne_zero) h3
  refine ⟨X.side, X.sine, X.width, X.dist, ?_⟩
  have a1 := X.inside.2
  have a2 := XXZ.StringsIX.Segment.Plane.spectral_im (cylindrical W)
  change ((2 * (XXZ.StringsIX.Segment.Plane.spectral (cylindrical W)).im : ℝ) : Circ) = ((W.im : ℝ) : Circ) at a2
  have a3 : ((2 * (XXZ.StringsIX.Segment.Plane.spectral (cylindrical W)).im - W.im : ℝ) : Circ) = 0 := by
    rw [AddCircle.coe_sub, a2, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (2*π)).1 a3
  have a4 : (XXZ.StringsIX.Segment.Plane.spectral (cylindrical W)).im = X.w.im + X.n * π := by
    have h := congrArg Complex.im X.lift_eq
    rw [h, Complex.add_im, Complex.mul_I_im]
    congr 1
    rw [show ((X.n : ℂ) * (Real.pi : ℂ)) = ((X.n * π : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have a5 : (((Src.dimD α r - 2 : ℕ) : ℝ) + 2) = Src.dimD α r := by
    have : ((Src.dimD α r - 2 + 2 : ℕ) : ℝ) = Src.dimD α r := by congr 1; omega
    rw [← this]; push_cast; ring
  refine ⟨m - X.n, ?_⟩
  have a6 : Twisted.height (Src.dimD α r - 2) X.side (π*α) X.w = Ang.phD α r + y - phase X.side + 2*π*((m - X.n : ℤ) : ℝ) := by
    unfold Twisted.height
    rw [a5]
    rw [zsmul_eq_mul] at hm
    push_cast
    linear_combination (-2) * a4 - hm + e2
  rw [← a6]
  exact a1

theorem int_small {q : ℤ} (h : |(q:ℝ) * π| < π/2) : q = 0 := by
  have hπ := Real.pi_pos
  by_contra hq
  have h1 : (1:ℝ) ≤ |(q:ℝ)| := by exact_mod_cast Int.one_le_abs hq
  rw [abs_mul, abs_of_pos hπ] at h
  nlinarith

/-- The strip |y| < πc_r of the row r satisfies the conditions of the strict strips. -/
theorem row_strip (hL : IsLen α Λ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) :
    ∃ bit : Bool, SineC (Src.dimD α r - 2) (π*α) bit ∧ (∃ n : ℤ, Ang.phD α r = phase bit + 2*π*n) ∧
      ∀ k : ℕ, 0 < k → k ≤ Src.dimD α r - 2 + 1 → ∀ j : ℤ, π * (row α r).c ≤ |k*(π*α) - j*π| := by
  have hπ := Real.pi_pos
  have h0 := hL.pos
  have h12 := hL.le_half
  have hI := (hL.adm h1 h2).inv r le_rfl
  have hc : 0 < π * (row α r).c := mul_pos hπ hI.c_pos
  have hc1 : (row α r).c ≤ 1 := hI.c_le.trans ((hL.A_le h1 h2).trans (by linarith))
  obtain ⟨bit, hs, δ, hδ, n, hn⟩ := row_cut hL h1 h2 (y := 0) (by simpa using hc)
  have hδ2 : δ ≤ π/2 := by
    have h := hδ 1 one_pos (by omega) 0
    rw [Nat.cast_one, one_mul, Int.cast_zero, zero_mul, sub_zero, abs_of_pos (mul_pos hπ h0)] at h
    nlinarith
  obtain ⟨m, hm⟩ := Ang.phD_int α r
  have e1 : Ang.phD α r = phase bit - 2*π*n := by
    have h3 := hn.trans_le hδ2
    rw [hm] at h3 ⊢
    rcases phase_cases bit with ⟨-, pb⟩ | ⟨-, pb⟩
    · rw [pb] at h3 ⊢
      have h4 := int_small (q := m + 2*n) (by push_cast; convert h3 using 2; ring)
      have h5 : (m:ℝ) + 2*n = 0 := by exact_mod_cast h4
      linear_combination π * h5
    · rw [pb] at h3 ⊢
      have h4 := int_small (q := m - 1 + 2*n) (by push_cast; convert h3 using 2; ring)
      have h5 : (m:ℝ) - 1 + 2*n = 0 := by exact_mod_cast h4
      linear_combination π * h5
  refine ⟨bit, hs, ⟨-n, by rw [e1]; push_cast; ring⟩, fun k hk hk2 j => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨bit', hs', δ', hδ', n', hn'⟩ := row_cut hL h1 h2 (y := |k*(π*α) - j*π|) (by rw [abs_abs]; exact hlt)
  obtain rfl := same_bit hs hs'
  have b1 := hn'.trans_le (hδ' k hk hk2 j)
  set y := |k*(π*α) - j*π|
  have hy0 : 0 ≤ y := abs_nonneg _
  have hy1 : y < π := by nlinarith
  rw [e1, show phase bit - 2*π*n + y - phase bit + 2*π*n' = y + 2*π*((n' - n : ℤ) : ℝ) by push_cast; ring] at b1
  rcases lt_trichotomy (n' - n) 0 with hq | hq | hq
  · have hq' : ((n' - n : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hq
    have := (abs_lt.1 b1).1
    nlinarith
  · rw [hq, Int.cast_zero, mul_zero, add_zero, abs_of_nonneg hy0] at b1
    exact lt_irrefl _ b1
  · have hq' : (1:ℝ) ≤ ((n' - n : ℤ) : ℝ) := by exact_mod_cast hq
    have := (abs_lt.1 b1).2
    nlinarith

theorem cyl_shift {w w' : ℂ} (n : ℤ) (h1 : w.re = w'.re) (h2 : w.im = w'.im + 2*π*n) : cylindrical w = cylindrical w' := by
  unfold cylindrical
  refine Prod.ext h1 ?_
  change ((w.im : ℝ) : Circ) = ((w'.im : ℝ) : Circ)
  rw [h2, AddCircle.coe_add, show 2*π*(n:ℝ) = n • (2*π) by rw [zsmul_eq_mul]; ring, AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero, add_zero]

/-- The constant schedule. -/
def cs (b : ℝ) : Schedule Unit where
  m _ L := ⟨L/2, by omega⟩
  interior := ⟨1/4, by norm_num, by
    filter_upwards [eventually_ge_atTop 4] with L hL _
    have h1 : (L:ℝ) - 1 ≤ 2 * ((L/2 : ℕ) : ℝ) := by
      have : L - 1 ≤ 2 * (L/2) := by omega
      have h : ((L - 1 : ℕ) : ℝ) ≤ 2 * ((L/2 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h
    have h2 : 2 * ((L/2 : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : 2 * (L/2) ≤ L)
    have h3 : (4:ℝ) ≤ L := by exact_mod_cast hL
    constructor <;> linarith⟩
  coupling _ := b
  compact := by simp

theorem rateAt_cs (t b z : ℝ) (D : ℕ) (p : Pt) : rateAt t b z D p = physicalRate t (cs b) (fun _ => z) D () p := by
  unfold physicalRate rateAt
  rfl

/-- **(P3) for the chain**: Im d_{D_r}(x) = πf_{D_r}(x) for all rows r and all real x ≠ 0, with f_{D_r} of (4.28).  `centred` is
d_D at the point x + iφ, where φ = 0 or π is the phase of the strip of the row r (`SineC`). -/
def Mid428 (α : ℝ) (Λ : ℕ∞) (b z : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ (bit : Bool) (hp : SineC (Src.dimD α r - 2) (π*α) bit) (x : ℝ), x ≠ 0 →
    (centred (Src.dimD α r - 2) (interior_of_strip hp) bit b z x).im = π * fDf α (fun i => (hole α b z i).fn) r x

theorem edge_bit {r : ℕ} (h1 : 1 ≤ r) {bit : Bool} {n : ℤ} (hn : Ang.phD α r = phase bit + 2*π*n) (x y : ℝ) :
    edge (Src.dimD α r - 2) (π*α) bit (Src.dimD α r - 2 + 2) (x + y * Complex.I) =
      edgeH α ((row α r).u + (row α r).v) (wP α r (x, y)) := by
  have hd := dim_two (α := α) h1
  have hD : Src.dimD α r - 2 + 2 = (row α r).u + (row α r).v := by unfold Src.dimD at hd ⊢; omega
  have a5 : (((Src.dimD α r - 2 : ℕ) : ℂ) + 2) = ((row α r).u + (row α r).v : ℕ) := by rw [← hD]; push_cast; ring
  set D := (row α r).u + (row α r).v
  have e : edge (Src.dimD α r - 2) (π*α) bit (Src.dimD α r - 2 + 2) (x + y * Complex.I) =
      edgeH α D (x + (phase bit + y - D * (π*α) : ℝ) * Complex.I) := by
    unfold edge edgeH height Primitive.site
    congr 3
    have h3 : (Twisted.grid (π*α)).u (Twisted.start (Src.dimD α r - 2) (π*α) (shift (phase bit) (x + y * Complex.I)))
        (Src.dimD α r - 2 + 2) = ((x + y * Complex.I : ℂ) + phase bit * Complex.I - (((Src.dimD α r - 2 : ℕ) : ℂ) + 2) *
          XXZ.Step61.Site.Fusion.Spin.MetricForm.Line.anisotropy (π*α)) / 2 + ((Src.dimD α r - 2 + 2 : ℕ) : ℂ) *
          XXZ.Step61.Site.Fusion.Spin.MetricForm.Line.anisotropy (π*α) := by
      unfold Twisted.start shift Ends.u Ends.η Twisted.grid XXZ.Step61.Site.Fusion.Spin.MetricForm.Line.anisotropy
      dsimp only
      ring
    rw [h3, a5, hD]
    unfold XXZ.Step61.Site.Fusion.Spin.MetricForm.Line.anisotropy
    push_cast; ring
  rw [e, ← height_eq', ← height_eq']
  congr 1
  refine (cyl_shift n ?_ ?_).symm
  · unfold wP; simp
  · have h6 : (D:ℝ) = (row α r).u + (row α r).v := by simp only [D]; push_cast; rfl
    unfold wP; rw [hn, h6]; simp; ring

/-- **(4.28) from the midline.**  The rates at the lengths D_r are the functions I_{D_r} of (4.28) if Im d_{D_r}(x) = πf_{D_r}(x)
for all real x ≠ 0. -/
theorem rates_of_mid (hL : IsLen α Λ) (hu : uniformBulk b z (Real.cos (π*α))) (h : Mid428 α Λ b z) : Rates428 α Λ b z := by
  intro r h1 h2
  have hπ := Real.pi_pos
  have hd2 := dim_two (α := α) h1
  have ht : 0 ≤ π*α := (mul_pos hπ hL.pos).le
  have hI := (hL.adm h1 h2).inv r le_rfl
  have hc : 0 < π * (row α r).c := mul_pos hπ hI.c_pos
  obtain ⟨bit, hp, ⟨n, hn⟩, hd⟩ := row_strip hL h1 h2
  obtain ⟨j1, j2, j3⟩ := exists_I hL b z h1 h2
  obtain ⟨r1, -⟩ := rate_structure ht hp hd (cs b) (fun _ => z) () hu
  have key : ∀ w ∈ band (π * (row α r).c), Primitive.rate (Src.dimD α r - 2) (π*α) bit (cs b) (fun _ => z) () w -
      JD α (hE Λ α b z) r w.re w.im = 0 := by
    intro w hw
    refine Inv.harm_unique (E := {0}) hc isClosed_singleton (u := fun w => Primitive.rate (Src.dimD α r - 2) (π*α) bit (cs b)
      (fun _ => z) () w - JD α (hE Λ α b z) r w.re w.im) (fun v hv => ?_) (fun x hx => ?_) (fun x hx => ?_) ⟨hw.2, hw.1⟩
    · exact (r1 v ⟨hv.2, hv.1⟩).sub (j1 v hv.1)
    · have hx' : ((x:ℝ):ℂ) ∈ band (π * (row α r).c) := ⟨by simpa using hx, by simpa using hc⟩
      rw [(rate_normal_strip ht hp hd hx' (cs b) (fun _ => z) () hu).1, Complex.ofReal_re, Complex.ofReal_im, j2, sub_zero]
    · have hx0 : x ≠ 0 := by simpa using hx
      have hx' : ((x:ℝ):ℂ) ∈ band (π * (row α r).c) := ⟨by simpa using hx, by simpa using hc⟩
      have k1 := (rate_normal_strip ht hp hd hx' (cs b) (fun _ => z) () hu).2
      have k2 := (edge_direction (show ((x:ℝ):ℂ).re ≠ 0 by simpa using hx0) (Src.dimD α r - 2) (π*α) bit
        (Src.dimD α r - 2 + 2)).vertical
      have k3 := edge_kernel (hL.adm h1 h2) h1 le_rfl x
      have k4 := k2.unique (k3.congr_of_eventuallyEq (Eventually.of_forall fun y => edge_bit h1 hn x y))
      have k5 := h r h1 h2 bit hp x hx0
      have k6 := k1.sub (j3 x)
      refine (k6.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      · change (centred (Src.dimD α r - 2) (interior_of_strip hp) bit b z x).im - _ - _ = 0
        rw [k5]
        unfold XDf
        linear_combination k4
      · simp
  refine Eventually.of_forall fun p hy hx => ?_
  have h3 := key (p.1 + p.2 * Complex.I) ⟨by simpa using hx, by simpa using hy⟩
  have h4 : ((p.1 : ℂ) + p.2 * Complex.I).re = p.1 := by simp
  have h5 : ((p.1 : ℂ) + p.2 * Complex.I).im = p.2 := by simp
  rw [h4, h5] at h3
  have a5 : (((Src.dimD α r - 2 : ℕ) : ℂ) + 2) = Src.dimD α r := by
    have : ((Src.dimD α r - 2 + 2 : ℕ) : ℂ) = Src.dimD α r := by congr 1; omega
    rw [← this]; push_cast; ring
  rw [← sub_eq_zero.1 h3, rateAt_cs]
  unfold Primitive.rate
  rw [show Src.dimD α r - 2 + 2 = Src.dimD α r by omega]
  congr 1
  refine cyl_shift n ?_ ?_
  · unfold Twisted.start XXZ.Step61.Site.Fusion.Spin.MetricForm.Line.anisotropy shift
    rw [a5]; simp; ring
  · unfold Twisted.start XXZ.Step61.Site.Fusion.Spin.MetricForm.Line.anisotropy shift
    rw [a5, hn]; simp; ring

theorem bulk_of {b : ℝ} (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B) (z Δ : ℝ) : uniformBulk b z Δ := by
  rcases hc with hc | hc
  · rw [hc]; exact XXZ.StringsIX.Resonance.Model.bulk_zero z _
  · exact XXZ.StringsIX.Resonance.Model.bulk_cited hc b z _

end Mid

/-! ### Rational angles -/

/-- **The limit of the root measures of the chains is the measure (1.6)**, rational 0 < α ≤ 1/2, from p = P, (4.28), (5.24). -/
theorem sourceLimit_rows (hs : c.strip) (hJ : Complete α J) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J) {ν b : ℝ}
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hr : ∀ L (k : Fin (L+1)), Rellich (XXZ.Sector L k))
    (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B) (hP : ∀ z, pressure b (Real.cos c.t) z = Pr α b z)
    (h428 : ∀ z, HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z → Rates428 α J b z)
    (h524 : ∀ z, HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z → Returns524 c α J b z)
    {a g φ : ℝ} {G : General.Frames false c.t a g} {P : General.Frames true c.t φ 0} (hG : Preset c G) (hQ : Preset c P) :
    ∃ z : ℝ, z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z ∧ nuE J α b z = ν ∧
      (sourceLimit hs ν b : Measure (OnePoint ℂ)) = Rows.model embed (startS (Λ := J) α) (inc c) (lenS α) (centS J α b z) := by
  have hL := hJ.isLen
  have ht : c.t ∈ Ioo (0:ℝ) π := by
    rw [hα]; constructor <;> nlinarith [Real.pi_pos, hL.pos, hL.le_half]
  let m : (L : ℕ) → Fin (L+1) :=
    fun L => ⟨⌊ν * L⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by nlinarith [(Nat.cast_nonneg L : (0:ℝ) ≤ L)]))⟩
  have hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν) :=
    (tendsto_nat_floor_mul_div_atTop hν.le).comp tendsto_natCast_atTop_atTop
  obtain ⟨z, d, hz, hD, hM, hB, hj⟩ := fixed_joint hs hr ht hν hν' hc hm hG hQ
  have hd : Data (π / c.s) (field hs b z) := data_of_frames hs P hν (by linarith) hm hD (bulk_of hc z _)
  have hd2 : HasDerivAt (fun z => Pr α b z) (ν-1/2) z := by
    rw [show (fun z => Pr α b z) = pressure b (Real.cos c.t) from funext fun z => (hP z).symm]; exact hD
  have e1 : nuE J α b z = ν := by linarith [(hasDerivAt_Pr_z hL b z).unique hd2]
  refine ⟨z, hz, hD, e1, rows_of_candidate hJ hα hsJ (eqComp hL b z) (eq_reg hL b z) (eq_prim_J hL b z) hj.source hB hd
    (fun r h1 h2 => ?_) (h524 z hD) e1.ge (refl_of_strong hj.open_strong hj.source)⟩
  refine (h428 z hD r h1 (by exact_mod_cast h2)).mono fun p hp hy hx => ?_
  rw [physicalRate_last hB, hα]
  exact hp hy hx

/-- Theorem A(i), (ii) at rational angles with the premise (P3) in the integrated form (4.28), `Rates428`. -/
theorem thmA_actual (hs : c.strip) (hJ : Complete α J) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J) {ν b : ℝ}
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hr : ∀ L (k : Fin (L+1)), Rellich (XXZ.Sector L k))
    (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B) (hP : ∀ z, pressure b (Real.cos c.t) z = Pr α b z)
    (h428 : ∀ z, HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z → Rates428 α J b z)
    (h524 : ∀ z, HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z → Returns524 c α J b z)
    {a g φ : ℝ} {G : General.Frames false c.t a g} {P : General.Frames true c.t φ 0} {F : General.Frames false c.t (-a) (-g)}
    {R : General.Frames true c.t (-φ) 0} (hG : Preset c G) (hQ : Preset c P) (hF : Preset c F) (hR : Preset c R) :
    ∃ z : ℝ, z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z ∧ nuE J α b z = ν ∧
      (sourceLimit hs ν b : Measure (OnePoint ℂ)) = Rows.model embed (startS (Λ := J) α) (inc c) (lenS α) (centS J α b z) ∧
      FullG G F b z ν (startS (Λ := J) α) (inc c) (lenS α) (centS J α b z) ∧
      FullP P R b z ν (startS (Λ := J) α) (inc c) (lenS α) (centS J α b z) ∧
      ∀ m : (L : ℕ) → Fin (L+1), Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν) →
        ∃ d : Schedule General.Route.Interval, d.m General.Route.last = m ∧ d.coupling General.Route.last = b ∧
          Joint hs G P d ν b z ∧ Absolute.Fixed G P d ν (startS (Λ := J) α) (inc c) (lenS α) (centS J α b z) := by
  have ht : c.t ∈ Ioo (0:ℝ) π := by
    rw [hα]; constructor <;> nlinarith [Real.pi_pos, hJ.isLen.pos, hJ.isLen.le_half]
  obtain ⟨z, hz, hD, e1, he⟩ := sourceLimit_rows hs hJ hα hsJ hν hν' hr hc hP h428 h524 hG hQ
  have : ∀ i : Sp (J:ℕ∞), IsFiniteMeasure (centS J α b z i) := rowM_fin hJ.isLen (eqComp hJ.isLen b z)
  obtain ⟨z', hz', hD', x, y, h⟩ := assigned_ensembles hs hr ht hν hν' hc he len_pos hG hQ hF hR
  obtain rfl : z' = z := (XXZ.AnnalsGibbs.Gibbs.Bond.field_unique b (Real.cos c.t) hν hν').unique ⟨hz', hD'⟩ ⟨hz, hD⟩
  exact ⟨z', hz', hD', e1, he, x, y, h⟩

/-- **Theorem A(i), (ii) for the finite chains, Δ = cos πα, 0 < α ≤ 1/2 rational.**  Here c.t = πα = πp/s with p, s coprime, G, F
are the open chains with the ratios (a,g), (-a,-g) of the end fields, P, R the periodic chains with the twists φ, -φ, and the
joint eigenvectors and Baxter polynomials are the prescribed ones of Section 2.2 (`Preset`; they exist by `hr`).  For z ≤ 0 with
p_z(b,z) = ν - 1/2 the common limit of the root measures is the measure of the strings with the densities ρ_j of (4.22), and the
assignment of the roots to these strings holds for the full Gibbs law (`FullG`, `FullP`; minority roots) and for all laws with
M_L/L → ν (`Joint` contains the weak convergence, `Fixed` the assignment). -/
theorem thmA_actual_mid (hs : c.strip) (hJ : Complete α J) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J) {ν b : ℝ}
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hr : ∀ L (k : Fin (L+1)), Rellich (XXZ.Sector L k))
    (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B) (hP : ∀ z, pressure b (Real.cos c.t) z = Pr α b z)
    (hmid : ∀ z, HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z → Mid428 α J b z)
    (h524 : ∀ z, HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z → Returns524 c α J b z)
    {a g φ : ℝ} {G : General.Frames false c.t a g} {P : General.Frames true c.t φ 0} {F : General.Frames false c.t (-a) (-g)}
    {R : General.Frames true c.t (-φ) 0} (hG : Preset c G) (hQ : Preset c P) (hF : Preset c F) (hR : Preset c R) :
    ∃ z : ℝ, z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z ∧ nuE J α b z = ν ∧
      (sourceLimit hs ν b : Measure (OnePoint ℂ)) = Rows.model embed (startS (Λ := J) α) (inc c) (lenS α) (centS J α b z) ∧
      FullG G F b z ν (startS (Λ := J) α) (inc c) (lenS α) (centS J α b z) ∧
      FullP P R b z ν (startS (Λ := J) α) (inc c) (lenS α) (centS J α b z) ∧
      ∀ m : (L : ℕ) → Fin (L+1), Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν) →
        ∃ d : Schedule General.Route.Interval, d.m General.Route.last = m ∧ d.coupling General.Route.last = b ∧
          Joint hs G P d ν b z ∧ Absolute.Fixed G P d ν (startS (Λ := J) α) (inc c) (lenS α) (centS J α b z) :=
  thmA_actual hs hJ hα hsJ hν hν' hr hc hP
    (fun z hz => rates_of_mid hJ.isLen (hα ▸ bulk_of hc z _) (hmid z hz)) h524 hG hQ hF hR

/-! ### Irrational angles -/

section Irr
open XXZ.StringsIX (Prob.Weights Prob.large Assign.Plans)
open XXZ.StringsIX.Segment.Plane (Index)
open XXZ.StringsIX.Ensemble (Vanishes spliced)
variable {t : ℝ} {per : Bool} {a g : ℝ} {G : General.Frames per t a g}

section Assign
variable {I : Type} (u : I → Circ) (step : Circ) (l : I → ℕ) (ξ : I → Measure Base)

/-- The assignment of the roots of open chains under the law w: finite plans of strings with centres in (0,∞), the centre measures
ξ_i and boxes shrinking to 0, which contain all but o(L) roots (`Coverage`), such that with probability tending to 1 the roots
contain these strings as disjoint families, each together with its image under w ↦ -w (`OpenMatch`). -/
def OpenAt (w : Prob.Weights Index) (G : General.Frames false t a g) (ν : ℝ) : Prop :=
  ∃ (S : Assign.Plans u step l ξ (Ioi 0) 2 ν) (q : ℕ → ℕ), Coverage w S q ∧
    ∀ᶠ y in Prob.large w, OpenMatch (S.layout (q y.1)) (S.rect (q y.1)) (S.mesh (q y.1)) G y

/-- The same for periodic chains, with centres in ℝ. -/
def TwistedAt (w : Prob.Weights Index) (P : General.Frames true t a 0) (ν : ℝ) : Prop :=
  ∃ (S : Assign.Plans u step l ξ univ 1 ν) (q : ℕ → ℕ), Coverage w S q ∧
    ∀ᶠ y in Prob.large w, PeriodicMatch (S.layout (q y.1)) (S.rect (q y.1)) (S.mesh (q y.1)) P y

/-- The assignment for the full Gibbs law of the open chain with the ratios (a,g) of the end fields: `FullG` for every angle.  For
N ≤ L/2 the roots are those of the frame G, for N > L/2 those of F after spin reversal. -/
def FullOpen (G : General.Frames false t a g) (F : General.Frames false t (-a) (-g)) (b z ν : ℝ) : Prop :=
  ∃ (S T : Assign.Plans u step l ξ (Ioi 0) 2 ν) (q r : ℕ → ℕ),
    Coverage (combined G b (Real.cos t) z a g 0) S q ∧ Coverage (combined F b (Real.cos t) z a g 0) T r ∧
    ∀ ε > (0:ℝ), Tendsto (fullLoss b (Real.cos t) z a g 0 false (sectorLoss G b (open_test G S q ε))
      (sectorLoss F b (open_test F T r ε))) atTop (𝓝 0)

/-- The assignment for the full Gibbs law of the periodic chain with the twist a: `FullP` for every angle. -/
def FullTwisted (P : General.Frames true t a 0) (R : General.Frames true t (-a) 0) (b z ν : ℝ) : Prop :=
  ∃ (S T : Assign.Plans u step l ξ univ 1 ν) (q r : ℕ → ℕ),
    Coverage (combined P b (Real.cos t) z 0 0 a) S q ∧ Coverage (combined R b (Real.cos t) z 0 0 a) T r ∧
    ∀ ε > (0:ℝ), Tendsto (fullLoss b (Real.cos t) z 0 0 a true (sectorLoss P b (twisted_test P S q ε))
      (sectorLoss R b (twisted_test R T r ε))) atTop (𝓝 0)

variable {u step l ξ} [Countable I] [∀ i, IsFiniteMeasure (ξ i)] [∀ i, NullSingletonClass (ξ i)]

/-- The assignment for the full Gibbs law of the open chain, from the convergence for all laws with M_L/L → ν. -/
theorem full_open {G : General.Frames false t a g} {F : General.Frames false t (-a) (-g)} (hν : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z) (hG : ∀ U ∈ 𝓝 κ, Vanishes ν (miss G b U))
    (hF : ∀ U ∈ 𝓝 κ, Vanishes ν (miss F b U)) (ht : (κ : Measure (OnePoint ℂ)).real univ = ν)
    (he : (κ : Measure (OnePoint ℂ)) = Rows.model embed u step l ξ) (hl : ∀ i, 0 < l i) :
    FullOpen u step l ξ G F b z ν := by
  obtain ⟨S, q, hq, h1⟩ := reflecting_assignment (combined_weak (A := a) (C := g) (H := 0) hν hz hG) ht he hl
  obtain ⟨T, r, hr, h2⟩ := reflecting_assignment (combined_weak (A := a) (C := g) (H := 0) hν hz hF) ht he hl
  exact ⟨S, T, q, r, hq, hr, fun ε hε => full_good (hq.test h1 hε) (hr.test h2 hε)⟩

/-- The assignment for the full Gibbs law of the periodic chain, from the convergence for all laws with M_L/L → ν. -/
theorem full_twisted {P : General.Frames true t a 0} {R : General.Frames true t (-a) 0} (hν : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z) (hP : ∀ U ∈ 𝓝 κ, Vanishes ν (miss P b U))
    (hR : ∀ U ∈ 𝓝 κ, Vanishes ν (miss R b U)) (ht : (κ : Measure (OnePoint ℂ)).real univ = ν)
    (he : (κ : Measure (OnePoint ℂ)) = Rows.model embed u step l ξ) (hl : ∀ i, 0 < l i) :
    FullTwisted u step l ξ P R b z ν := by
  obtain ⟨S, q, hq, h1⟩ := twisted_assignment (combined_weak (A := 0) (C := 0) (H := a) hν hz hP) ht he hl
  obtain ⟨T, r, hr, h2⟩ := twisted_assignment (combined_weak (A := 0) (C := 0) (H := a) hν hz hR) ht he hl
  exact ⟨S, T, q, r, hq, hr, fun ε hε => full_good (hq.test h1 hε) (hr.test h2 hε)⟩

end Assign

/-- (5.3) for the lengths D_r from the relation between potentials at all strict lengths. -/
theorem diff_of_gap (hL : IsLen α Λ) (hα : t = π * α) (hdb : d.coupling General.Route.last = b) {I : ℕ → ℝ → ℝ → ℝ}
    (h : ∀ᵐ x ∂(General.horizontal.prod General.angular), ∀ D : ℕ, XXZ.StringsIX.Segment.Plane.test t D x →
      XXZ.StringsIX.Segment.Plane.Family.gapAt κ (General.Frames.displacement t) D x =
        XXZ.StringsIX.Segment.Plane.normalized (physicalRate t d (General.Route.field z)) D General.Route.last x)
    (M1 : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → p.1 ≠ 0 → rateAt (π*α) b z (Src.dimD α r)
      (cylindrical (p.1 + (Ang.phD α r + p.2 - Src.dimD α r * (π*α) : ℝ) * Complex.I)) = I r p.1 p.2) :
    Diff Λ α I ((κ : Measure (OnePoint ℂ)).map toCyl) := by
  subst hα
  intro r h1 h2
  filter_upwards [ae_plane h (Ang.phD α r - Src.dimD α r * (π*α)), M1 r h1 h2, ae_fst_ne] with p hp hm hx hy
  set w : ℂ := p.1 + (Ang.phD α r + p.2 - Src.dimD α r * (π*α) : ℝ) * Complex.I with hw
  have e1 : w.re = p.1 := by simp [hw]
  have e2 : w.im = Ang.phD α r + p.2 - Src.dimD α r * (π*α) := by simp [hw]
  have e3 : ((p.1, ((p.2 + (Ang.phD α r - Src.dimD α r * (π*α)) : ℝ) : Circ)) : Pt) = cylindrical w := by
    unfold cylindrical
    rw [e1, e2, show p.2 + (Ang.phD α r - Src.dimD α r * (π*α)) = Ang.phD α r + p.2 - Src.dimD α r * (π*α) by ring]
  rw [e3] at hp
  have h3 := hp (Src.dimD α r) (test_row hL h1 h2 (by rw [e1]; exact hx) e2 hy)
  have h4 : Src.dimD α r ≠ 1 := by have := dim_two (α := α) h1; omega
  rw [gap_VC, XXZ.StringsIX.Segment.Plane.normalized, ite_eq_right h4, physicalRate_last hdb, hm hy hx, e1, e2] at h3
  have h5 : ((Src.dimD α r : ℕ) : ℝ) = (row α r).u + (row α r).v := by unfold Src.dimD; push_cast; rfl
  rw [show Ang.phD α r + p.2 + ((row α r).u + (row α r).v - 1) * (π*α) =
      Ang.phD α r + p.2 - Src.dimD α r * (π*α) + (2 * Src.dimD α r - 1) * (π*α) by rw [h5]; ring,
    show Ang.phD α r + p.2 - ((row α r).u + (row α r).v - 1) * (π*α) =
      Ang.phD α r + p.2 - Src.dimD α r * (π*α) + π*α by rw [h5]; ring]
  exact h3

open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection in
theorem refl_of_extracted {ν' : ℝ} {R : ℕ → General.Route.Interval → Pt → ℝ} {B : Sigma XXZ.StringsIX.Segment.Plane.Index → Prop}
    {u : ℕ → Sigma XXZ.StringsIX.Segment.Plane.Index} {m : ℕ → Measure XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Point}
    (e : G.Extracted d General.Route.last R ν' General.horizontal General.angular B u m κ) :
    ((κ : Measure (OnePoint ℂ)).map toCyl).map reflCyl = (κ : Measure (OnePoint ℂ)).map toCyl :=
  refl_of_pot _ (limit_reflection (p := 1) (length := fun n => (u n).1) (sector := fun n => ((u n).2.1 : ℕ))
    (rows := fun _ => passes per) (D := fun n => equation per (u n).1 (u n).2.1 t a g (G.F _ _ (u n).2.2))
    (c := fun n => G.Q _ _ (u n).2.2) (fun n => General.Frames.Extracted.potential e n) (fun n => (G.fixed _ _ (u n).2.2).2)
    (fun n z => G.q_analytic (u n) z) (General.Frames.Extracted.weak e) hyperbolic_measurable
    fun r => hyperbolic_lp (by norm_num) r)

theorem back_rows (hα : t = π * α) {ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}
    (h1 : (κ : Measure (OnePoint ℂ)).map toCyl = (Plane.target α Λ ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl)) :
    (κ : Measure (OnePoint ℂ)) = Rows.model embed (fun i : Sp Λ => rowU α i.1) ((2 * t : ℝ) : Circ) (fun i => i.1.len α)
      (fun i => rowM (spd ρ τ i.1)) := by
  have h2 : (κ : Measure (OnePoint ℂ)) = ((κ : Measure (OnePoint ℂ)).map toCyl).map toSph := by
    rw [Measure.map_map toSph_meas toCyl_meas, show toSph ∘ toCyl = id from funext toSph_toCyl, Measure.map_id]
  have h3 : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  rw [h2, h1, Measure.map_map toSph_meas h3, ← target_rows hα]
  rfl

/-- **Every weak limit of the actual samples is the measure (1.6)**, irrational 0 < α ≤ 1/2, from p = P and (4.28). -/
theorem extracted_rows (hL : IsLen α ⊤) (hα : t = π * α) (hdb : d.coupling General.Route.last = b) (e1 : nuE ⊤ α b z = ν)
    (h428 : Rates428 α ⊤ b z) {B : Sigma XXZ.StringsIX.Segment.Plane.Index → Prop}
    {u : ℕ → Sigma XXZ.StringsIX.Segment.Plane.Index} {m : ℕ → Measure XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Point}
    (e : G.Extracted d General.Route.last (physicalRate t d (General.Route.field z)) ν General.horizontal General.angular
      B u m κ) :
    (κ : Measure (OnePoint ℂ)) = Rows.model embed (startS (Λ := ⊤) α) ((2 * t : ℝ) : Circ) (lenS α) (centS ⊤ α b z) := by
  refine back_rows hα (strings_of_diff hL (eqComp hL b z) (eq_reg hL b z) (eq_prim_J hL b z) (refl_of_extracted e) ?_
    (diff_of_gap hL hα hdb (General.Frames.Extracted.gap e) h428))
  have h1 : (κ : Measure (OnePoint ℂ)).real univ = ν := General.Frames.Extracted.mass e
  rw [measureReal_def, Measure.map_apply toCyl_meas MeasurableSet.univ, preimage_univ, ← measureReal_def, h1]
  exact e1.ge

/-- Convergence of the root measures in probability, if all weak limits along events agree. -/
theorem roots_tendsto (h : G.Limits d ν z) (hs : ∀ (B : Sigma XXZ.StringsIX.Segment.Plane.Index → Prop) u m ρ,
      G.Extracted d General.Route.last (physicalRate t d (General.Route.field z)) ν General.horizontal General.angular
        B u m ρ → ρ = κ) :
    Tendsto (roots G) (Prob.large (G.activeWeights d General.Route.last)) (𝓝 κ) := by
  rw [tendsto_nhds]
  intro U hU hκ
  by_contra hn
  obtain ⟨u, m, ρ, e⟩ := h (fun y => roots G y ∉ U) (Filter.not_eventually.1 hn)
  have h1 := hs _ _ _ _ e
  subst h1
  have h2 := (General.Frames.Extracted.weak e).eventually (hU.mem_nhds hκ)
  obtain ⟨n, hn'⟩ := h2.exists
  refine General.Frames.Extracted.event e n ?_
  have h3 : Represents G (u n) (XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.onSphere (m n)
      (General.Frames.Extracted.potential e n).1) :=
    ⟨m n, General.Frames.Extracted.empirical e n, General.Frames.Extracted.potential e n, rfl⟩
  rw [(represents_roots (General.Frames.Extracted.length e n)).unique h3]
  exact hn'

/-- (5.3) along subsequences for arbitrary frames of both boundary conditions, any 0 < t < π, without `Rellich`. -/
theorem limits_given {φ : ℝ} (G : General.Frames false t a g) (P : General.Frames true t φ 0) (ht : t ∈ Ioo (0:ℝ) π)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B) {m : (L : ℕ) → Fin (L+1)}
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν)) :
    ∃ (z : ℝ) (d : Schedule General.Route.Interval), z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z ∧
      d.m General.Route.last = m ∧ d.coupling General.Route.last = b ∧ G.Limits d ν z ∧ P.Limits d ν z := by
  have hn : Complex.sinh (Complex.I * t) ≠ 0 := by
    rw [mul_comm, Complex.sinh_mul_I]
    refine mul_ne_zero ?_ Complex.I_ne_zero
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  rcases hc with rfl | hc
  · obtain ⟨z, d, h1, h2, h3, h4, h5, h6⟩ := General.Hot.all_frames G P hn ht hν hν' hm
    exact ⟨z, d, h1, h2, h3, congrFun h4 _, h5, h6⟩
  · obtain ⟨z, d, h1, h2, h3, h4, h⟩ :=
      General.two_chains (μ := General.horizontal) (η := General.angular) G P hn ht.1.le hν hν' b hm hc
    rw [← h3] at hm
    exact ⟨z, d, h1, h2, h3, h4, G.limits ht hm hc (h.mono fun _ he => he.1), P.limits ht hm hc (h.mono fun _ he => he.2)⟩

/-- Theorem A(i), (ii) at irrational angles with the premise (P3) in the integrated form (4.28), `Rates428`. -/
theorem thmA_actual_irrational (h0 : 0 < α) (h12 : α ≤ 1/2) (hi : Irrational α) {ν b : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B) (hP : ∀ z, pressure b (Real.cos (π*α)) z = Pr α b z)
    (h428 : ∀ z, HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z → Rates428 α ⊤ b z) :
    ∃ (z : ℝ) (σ : FiniteMeasure (OnePoint ℂ)), z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z ∧ nuE ⊤ α b z = ν ∧
      (σ : Measure (OnePoint ℂ)) = Rows.model embed (startS (Λ := ⊤) α) (stepS α) (lenS α) (centS ⊤ α b z) ∧
      ∀ (a g φ : ℝ) (G : General.Frames false (π*α) a g) (P : General.Frames true (π*α) φ 0)
        (F : General.Frames false (π*α) (-a) (-g)) (R : General.Frames true (π*α) (-φ) 0),
        (∀ U ∈ 𝓝 σ, Vanishes ν (miss G b U) ∧ Vanishes ν (miss P b U) ∧
          Tendsto (fullLoss b (Real.cos (π*α)) z a g 0 false (miss G b U) (miss F b U)) atTop (𝓝 0) ∧
          Tendsto (fullLoss b (Real.cos (π*α)) z 0 0 φ true (miss P b U) (miss R b U)) atTop (𝓝 0)) ∧
        FullOpen (startS (Λ := ⊤) α) (stepS α) (lenS α) (centS ⊤ α b z) G F b z ν ∧
        FullTwisted (startS (Λ := ⊤) α) (stepS α) (lenS α) (centS ⊤ α b z) P R b z ν ∧
        ∀ m : (L : ℕ) → Fin (L+1), Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν) →
          ∃ d : Schedule General.Route.Interval, d.m General.Route.last = m ∧ d.coupling General.Route.last = b ∧
            Tendsto (roots G) (Prob.large (G.activeWeights d General.Route.last)) (𝓝 σ) ∧
            Tendsto (roots P) (Prob.large (P.activeWeights d General.Route.last)) (𝓝 σ) ∧
            OpenAt (startS (Λ := ⊤) α) (stepS α) (lenS α) (centS ⊤ α b z) (G.activeWeights d General.Route.last) G ν ∧
            TwistedAt (startS (Λ := ⊤) α) (stepS α) (lenS α) (centS ⊤ α b z) (P.activeWeights d General.Route.last) P ν := by
  have hL : IsLen α ⊤ := inf_of_irrational h0 h12 hi
  have ht : π * α ∈ Ioo (0:ℝ) π := by constructor <;> nlinarith [Real.pi_pos]
  obtain ⟨z, ⟨hz, hD⟩, hu⟩ := XXZ.AnnalsGibbs.Gibbs.Bond.field_unique b (Real.cos (π*α)) hν hν'
  have e1 : nuE ⊤ α b z = ν := nuE_field hL b hz (by
    rw [show (fun z => Pr α b z) = pressure b (Real.cos (π*α)) from funext fun z => (hP z).symm]; exact hD)
  -- one limit measure
  have key : ∀ {a g φ : ℝ} (G : General.Frames false (π*α) a g) (P : General.Frames true (π*α) φ 0)
      (m : (L : ℕ) → Fin (L+1)), Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν) →
      ∃ d : Schedule General.Route.Interval, d.m General.Route.last = m ∧ d.coupling General.Route.last = b ∧
        G.Limits d ν z ∧ P.Limits d ν z := fun G P m hm => by
    obtain ⟨z', d, h1, h2, h3, h4, h5, h6⟩ := limits_given G P ht hν hν' hc hm
    obtain rfl : z' = z := hu z' ⟨h1, h2⟩
    exact ⟨d, h3, h4, h5, h6⟩
  let m0 : (L : ℕ) → Fin (L+1) :=
    fun L => ⟨⌊ν * L⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by nlinarith [(Nat.cast_nonneg L : (0:ℝ) ≤ L)]))⟩
  have hm0 : Tendsto (fun L => ((m0 L).val:ℝ)/L) atTop (𝓝 ν) :=
    (tendsto_nat_floor_mul_div_atTop hν.le).comp tendsto_natCast_atTop_atTop
  obtain ⟨G0⟩ := General.fixed_frames false (π*α) 0 0
  obtain ⟨P0⟩ := General.fixed_frames true (π*α) 0 0
  obtain ⟨d0, -, hB0, hl0, -⟩ := key G0 P0 m0 hm0
  obtain ⟨u0, w0, σ, e0⟩ := hl0 (fun _ => True) (Frequently.of_forall fun _ => trivial)
  have hσ := extracted_rows hL rfl hB0 e1 (h428 z hD) e0
  have lim : ∀ {per : Bool} {a g : ℝ} (G : General.Frames per (π*α) a g) (d : Schedule General.Route.Interval),
      d.coupling General.Route.last = b → G.Limits d ν z →
      Tendsto (roots G) (Prob.large (G.activeWeights d General.Route.last)) (𝓝 σ) := fun G d hd h =>
    roots_tendsto h fun B u m ρ e => by
      have h1 := extracted_rows hL rfl hd e1 (h428 z hD) e
      exact Subtype.ext (h1.trans hσ.symm)
  have van : ∀ {a g φ : ℝ} (G : General.Frames false (π*α) a g) (P : General.Frames true (π*α) φ 0)
      {U : Set (FiniteMeasure (OnePoint ℂ))}, U ∈ 𝓝 σ → Vanishes ν (miss G b U) ∧ Vanishes ν (miss P b U) := fun G P U hU => by
    constructor
    · intro m hm
      obtain ⟨d, hM, hB, h5, -⟩ := key G P m hm
      exact sectorLoss_limit G (roots G ⁻¹' U) hB hM (lim G d hB h5 hU)
    · intro m hm
      obtain ⟨d, hM, hB, -, h6⟩ := key G P m hm
      exact sectorLoss_limit P (roots P ⁻¹' U) hB hM (lim P d hB h6 hU)
  have : ∀ i : Sp ⊤, IsFiniteMeasure (centS ⊤ α b z i) := rowM_fin hL (eqComp hL b z)
  have hσν : (σ : Measure (OnePoint ℂ)).real univ = ν := General.Frames.Extracted.mass e0
  refine ⟨z, σ, hz, hD, e1, hσ, fun a g φ G P F R => ⟨fun U hU => ?_,
    full_open hν' hD (fun U hU => (van G P hU).1) (fun U hU => (van F R hU).1) hσν hσ len_pos,
    full_twisted hν' hD (fun U hU => (van G P hU).2) (fun U hU => (van F R hU).2) hσν hσ len_pos, fun m hm => ?_⟩⟩
  · obtain ⟨kG, kP⟩ := van G P hU
    obtain ⟨kF, kR⟩ := van F R hU
    exact ⟨kG, kP, spliced _ _ _ _ _ _ _ hν' hD (sectorLoss_unit G _ _) (sectorLoss_unit F _ _) kG kF,
      spliced _ _ _ _ _ _ _ hν' hD (sectorLoss_unit P _ _) (sectorLoss_unit R _ _) kP kR⟩
  · obtain ⟨d, hM, hB, h5, h6⟩ := key G P m hm
    exact ⟨d, hM, hB, lim G d hB h5, lim P d hB h6, reflecting_assignment (lim G d hB h5) hσν hσ len_pos,
      twisted_assignment (lim P d hB h6) hσν hσ len_pos⟩

/-- **Theorem A(i), (ii) for the finite chains, Δ = cos πα, 0 < α ≤ 1/2 irrational.**  G, F are open chains with the ratios (a,g),
(-a,-g) of the end fields, P, R periodic chains with the twists φ, -φ; the joint eigenvectors and the Baxter polynomials are
arbitrary.  For z ≤ 0 with p_z(b,z) = ν - 1/2 let σ be the measure of the strings with the densities ρ_j of (4.22).  The root
measures of all these chains converge to σ in probability, for all laws with M_L/L → ν and for the full Gibbs law (`fullLoss`:
minority roots), and the roots are assigned to the strings for the full Gibbs law (`FullOpen`, `FullTwisted`) and for all laws
with M_L/L → ν (`OpenAt`, `TwistedAt`). -/
theorem thmA_actual_irrational_mid (h0 : 0 < α) (h12 : α ≤ 1/2) (hi : Irrational α) {ν b : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B) (hP : ∀ z, pressure b (Real.cos (π*α)) z = Pr α b z)
    (hmid : ∀ z, HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z → Mid428 α ⊤ b z) :
    ∃ (z : ℝ) (σ : FiniteMeasure (OnePoint ℂ)), z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z ∧ nuE ⊤ α b z = ν ∧
      (σ : Measure (OnePoint ℂ)) = Rows.model embed (startS (Λ := ⊤) α) (stepS α) (lenS α) (centS ⊤ α b z) ∧
      ∀ (a g φ : ℝ) (G : General.Frames false (π*α) a g) (P : General.Frames true (π*α) φ 0)
        (F : General.Frames false (π*α) (-a) (-g)) (R : General.Frames true (π*α) (-φ) 0),
        (∀ U ∈ 𝓝 σ, Vanishes ν (miss G b U) ∧ Vanishes ν (miss P b U) ∧
          Tendsto (fullLoss b (Real.cos (π*α)) z a g 0 false (miss G b U) (miss F b U)) atTop (𝓝 0) ∧
          Tendsto (fullLoss b (Real.cos (π*α)) z 0 0 φ true (miss P b U) (miss R b U)) atTop (𝓝 0)) ∧
        FullOpen (startS (Λ := ⊤) α) (stepS α) (lenS α) (centS ⊤ α b z) G F b z ν ∧
        FullTwisted (startS (Λ := ⊤) α) (stepS α) (lenS α) (centS ⊤ α b z) P R b z ν ∧
        ∀ m : (L : ℕ) → Fin (L+1), Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν) →
          ∃ d : Schedule General.Route.Interval, d.m General.Route.last = m ∧ d.coupling General.Route.last = b ∧
            Tendsto (roots G) (Prob.large (G.activeWeights d General.Route.last)) (𝓝 σ) ∧
            Tendsto (roots P) (Prob.large (P.activeWeights d General.Route.last)) (𝓝 σ) ∧
            OpenAt (startS (Λ := ⊤) α) (stepS α) (lenS α) (centS ⊤ α b z) (G.activeWeights d General.Route.last) G ν ∧
            TwistedAt (startS (Λ := ⊤) α) (stepS α) (lenS α) (centS ⊤ α b z) (P.activeWeights d General.Route.last) P ν :=
  thmA_actual_irrational h0 h12 hi hν hν' hc hP
    fun z hz => rates_of_mid (inf_of_irrational h0 h12 hi) (bulk_of hc z _) (hmid z hz)

end Irr

#print axioms rates_of_mid
#print axioms sourceLimit_rows
#print axioms thmA_actual
#print axioms thmA_actual_mid
#print axioms extracted_rows
#print axioms limits_given
#print axioms thmA_actual_irrational
#print axioms thmA_actual_irrational_mid

end XXZ.AnnalsGibbs.TBA.Bridge.Rows
end
