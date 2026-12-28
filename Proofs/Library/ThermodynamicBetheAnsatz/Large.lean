import AnnalsGibbs.ClaudeTBAPlC
import AnnalsGibbs.ClaudeTBAStrJ

/-!
Definition 1.1 for α > 1/2: "use the list at 1 - α, translate all angles by π and reverse the order of the members of each string.
This multiplies the parity by (-1)^u."  The angles obtained in this way are the ideal positions of strings with spacing 2πα and
with parity (-1)^u e^{iφ}.  In the variable w + iπ the convergence (1.6) at 1 - α becomes the convergence to the strings with
these angles.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open scoped LogQuad
open Axis Lim Plane Raw
open Plane.Species

variable {α : ℝ} {N : ℕ∞} {ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

/-- The angles of Definition 1.1 for all 0 < α < 1.  The rows are those of the table at min(α, 1-α). -/
def angleR (α : ℝ) (i : Species) (r : ℕ) : ℝ := if α ≤ 1/2 then angle α i r else angle (1-α) i (i.len (1-α) + 1 - r) + π

/-- The phase of the parity: φ for α ≤ 1/2 and φ + uπ, with φ and u from the table at 1 - α, for α > 1/2. -/
def phaseR (α : ℝ) (i : Species) : ℝ := if α ≤ 1/2 then i.phase α else i.phase (1-α) + i.len (1-α) * π

/-- The length of a row. -/
def lenR (α : ℝ) (i : Species) : ℕ := if α ≤ 1/2 then i.len α else i.len (1-α)

/-- The phase is a multiple of π, so the parity e^{iφ} is ±1. -/
theorem phaseR_int (α : ℝ) (i : Species) : ∃ m : ℤ, phaseR α i = m * π := by
  unfold phaseR
  split_ifs
  · exact i.phase_int
  · obtain ⟨m, hm⟩ := i.phase_int (α := 1-α)
    exact ⟨m + i.len (1-α), by rw [hm]; push_cast; ring⟩

/-- For α > 1/2 the parity is multiplied by (-1)^u. -/
theorem parityR (h : 1/2 < α) (i : Species) : Complex.exp (phaseR α i * Complex.I) =
    (-1) ^ (i.len (1-α)) * Complex.exp (i.phase (1-α) * Complex.I) := by
  unfold phaseR
  rw [ite_eq_right (not_le.2 h)]
  push_cast
  rw [add_mul, Complex.exp_add, mul_assoc, Complex.exp_nat_mul, Complex.exp_pi_mul_I, mul_comm]

/-- (intro:ideal) for all 0 < α < 1: modulo 2π the angles of a string of length u are φ + (2k-1-u)πα, 1 ≤ k ≤ u, in this order. -/
theorem angleR_eq (i : Species) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ lenR α i) :
    ((angleR α i r : ℝ) : Circ) = ((phaseR α i + (2*r - 1 - lenR α i) * (π*α) : ℝ) : Circ) := by
  unfold angleR phaseR
  unfold lenR at h2 ⊢
  split_ifs at h2 ⊢ with h
  · exact angle_eq α i r
  · rw [AddCircle.coe_add, angle_eq, ← AddCircle.coe_add]
    refine coe_eq (1 - r) ?_
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

/-- For α ≤ 1/2 the two phases of the first two triples are 0 and π. -/
theorem phaseR_first (h : α ≤ 1/2) : phaseR α (.U 1) = 0 ∧ phaseR α (.V 1) = π := by
  unfold phaseR
  rw [ite_eq_left h, ite_eq_left h]
  constructor
  · change π * (1 - 1 * (1 - α)) - ((1:ℕ):ℝ) * (π*α) = 0
    push_cast; ring
  · change π * (1 - (-1) * α) - ((1:ℕ):ℝ) * (π*α) = π
    push_cast; ring

/-! ### The translation by iπ -/

/-- w ↦ w + iπ on the cylinder with its two ends. -/
def shiftCyl : Cyl → Cyl := Sum.map (fun p => (p.1 + ((π : ℝ) : Circ), p.2)) id

theorem meas_shiftCyl : Measurable shiftCyl :=
  Measurable.sumMap ((measurable_fst.add_const _).prodMk measurable_snd) measurable_id

/-- The translation of a root by iπ. -/
def shiftP : ℂ ⊕ Bool → ℂ ⊕ Bool := Sum.map (fun w => w + (π : ℝ) * Complex.I) id

theorem cylP_shift (w : ℂ ⊕ Bool) : cylP (shiftP w) = shiftCyl (cylP w) := by
  rcases w with w | b
  · change (Sum.inl ((((w + (π:ℝ) * Complex.I).im : ℝ) : Circ), (w + (π:ℝ) * Complex.I).re) : Cyl) =
      Sum.inl (((w.im : ℝ) : Circ) + ((π:ℝ) : Circ), w.re)
    have h1 : (w + (π:ℝ) * Complex.I).im = w.im + π := by simp
    have h2 : (w + (π:ℝ) * Complex.I).re = w.re := by simp
    rw [h1, h2, AddCircle.coe_add]
  · rfl

/-- z ↦ -z on the sphere. -/
def negS : C(OnePoint ℂ, OnePoint ℂ) := ⟨(Homeomorph.neg ℂ).onePointCongr, (Homeomorph.neg ℂ).onePointCongr.continuous⟩

/-- In the coordinate ζ = e^{iw'} of the sphere the translation is ζ ↦ -ζ. -/
theorem zeta_shift (c : Cyl) : zeta (shiftCyl c) = negS (zeta c) := by
  rcases c with ⟨θ, x⟩ | b
  · change ((zC (θ + ((π:ℝ) : Circ)) x : ℂ) : OnePoint ℂ) = ((-(zC θ x) : ℂ) : OnePoint ℂ)
    congr 1
    unfold zC
    rw [AddCircle.toCircle_add, Circle.coe_mul]
    have h1 : ((AddCircle.toCircle ((π:ℝ) : Circ) : Circle) : ℂ) = -1 := by
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, show 2 * π / (2 * π) * π = π by field_simp, Complex.exp_pi_mul_I]
    rw [h1]; ring
  · cases b
    · rfl
    · change ((0:ℂ) : OnePoint ℂ) = ((-(0:ℂ) : ℂ) : OnePoint ℂ)
      rw [neg_zero]

/-! ### The limiting measure -/

/-- The right side of (1.6) for all 0 < α < 1 with the angles of Definition 1.1; the densities are those at min(α, 1-α). -/
def targetR (α : ℝ) (N : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : Measure (ℝ × Circ) :=
  strT volume (fun i : Sp N => lenR α i.1) (fun i r x => (x, ((angleR α i.1 r : ℝ) : Circ))) (fun i => spd ρ τ i.1)

theorem targetR_small (h : α ≤ 1/2) : targetR α N ρ τ = Plane.target α N ρ τ := by
  unfold targetR Plane.target lenR angleR
  simp only [ite_eq_left h]

theorem sum_Icc_rev {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f (n + 1 - k) = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_nbij' (fun k => n + 1 - k) (fun k => n + 1 - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro k _; rfl

/-- For α > 1/2 the measure is the translate by iπ of the measure at 1 - α. -/
theorem targetR_large (h : 1/2 < α) : targetR α N ρ τ =
    (Plane.target (1-α) N ρ τ).map fun p => (p.1, p.2 + ((π:ℝ) : Circ)) := by
  have hm : Measurable fun p : ℝ × Circ => (p.1, p.2 + ((π:ℝ) : Circ)) := measurable_fst.prodMk (measurable_snd.add_const _)
  unfold targetR Plane.target strT lenR angleR
  simp only [ite_eq_right (not_le.2 h)]
  rw [Measure.map_sum hm.aemeasurable]
  congr 1
  funext i
  rw [← sum_Icc_rev]
  have e1 : ∀ (s : Finset ℕ) (m : ℕ → Measure (ℝ × Circ)), (∑ k ∈ s, m k).map (fun p : ℝ × Circ => (p.1, p.2 + ((π:ℝ) : Circ))) =
      ∑ k ∈ s, (m k).map (fun p : ℝ × Circ => (p.1, p.2 + ((π:ℝ) : Circ))) := by
    intro s m
    classical
    refine Finset.induction_on s ?_ fun k s hk ih => ?_
    · simp
    · rw [Finset.sum_insert hk, Finset.sum_insert hk, Measure.map_add _ _ hm, ih]
  rw [e1]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have h1 : Measurable fun x : ℝ => (x, ((angle (1-α) i.1 k : ℝ) : Circ)) := measurable_id.prodMk measurable_const
  rw [Measure.map_map hm h1, show i.1.len (1-α) + 1 - (i.1.len (1-α) + 1 - k) = k by omega]
  rfl

/-! ### The convergence -/

section Conv
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))

/-- **The rule of Definition 1.1 for α > 1/2.**  If in the variable w at the parameter 1 - α the normalized counting measures
converge weakly on the cylinder with its two ends, in probability, to the strings of the table at 1 - α, then the counting measures of
the points w + iπ converge in the same sense to the strings with the angles of Definition 1.1 at α. -/
theorem strings_large (h : 1/2 < α) (M : ℕ → ℕ) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hc : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (M L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target (1-α) N ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0))
    (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (M L) (cylP ∘ shiftP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((targetR α N ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0) := by
  have hm : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  have hm2 : Measurable fun p : ℝ × Circ => (p.1, p.2 + ((π:ℝ) : Circ)) := measurable_fst.prodMk (measurable_snd.add_const _)
  have hf : ∀ g : C(OnePoint ℂ, ℝ), Measurable fun q => g (zeta q) := fun g => g.continuous.measurable.comp zeta_meas
  have e1 : ∀ L ω, ∫ q, f (zeta q) ∂(rootM (M L) (cylP ∘ shiftP ∘ r L ω)) = ∫ q, (f.comp negS) (zeta q) ∂(rootM (M L) (cylP ∘ r L ω)) := by
    intro L ω
    have h1 : rootM (M L) (cylP ∘ shiftP ∘ r L ω) = (rootM (M L) (cylP ∘ r L ω)).map shiftCyl := by
      rw [rootM_map _ _ meas_shiftCyl]
      congr 1
      funext i
      exact cylP_shift _
    rw [h1, integral_map meas_shiftCyl.aemeasurable (hf f).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    change f (zeta (shiftCyl q)) = f (negS (zeta q))
    rw [zeta_shift]
  have e2 : ∫ q, f (zeta q) ∂((targetR α N ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl)) =
      ∫ q, (f.comp negS) (zeta q) ∂((Plane.target (1-α) N ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl)) := by
    rw [targetR_large h, Measure.map_map hm hm2, integral_map (hm.comp hm2).aemeasurable (hf f).aestronglyMeasurable,
      integral_map hm.aemeasurable (hf (f.comp negS)).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    change f (zeta (shiftCyl (Sum.inl (q.2, q.1)))) = f (negS (zeta (Sum.inl (q.2, q.1))))
    rw [zeta_shift]
  simp only [e1, e2]
  exact hc (f.comp negS) hε

end Conv

#print axioms angleR_eq
#print axioms targetR_large
#print axioms strings_large

end XXZ.AnnalsGibbs.TBA.Ang
end
