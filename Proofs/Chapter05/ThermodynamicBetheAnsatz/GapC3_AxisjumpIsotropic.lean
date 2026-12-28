import AnnalsGibbs.ClaudeTBARootsL
import AnnalsGibbs.ClaudeTBARootsC
import AnnalsGibbs.ClaudeTBAPsi

/-!
The line measures for Δ ≥ 1 (10_axisroots.tex:143-175), 𝗍 = 1 at Δ = 1 and 𝗍 = arcosh Δ for Δ > 1.

For E_n = 0 the potentials at the two vertices (j∓1)𝗍 of the edge j𝗍 differ by the functions I_j, I_{j+1}, I_{j+2}, with one
formula below and one above the edge.  The restriction μ_k of the limit measure to the height k𝗍 is Σ ρ_j dx over j = |k|+1,
|k|+3, …, and μ_{j-1} - μ_{j+1} = ½(2C X_{j+1} - X_j - X_{j+2}) dx = ρ_j dx, which is (5.13).  No mass remains at other heights
or at infinity.  The proof does not use the Laplacian and the jump of the normal derivative (lines 153-156): (5.13) is read off
from the identification of the limit measure with the string measure.  The remark on string and charge (lines 162-168) has no
statement here.

Main results.
- `Heights.vertex_below`, `Heights.vertex_above`: the two formulas of 10_axisroots.tex:146-152 at one point.
- `vertex_isotropic`, `vertex_easyAxis`: these formulas at almost every point for the limit potentials.
- `lineX_strM`, `lineX_jump`, `strM_off`: the line measures of the string measure.
- `axisjump_isotropic`, `axisjump_easyAxis`: (5.13) and the line measures for Δ = 1 and Δ > 1.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Axis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-! ### The potentials at the two vertices of an edge -/

namespace Heights
variable {M : Model X μ} {Γ : Chars X μ} (h : Heights M Γ) {V : X → ℝ → ℝ} {I : ℕ → X → ℝ → ℝ} {x : X} {y : ℝ} {j : ℕ}

/-- 10_axisroots.tex:149, -𝗍 < y < 0: if E_{j-1}(y) = 0 and E_j(𝗍+y) = 0 then
V((j-1)𝗍+y) - V((j+1)𝗍+y) = I_j(x,y) - I_{j+1}(x,𝗍+y).  For j = 1 the first substitution is the reflection V(y) = V(-y). -/
theorem vertex_below (hV : ∀ u, V x (-u) = V x u) (h1 : I 1 x y = 0) (hj : 1 ≤ j) (e1 : 2 ≤ j → h.E V I (j-1) x y = 0)
    (e2 : h.E V I j x (h.t + y) = 0) :
    V x (((j:ℝ) - 1) * h.t + y) - V x (((j:ℝ) + 1) * h.t + y) = I j x y - I (j+1) x (h.t + y) := by
  unfold E at e1 e2
  rw [show (j:ℝ) * h.t + (h.t + y) = ((j:ℝ) + 1) * h.t + y by ring, show (j:ℝ) * h.t - (h.t + y) = ((j:ℝ) - 1) * h.t - y by ring]
    at e2
  rcases Nat.eq_or_lt_of_le hj with rfl | h2
  · have h3 := hV y
    rw [Nat.cast_one, sub_self, zero_mul, zero_add] at *
    rw [zero_sub] at e2
    linarith
  · have h3 := e1 h2
    rw [show j - 1 + 1 = j by omega, Nat.cast_sub hj, Nat.cast_one] at h3
    linarith

/-- 10_axisroots.tex:150, 0 < y < 𝗍: if E_{j+1}(y) = 0 and E_j(𝗍-y) = 0 then
V((j-1)𝗍+y) - V((j+1)𝗍+y) = -I_{j+2}(x,y) - I_{j+1}(x,𝗍-y). -/
theorem vertex_above (e1 : h.E V I (j+1) x y = 0) (e2 : h.E V I j x (h.t - y) = 0) :
    V x (((j:ℝ) - 1) * h.t + y) - V x (((j:ℝ) + 1) * h.t + y) = -I (j+2) x y - I (j+1) x (h.t - y) := by
  unfold E at e1 e2
  rw [show (j:ℝ) * h.t + (h.t - y) = ((j:ℝ) + 1) * h.t - y by ring, show (j:ℝ) * h.t - (h.t - y) = ((j:ℝ) - 1) * h.t + y by ring]
    at e2
  push_cast at e1
  linarith

/-- E_n is odd in y. -/
theorem E_neg (hI : ∀ n, 1 ≤ n → ∀ y, |y| < h.t → I n x (-y) = -I n x y) (hy : |y| < h.t) (n : ℕ) :
    h.E V I n x (-y) = -h.E V I n x y := by
  unfold E
  rw [hI _ (by omega) _ hy, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- Both formulas at almost every point of the strip |y| < 𝗍, from E_n = 0 for all n ≥ 1. -/
theorem vertex_ae (hV : ∀ x u, V x (-u) = V x u) (hI : ∀ n, 1 ≤ n → ∀ x y, |y| < h.t → I n x (-y) = -I n x y)
    (h1 : ∀ x y, I 1 x y = 0)
    (hE : ∀ n : ℕ, 1 ≤ n → ∀ᵐ p ∂(μ.prod (volume.restrict (Ioo (0:ℝ) h.t))), h.E V I n p.1 p.2 = 0) :
    ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j →
      (-h.t < p.2 → p.2 < 0 → V p.1 (((j:ℝ) - 1) * h.t + p.2) - V p.1 (((j:ℝ) + 1) * h.t + p.2) =
        I j p.1 p.2 - I (j+1) p.1 (h.t + p.2)) ∧
      (0 < p.2 → p.2 < h.t → V p.1 (((j:ℝ) - 1) * h.t + p.2) - V p.1 (((j:ℝ) + 1) * h.t + p.2) =
        -I (j+2) p.1 p.2 - I (j+1) p.1 (h.t - p.2)) := by
  have h2 : ∀ᵐ p ∂(μ.prod (volume.restrict (Ioo (0:ℝ) h.t))), ∀ n : ℕ, 1 ≤ n → h.E V I n p.1 p.2 = 0 := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 1 ≤ n
    · filter_upwards [hE n hn] with p hp _ using hp
    · exact Eventually.of_forall fun p h3 => absurd h3 hn
  have h3 := h2.and (ae_reflect h2)
  have e : μ.prod (volume.restrict (Ioo (0:ℝ) h.t)) = (μ.prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo 0 h.t) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)] at h3
  have hm : MeasurePreserving (fun p : X × ℝ => (p.1, -p.2)) (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg volume)
  filter_upwards [h3, hm.quasiMeasurePreserving.ae h3] with p a1 a2 j hj
  constructor
  · intro b1 b2
    have b3 : |-p.2| < h.t := by rw [abs_of_pos (neg_pos.2 b2)]; linarith
    obtain ⟨c1, c2⟩ := a2 ⟨mem_univ _, by change 0 < -p.2; linarith, by change -p.2 < h.t; linarith⟩
    refine h.vertex_below (hV p.1) (h1 _ _) hj (fun h5 => ?_) ?_
    · have := h.E_neg (V := V) (fun n hn y hy => hI n hn p.1 y hy) b3 (j-1)
      rw [neg_neg] at this
      rw [this, c1 (j-1) (by omega), neg_zero]
    · have h6 := c2 j hj
      change h.E V I j p.1 (h.t - -p.2) = 0 at h6
      rwa [sub_neg_eq_add] at h6
  · intro b1 b2
    obtain ⟨c1, c2⟩ := a1 ⟨mem_univ _, b1, b2⟩
    exact h.vertex_above (c1 (j+1) (by omega)) (c2 j hj)
end Heights

/-! ### Line measures -/

/-- The restriction of m to the height v, as a measure on X: μ_k of 10_axisroots.tex:153-154 for v = k𝗍. -/
def lineX (m : Measure (X × ℝ)) (v : ℝ) : Measure X := (m.restrict {p | p.2 = v}).map Prod.fst

theorem meas_height (v : ℝ) : MeasurableSet {p : X × ℝ | p.2 = v} := measurable_snd (measurableSet_singleton v)

theorem lineX_apply (m : Measure (X × ℝ)) (v : ℝ) {A : Set X} (hA : MeasurableSet A) :
    lineX m v A = m (Prod.fst ⁻¹' A ∩ {p | p.2 = v}) := by
  unfold lineX
  rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]

section Lines
variable {t : ℝ} {ρ : ℕ → X → ℝ}

open scoped Classical in
/-- The part of the strings of length j on the height k𝗍: one line for k = j-1, j-3, …, -(j-1), none otherwise. -/
theorem lineX_row (ht : t ≠ 0) (j : ℕ) (k : ℤ) {A : Set X} (hA : MeasurableSet A) :
    rowM μ t ρ j (Prod.fst ⁻¹' A ∩ {p | p.2 = k * t}) =
      if ∃ i : ℕ, j = k.natAbs + 1 + 2*i then (μ.withDensity fun x => ENNReal.ofReal (ρ j x)) A else 0 := by
  have hS : MeasurableSet (Prod.fst ⁻¹' A ∩ {p : X × ℝ | p.2 = k * t}) := (measurable_fst hA).inter (meas_height _)
  have h1 : ∀ l : ℕ, ((μ.withDensity fun x => ENNReal.ofReal (ρ j x)).map fun x => (x, (2*(l:ℝ) - j - 1) * t))
      (Prod.fst ⁻¹' A ∩ {p | p.2 = k * t}) =
        if 2*(l:ℤ) - j - 1 = k then (μ.withDensity fun x => ENNReal.ofReal (ρ j x)) A else 0 := by
    intro l
    rw [Measure.map_apply (meas_lift _) hS]
    have h2 : (2*(l:ℝ) - j - 1) * t = k * t ↔ 2*(l:ℤ) - j - 1 = k := by
      rw [mul_left_inj' ht]
      constructor
      · intro h3; exact_mod_cast h3
      · intro h3; rw [← h3]; push_cast; ring
    by_cases h3 : 2*(l:ℤ) - j - 1 = k
    · rw [ite_eq_left h3]
      congr 1
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, h2.2 h3⟩⟩
    · rw [ite_eq_right h3]
      have e : (fun x : X => (x, (2*(l:ℝ) - j - 1) * t)) ⁻¹' (Prod.fst ⁻¹' A ∩ {p | p.2 = k * t}) = ∅ := by
        ext x
        simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => h3 (h2.1 h.2)
      rw [e, measure_empty]
  unfold rowM
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_congr rfl fun l _ => h1 l]
  split_ifs with h2
  · obtain ⟨i, hi⟩ := h2
    obtain ⟨l, hl⟩ : ∃ l : ℕ, 2*(l:ℤ) = j + 1 + k := by
      rcases Int.natAbs_eq k with e | e
      · exact ⟨k.natAbs + 1 + i, by omega⟩
      · exact ⟨1 + i, by omega⟩
    rw [Finset.sum_eq_single l]
    · rw [ite_eq_left (by omega)]
    · intro l' _ h3
      rw [ite_eq_right (by omega)]
    · intro h3
      exact absurd (Finset.mem_Icc.2 (by omega)) h3
  · refine Finset.sum_eq_zero fun l hl => ite_eq_right fun h3 => h2 ?_
    rw [Finset.mem_Icc] at hl
    rcases Int.natAbs_eq k with e | e
    · exact ⟨j - l, by omega⟩
    · exact ⟨l - 1, by omega⟩

/-- 10_axisroots.tex:170: for the string measure μ_k = Σ ρ_j dx over j = |k|+1, |k|+3, …, for every integer k. -/
theorem lineX_strM (ht : t ≠ 0) (k : ℤ) :
    lineX (strM μ t ρ) (k * t) =
      Measure.sum fun i : ℕ => μ.withDensity fun x => ENNReal.ofReal (ρ (k.natAbs + 1 + 2*i) x) := by
  ext A hA
  rw [lineX_apply _ _ hA, Measure.sum_apply _ hA, strM, Measure.sum_apply _ ((measurable_fst hA).inter (meas_height _)),
    tsum_congr fun j => lineX_row ht j k hA]
  have hinj : Function.Injective fun i : ℕ => k.natAbs + 1 + 2*i := fun a b h => by
    have h' : k.natAbs + 1 + 2*a = k.natAbs + 1 + 2*b := h
    omega
  rw [← hinj.tsum_eq]
  · exact tsum_congr fun i => ite_eq_left ⟨i, rfl⟩
  · intro j hj
    by_contra h1
    refine hj (ite_eq_right fun ⟨i, hi⟩ => h1 ⟨i, hi.symm⟩)

/-- μ_{j-1} = μ_{j+1} + ρ_j dx for the string measure, j ≥ 1. -/
theorem lineX_jump (ht : t ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    lineX (strM μ t ρ) (((j:ℝ) - 1) * t) =
      lineX (strM μ t ρ) (((j:ℝ) + 1) * t) + μ.withDensity fun x => ENNReal.ofReal (ρ j x) := by
  have e1 := lineX_strM (μ := μ) (ρ := ρ) ht ((j:ℤ) - 1)
  have e2 := lineX_strM (μ := μ) (ρ := ρ) ht ((j:ℤ) + 1)
  push_cast at e1 e2
  rw [e1, e2]
  have n1 : ((j:ℤ) - 1).natAbs = j - 1 := by omega
  have n2 : ((j:ℤ) + 1).natAbs = j + 1 := by omega
  ext A hA
  rw [add_apply, Measure.sum_apply _ hA, Measure.sum_apply _ hA, tsum_eq_zero_add' CompleteLattice.summable, add_comm]
  congr 1
  · refine tsum_congr fun i => ?_
    rw [n1, n2, show j - 1 + 1 + 2*(i+1) = j + 1 + 1 + 2*i by omega]
  · rw [n1, show j - 1 + 1 + 2*0 = j by omega]

/-- The string measure has no mass off the heights k𝗍. -/
theorem strM_off : strM μ t ρ {p | ∀ k : ℤ, p.2 ≠ k * t} = 0 := by
  have hS : MeasurableSet {p : X × ℝ | ∀ k : ℤ, p.2 ≠ k * t} := by
    have e : {p : X × ℝ | ∀ k : ℤ, p.2 ≠ k * t} = ⋂ k : ℤ, {p | p.2 = k * t}ᶜ := by ext p; simp
    rw [e]; exact MeasurableSet.iInter fun k => (meas_height _).compl
  unfold strM
  rw [Measure.sum_apply _ hS, tsum_eq_zero_iff]
  intro j
  unfold rowM
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Measure.map_apply (meas_lift _) hS]
  have e : (fun x : X => (x, (2*(l:ℝ) - j - 1) * t)) ⁻¹' {p | ∀ k : ℤ, p.2 ≠ k * t} = ∅ := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_not]
    exact ⟨2*(l:ℤ) - j - 1, by push_cast; ring⟩
  rw [e, measure_empty]

/-- (5.13) as an identity of finite signed measures: μ_{j-1}(A) - μ_{j+1}(A) = ∫_A ρ_j. -/
theorem lineX_real (hi : ∀ j, 1 ≤ j → Integrable (ρ j) μ) (h0 : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, 0 ≤ ρ j x) [IsFiniteMeasure (strM μ t ρ)]
    (ht : t ≠ 0) {j : ℕ} (hj : 1 ≤ j) {A : Set X} (hA : MeasurableSet A) :
    (lineX (strM μ t ρ) (((j:ℝ) - 1) * t)).real A - (lineX (strM μ t ρ) (((j:ℝ) + 1) * t)).real A = ∫ x in A, ρ j x ∂μ := by
  have hf : ∀ v, IsFiniteMeasure (lineX (strM μ t ρ) v) := fun v => by unfold lineX; infer_instance
  haveI := hf (((j:ℝ) + 1) * t)
  haveI : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (ρ j x)) :=
    isFiniteMeasure_withDensity_ofReal (hi j hj).2
  rw [lineX_jump ht hj, measureReal_add_apply, add_sub_cancel_left, measureReal_def, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal (hi j hj).integrableOn (ae_restrict_of_ae (h0 j hj)),
    ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae (h0 j hj)))]

end Lines

/-! ### The limit measures -/

section Limit
open LogQuad Lim
open scoped LogQuad

/-- The combination of X in (5.13): ½(2C X_{j+1} - X_j - X_{j+2}) with C X_{j+1} = a_j - H_j, (4.14). -/
def jumpX (M : Model X μ) (H : ℕ → X → ℝ) (j : ℕ) (x : X) : ℝ :=
  (2 * (M.a j x - H j x) - M.XAx H j x - M.XAx H (j+2) x) / 2

theorem jumpX_eq (M : Model X μ) {b z : ℝ} {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    jumpX M (holes l T) j x = T j x - holes l T j x := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  exact (M.XAx_jump (comp_solution M hl hT) n x).symm

/-- 10_axisroots.tex:143-152 at Δ = 1: the two formulas for V((j-1)+y) - V((j+1)+y) at almost every point of |y| < 1.
Premises: l, T solve (4.2), (4.3) at (b,z); I_j are the functions of (4.14) (`Momentum`); μ is a finite measure on the
compactification, invariant under conjugation, of total mass Σ_j j∫ρ_j (`densityTBA`); its potential has the property of Lemma 5.2
at almost every point (`Propagates`). -/
theorem vertex_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum (holes l T) I)
    {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ] (hμ : μ.map (OnePoint.map (starRingEnd ℂ)) = μ)
    (hν : μ.real univ = densityTBA volume (holes l T) T)
    (hP : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1))),
      lineHeights.Propagates (VL μ) I p.1 p.2) :
    ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j →
      (-1 < p.2 → p.2 < 0 → VL μ p.1 ((j:ℝ) - 1 + p.2) - VL μ p.1 ((j:ℝ) + 1 + p.2) = I j p.1 p.2 - I (j+1) p.1 (1 + p.2)) ∧
      (0 < p.2 → p.2 < 1 → VL μ p.1 ((j:ℝ) - 1 + p.2) - VL μ p.1 ((j:ℝ) + 1 + p.2) =
        -I (j+2) p.1 p.2 - I (j+1) p.1 (1 - p.2)) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hlow := fun (K : Set ℝ) (hK : IsCompact K) => lemma_4_2_isotropic hl hT hK
  rw [← hs] at hl hT
  have C : Competitor volume lineModel.S.s (holes l T) T := equilibrium_competitor lineModel hl hT
  have hd := holes_data lineModel hl hT
  have h1 := lineHeights.vertex_ae (V := VL μ) (fun x u => VL_even hμ x u)
    (fun n hn x y hy => hI.odd lineHeights hd.1 (fun y x => KiL_odd _ y x) hn x hy) hI.one
    fun n hn => line_E_zero hμ (by rw [hν]; exact (densityTBA_eq C).2) hd.1 hd.2 hlow hI hP hn
  have ht : lineHeights.t = 1 := rfl
  rw [ht] at h1
  simpa only [mul_one] using h1

/-- 10_axisroots.tex:143-152 for Δ > 1: the two formulas for V((j-1)𝗍+y) - V((j+1)𝗍+y) at almost every point of |y| < 𝗍.
Premises: l, T solve (4.2), (4.3) at (b,z); I_j are the functions of (4.14) (`Momentum`); μ is a finite measure on the
compactification, invariant under conjugation, of total mass Σ_j j∫ρ_j (`densityTBA`); its potential has the property of Lemma 5.2
at almost every point (`Propagates`). -/
theorem vertex_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum (holes l T) I)
    {μ : Measure Cyl} [IsFiniteMeasure μ] (hμ : μ.map conjCyl = μ)
    (hν : μ.real univ = densityTBA volume (holes l T) T)
    (hP : ∀ᵐ p ∂((volume : Measure Circ).prod (volume.restrict (Ioo (0:ℝ) (Real.arcosh Δ)))),
      (circHeights Δ hΔ).Propagates (VC μ) I p.1 p.2) :
    ∀ᵐ p ∂((volume : Measure Circ).prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j →
      (-Real.arcosh Δ < p.2 → p.2 < 0 →
        VC μ p.1 (((j:ℝ) - 1) * Real.arcosh Δ + p.2) - VC μ p.1 (((j:ℝ) + 1) * Real.arcosh Δ + p.2) =
          I j p.1 p.2 - I (j+1) p.1 (Real.arcosh Δ + p.2)) ∧
      (0 < p.2 → p.2 < Real.arcosh Δ →
        VC μ p.1 (((j:ℝ) - 1) * Real.arcosh Δ + p.2) - VC μ p.1 (((j:ℝ) + 1) * Real.arcosh Δ + p.2) =
          -I (j+2) p.1 p.2 - I (j+1) p.1 (Real.arcosh Δ - p.2)) := by
  have hlow := lemma_4_2_easyAxis hΔ hl hT
  have C : Competitor volume (circleModel Δ hΔ).S.s (holes l T) T := equilibrium_competitor (circleModel Δ hΔ) hl hT
  have hd := holes_data (circleModel Δ hΔ) hl hT
  refine (circHeights Δ hΔ).vertex_ae (V := VC μ) (fun x u => VC_even hμ x u)
    (fun n hn x y hy => hI.odd (circHeights Δ hΔ) hd.1 (fun y x => KiC_odd _ y x) hn x hy) hI.one fun n hn => ?_
  filter_upwards [hP, ae_reflect hP, Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 (Real.arcosh Δ)) measurableSet_Ioo)] with p a1 a2 a3
  exact circ_E_zero hΔ (by rw [hν]; exact (densityTBA_eq C).2) hd.1 hd.2 hlow hI a3.1 a3.2 a1 a2 hn

/-- (5.13) and 10_axisroots.tex:170-175 for a measure equal to the string measure of the solution. -/
theorem axisjump {M : Model X μ} {b z : ℝ} {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) {t : ℝ} (ht : t ≠ 0) {m : Measure (X × ℝ)} [IsFiniteMeasure m]
    (hm : m = strM μ t fun j x => T j x - holes l T j x) :
    (∀ j : ℕ, 1 ≤ j → ∀ A, MeasurableSet A →
      (lineX m (((j:ℝ) - 1) * t)).real A - (lineX m (((j:ℝ) + 1) * t)).real A = ∫ x in A, jumpX M (holes l T) j x ∂μ ∧
      ∫ x in A, jumpX M (holes l T) j x ∂μ = ∫ x in A, (T j x - holes l T j x) ∂μ) ∧
    (∀ k : ℤ, lineX m (k * t) = Measure.sum fun i : ℕ =>
      μ.withDensity fun x => ENNReal.ofReal (T (k.natAbs + 1 + 2*i) x - holes l T (k.natAbs + 1 + 2*i) x)) ∧
    m {p | ∀ k : ℤ, p.2 ≠ k * t} = 0 := by
  have D := Densities.of_competitor (equilibrium_competitor M hl hT)
  subst hm
  refine ⟨fun j hj A hA => ?_, fun k => lineX_strM ht k, strM_off⟩
  have e : ∫ x in A, jumpX M (holes l T) j x ∂μ = ∫ x in A, (T j x - holes l T j x) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => jumpX_eq M hl hT hj x)
  exact ⟨by rw [e]; exact lineX_real D.intρ D.nonneg ht hj hA, e⟩

/-- The string measure has no mass on a set which does not meet its lines. -/
theorem target_zero {Y : Type*} [MeasurableSpace Y] {t : ℝ} {ρ : ℕ → X → ℝ} {pt : X → ℝ → Y}
    (hp : Measurable fun p : X × ℝ => pt p.1 p.2) {S : Set Y} (hS : MeasurableSet S) (h : ∀ x v, pt x v ∉ S) :
    target μ t ρ pt S = 0 := by
  rw [← strM_map t ρ hp, Measure.map_apply hp hS]
  have e : (fun p : X × ℝ => pt p.1 p.2) ⁻¹' S = ∅ := by ext p; simpa using h p.1 p.2
  rw [e, measure_empty]

/-- (5.13) at Δ = 1 for the limit measure: μ_{j-1} - μ_{j+1} = ½(2C X_{j+1} - X_j - X_{j+2}) dx = ρ_j dx for j ≥ 1,
μ_k = Σ ρ_j dx over j = |k|+1, |k|+3, …, and there is no mass at other heights or at infinity.
Premises: l, T solve (4.2), (4.3) at (b,z); I_j are the functions of (4.14) (`Momentum`); μ is a finite measure on the
compactification, invariant under conjugation, of total mass Σ_j j∫ρ_j (`densityTBA`); its potential has the property of Lemma 5.2
at almost every point (`Propagates`). -/
theorem axisjump_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum (holes l T) I)
    {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ] (hμ : μ.map (OnePoint.map (starRingEnd ℂ)) = μ)
    (hν : μ.real univ = densityTBA volume (holes l T) T)
    (hP : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1))),
      lineHeights.Propagates (VL μ) I p.1 p.2) :
    (∀ j : ℕ, 1 ≤ j → ∀ A, MeasurableSet A →
      (lineX (mL μ) ((j:ℝ) - 1)).real A - (lineX (mL μ) ((j:ℝ) + 1)).real A = ∫ x in A, jumpX lineModel (holes l T) j x ∧
      ∫ x in A, jumpX lineModel (holes l T) j x = ∫ x in A, (T j x - holes l T j x)) ∧
    (∀ k : ℤ, lineX (mL μ) k = Measure.sum fun i : ℕ =>
      volume.withDensity fun x => ENNReal.ofReal (T (k.natAbs + 1 + 2*i) x - holes l T (k.natAbs + 1 + 2*i) x)) ∧
    mL μ {p | ∀ k : ℤ, p.2 ≠ k} = 0 ∧ μ {OnePoint.infty} = 0 := by
  have h0 := strings_isotropic hl hT hI hμ hν hP
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hlow := fun (K : Set ℝ) (hK : IsCompact K) => lemma_4_2_isotropic hl hT hK
  rw [← hs] at hl hT
  have C : Competitor volume lineModel.S.s (holes l T) T := equilibrium_competitor lineModel hl hT
  have hd := holes_data lineModel hl hT
  have hm := line_identify hμ (by rw [hν]; exact (densityTBA_eq C).2) (Densities.of_competitor C) hd.1 hd.2 hlow hI hP
  obtain ⟨h1, h2, h3⟩ := axisjump (M := lineModel) hl hT one_ne_zero hm
  simp only [mul_one] at h1 h2 h3
  refine ⟨h1, h2, h3, ?_⟩
  rw [h0]
  have hp : Measurable fun p : ℝ × ℝ => ((((p.1:ℂ) + p.2 * Complex.I : ℂ)) : OnePoint ℂ) :=
    OnePoint.continuous_coe.measurable.comp (by fun_prop)
  exact target_zero hp (OnePoint.isClosed_infty.measurableSet) fun x v => OnePoint.coe_ne_infty _

/-- (5.13) for Δ > 1 for the limit measure, 𝗍 = arcosh Δ: μ_{j-1} - μ_{j+1} = ½(2C X_{j+1} - X_j - X_{j+2}) dx = ρ_j dx for
j ≥ 1, μ_k = Σ ρ_j dx over j = |k|+1, |k|+3, …, and there is no mass at other heights or at the two ends.
Premises: l, T solve (4.2), (4.3) at (b,z); I_j are the functions of (4.14) (`Momentum`); μ is a finite measure on the
compactification, invariant under conjugation, of total mass Σ_j j∫ρ_j (`densityTBA`); its potential has the property of Lemma 5.2
at almost every point (`Propagates`). -/
theorem axisjump_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum (holes l T) I)
    {μ : Measure Cyl} [IsFiniteMeasure μ] (hμ : μ.map conjCyl = μ)
    (hν : μ.real univ = densityTBA volume (holes l T) T)
    (hP : ∀ᵐ p ∂((volume : Measure Circ).prod (volume.restrict (Ioo (0:ℝ) (Real.arcosh Δ)))),
      (circHeights Δ hΔ).Propagates (VC μ) I p.1 p.2) :
    (∀ j : ℕ, 1 ≤ j → ∀ A, MeasurableSet A →
      (lineX (mC μ) (((j:ℝ) - 1) * Real.arcosh Δ)).real A - (lineX (mC μ) (((j:ℝ) + 1) * Real.arcosh Δ)).real A =
        ∫ x in A, jumpX (circleModel Δ hΔ) (holes l T) j x ∧
      ∫ x in A, jumpX (circleModel Δ hΔ) (holes l T) j x = ∫ x in A, (T j x - holes l T j x)) ∧
    (∀ k : ℤ, lineX (mC μ) (k * Real.arcosh Δ) = Measure.sum fun i : ℕ =>
      volume.withDensity fun x => ENNReal.ofReal (T (k.natAbs + 1 + 2*i) x - holes l T (k.natAbs + 1 + 2*i) x)) ∧
    mC μ {p | ∀ k : ℤ, p.2 ≠ k * Real.arcosh Δ} = 0 ∧ ∀ b, μ {Sum.inr b} = 0 := by
  have h0 := strings_easyAxis hΔ hl hT hI hμ hν hP
  have hp : Measurable fun p : Circ × ℝ => (Sum.inl (p.1, p.2) : Cyl) := measurable_inl
  have hm : mC μ = strM volume (Real.arcosh Δ) fun j x => T j x - holes l T j x := by
    rw [h0, ← strM_map _ _ hp]
    exact inl_emb.comap_map _
  obtain ⟨h1, h2, h3⟩ := axisjump (M := circleModel Δ hΔ) hl hT (Real.arcosh_pos hΔ).ne' hm
  refine ⟨h1, h2, h3, fun b => ?_⟩
  rw [h0]
  exact target_zero hp (ends_meas b) fun x v => by simp

end Limit

#print axioms Heights.vertex_ae
#print axioms vertex_isotropic
#print axioms vertex_easyAxis
#print axioms lineX_strM
#print axioms lineX_jump
#print axioms strM_off
#print axioms axisjump_isotropic
#print axioms axisjump_easyAxis

end XXZ.AnnalsGibbs.TBA.Axis
end
