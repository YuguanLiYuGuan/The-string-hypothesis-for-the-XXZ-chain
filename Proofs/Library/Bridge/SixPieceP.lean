import Bridge.SixPlane
import Bridge.SixLine

/-!
Theorem 6.1, first part, for Δ = cos πα, 0 < α ≤ 1/2, 13b_precision.tex:15-28, 45-87, 205-327: the ordinary rows of a table, and
the theorem for irrational α.

* `data_ordinary`: the data `DataP` near one interval of centres for finitely many types of the rows j < K, from the common
  contours of `Trunc.local_irrational_of_est` or `Trunc.local_rational_of_est`.
* `data_irrational`: the contours with their points p₀, the zeros of the translates of Q, and p', the zeros of the functions
  1 + Ψ_j, together with `DataP`, for all types of the rows j ≤ N, α irrational.
* `piece_irrational`, `piece_rational_ordinary`: strings over one interval, for α irrational and all types, and for α rational and
  the types of the rows before the last one.
* `strong_irrational`: Theorem 6.1, first part, for α irrational.

The hypotheses are those of `Trunc.local_irrational_of_est` and `Trunc.local_rational_of_est`, the inputs of Theorem A.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology Real ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc Axis Lim Plane
open Har (Rect Rect_mono)
open Inv (CRect HolExt UnitTwist SecEst dimR)
open Ang (reflCyl)

/-! ### One ordinary row -/

section Rows
variable {α : ℝ} {K : ℕ∞} {x₁ x₂ : ℝ}

theorem ordinary_eq {i : Species} (hi : i.mem K) (hiK : (i.idx : ℕ∞) < K) : i = .U i.idx := by
  cases i with
  | U j => rfl
  | V j => exact absurd hi.2 hiK.ne

/-- The vertex k of the type U_j is the vertex v_j + k of the extended row. -/
theorem row_vertex (α : ℝ) (j k : ℕ) : (rowTau α j + sh (π*α) ((row α j).v + k)).re = 0 ∧
    (rowTau α j + sh (π*α) ((row α j).v + k)).im = angle α (.U j) k := by
  refine ⟨by simp [rowTau, sh], ?_⟩
  simp only [rowTau, sh, tU, angle, Species.sg, Species.wid, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  push_cast; ring

/-- A root over u at the height of one of the vertices of the arcs in A is one of the points p₀. -/
theorem point_plane {n k : ℕ} {r : Fin n → ℂ ⊕ Bool} {p₀ : Fin k → ℂ} {A : Finset (ℂ × ℕ × ℕ)}
    (hp : ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul p₀ u : ℕ∞) =
      ∑ σ ∈ arcShifts (π*α) A, analyticOrderAt (fun z => Qplane r (z + σ)) u) {u : ℂ} (hu : |u.im| < π) {σ : ℂ}
    (hσ : σ ∈ arcShifts (π*α) A) (hσ0 : σ.re = 0) {θ : ℝ} (hθ : ((σ.im : ℝ) : Circ) = ((θ : ℝ) : Circ)) {j : Fin n}
    (hj : posP (r j) = some (u.re, ((u.im + θ : ℝ) : Circ))) : ∃ i, p₀ i = u := by
  by_contra! hne
  have hu' := abs_lt.1 hu
  refine ne_of_points (Qplane_diff r) (hp u ⟨hu'.1.le, by linarith⟩) hne hσ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  rw [plane_zero hσ0, hj, AddCircle.coe_add, AddCircle.coe_add, hθ]

/-- conj Ψ_j(conj z) Ψ_j(z) = 1 + O(ε) for an ordinary row j. -/
theorem refl_row (e : Ends) (he : UnitTwist e) (L : ℕ) {n : ℕ} {r : Fin n → ℂ ⊕ Bool}
    (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, cylP (r (σ i)) = reflCyl (cylP (r i))) {F : ℕ → ℕ → ℂ → ℂ} {j : ℕ} {ε η : ℝ} {z : ℂ}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hz : z.re ≠ 0)
    (H : LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) F (π*α) (row α j).u (row α j).v ε η
      (z + rowTau α j))
    (H' : LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) F (π*α) (row α j).u (row α j).v ε η
      (conj z + rowTau α j)) :
    ‖conj (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F α j (conj z)) *
      psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F α j z - 1‖ ≤ 3 * ε := by
  obtain ⟨m, hm⟩ := (phases_int α j).1
  refine refl_ordinary (Inv.geo_plane (π*α) (-m) hr) Complex.differentiable_sinh Complex.differentiable_cosh (Har.sinh_eta _)
    e he L (rowTau_re α j) ?_ h0 h1 hz H H'
  unfold phU at hm
  simp only [rowTau, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  push_cast; linear_combination -hm

/-- `Counts` for an ordinary row from the premises `Trunc.LocalO` on the frontier of a compact set near [x₁,x₂]. -/
theorem counts_row {i : Species} (hi : i.mem K) (hiK : (i.idx : ℕ∞) < K) (e : Ends) {L n : ℕ} {r : Fin n → ℂ ⊕ Bool}
    {F : ℕ → ℕ → ℂ → ℂ} (hF : HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) {0} F) {B : ℕ}
    (hB : (row α i.idx).u + 2 * (row α i.idx).v ≤ B) {τ₀ : ℝ} (hx : ∀ x ∈ Icc (x₁ - τ₀) (x₂ + τ₀), x ≠ 0) (hτ₀ : τ₀ < π) {ε : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / ((B:ℝ) + 4)) {D : Set ℂ} (hD : IsCompact D) (hDs : D ⊆ CRect x₁ x₂ 0 τ₀)
    (hl : ∀ z ∈ frontier D, LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) F (π*α)
      (row α i.idx).u (row α i.idx).v ε (1 / ((B:ℝ) + 4)) (z + rowTau α i.idx))
    (hP : AnalyticOnNhd ℂ (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F α i.idx) D) :
    Counts α K r D i (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F α i.idx) := by
  have hB' : (((row α i.idx).u + 2 * (row α i.idx).v : ℕ) : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have h2 : (((row α i.idx).u + 2 * (row α i.idx).v : ℕ) + 3 : ℝ) * (1 / ((B:ℝ) + 4)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]; linarith
  refine counts_ordinary hi hiK (Good.of_holExt e Complex.differentiable_sinh Complex.differentiable_cosh (Har.sinh_eta _)
    isClosed_singleton (fun w hw => Har.reg_plane hw) (Qplane_diff r) (Inv.Qplane_zeros r) hF) hD (fun z hz => ?_)
    (fun u hu u' hu' => ?_) h0 (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (by positivity)) h2) h2 hl hP
  · change (z + rowTau α i.idx).re ≠ 0
    rw [Complex.add_re, rowTau_re, add_zero]
    exact hx _ (mem_CRect_iff.1 (hDs hz)).1
  · have a1 := (mem_CRect_iff.1 (hDs hu)).2
    have a2 := (mem_CRect_iff.1 (hDs hu')).2
    linarith [abs_sub u.im u'.im]

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {n : ∀ L, Ω L → ℕ} {h : ℕ → ℝ}

/-! ### One interval of centres -/

/-- **The data near one interval of centres for ordinary rows**, 0 ≤ Δ < 1 (13b_precision.tex:45-87, 205-292), for a finite set T
of types of the rows j < K.  G stands for the premises of Lemma B.1 for these rows and possibly further ones (`hG`), A for the
arcs whose vertices belong to the points p₀ (`hA`, `hp₀`). -/
theorem data_ordinary (hL : IsLen α K) (b z : ℝ) (e : Ends) (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ K → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j)) (hh : Tendsto h atTop atTop)
    (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) {T : Finset (Sp K)}
    (hT : ∀ i ∈ T, (i.1.idx : ℕ∞) < K) {τ₁ γ : ℝ} (hτ₁ : 0 < τ₁) (hγ : 0 < γ) {k k' : (Σ L, Ω L) → ℕ}
    {p₀ : ∀ a, Fin (k a) → ℂ} {p' : ∀ a, Fin (k' a) → ℂ} {A : Finset (ℂ × ℕ × ℕ)} (hA : ∀ i ∈ T, rowArcs α i.1.idx ⊆ A)
    (hp₀ : ∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ a) u : ℕ∞) =
      ∑ σ ∈ arcShifts (π*α) A, analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) {G : (Σ L, Ω L) → ℝ → ℝ → ℂ → Prop}
    (hcon : Contours (likely P) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) (CRect x₁ x₂ 0 τ₁) γ G)
    (hG : ∀ a ε η w, G a ε η w → ∀ i ∈ T, LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1)
      (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α) (row α i.1.idx).u (row α i.1.idx).v ε η (w + rowTau α i.1.idx)) :
    ∃ ε₀ τ b₀ M : ℝ, 0 < ε₀ ∧ τ ≤ τ₁ ∧ τ < π ∧ (∀ x ∈ Icc (x₁ - τ) (x₂ + τ), x ≠ 0) ∧
      DataP α P r x₁ x₂ h e.r T (fun a => Sum.elim (p₀ a) (p' a)) G
        (fun i a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) α i.1.idx)
        (fun i => (row α i.1.idx).σ) ε₀ ε₀ γ τ b₀ M := by
  have hπ := Real.pi_pos
  obtain ⟨τ₀, s0, s1, s2⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx (lt_min hτ₁ hπ)
  have s3 : τ₀ < π := s1.trans_le (min_le_right _ _)
  have s4 : τ₀ < τ₁ := s1.trans_le (min_le_left _ _)
  have sub : CRect x₁ x₂ 0 τ₀ ⊆ CRect x₁ x₂ 0 τ₁ := fun z hz => by
    obtain ⟨h2, h3⟩ := mem_CRect_iff.1 hz
    exact mem_CRect_iff.2 ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith⟩
  set B := ∑ i ∈ T, ((row α i.1.idx).u + 2 * (row α i.1.idx).v) with hB
  refine (data_plane hL (T := T) (q := e.r) hh hh' (σ := fun i => (row α i.1.idx).σ)
    (Ψ := fun i a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) α i.1.idx)
    (fun i hi => ?_) s0 hγ (contours_sub hcon sub) (fun a ε z h0 h1 hz H H' i hi => ?_)
    (ε₀ := 1 / ((B:ℝ) + 4)) (η₀ := 1 / ((B:ℝ) + 4)) (fun a ε h0 h1 D hDc hDs hDf i hi hP _ => ?_)
    (fun a u hu i hi k hk j hj => ?_)).elim fun τ ⟨b₀, M, m1, m2⟩ => ⟨1 / ((B:ℝ) + 4), τ, b₀, M, by positivity, by linarith,
      by linarith, fun x hx' => s2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩, m2⟩
  · refine phaseOn_ordinary P hL b z e he r hr hν hF h32 h12 hx (Species.idx_mem i.2).1 ?_
    have := Order.add_one_le_of_lt (hT i hi)
    exact_mod_cast this
  · exact refl_row e he a.1 (hr a.1 a.2) h0 h1 (s2 (mem_CRect_iff.1 hz).1) (hG a _ _ _ H i hi) (hG a _ _ _ H' i hi)
  · exact counts_row i.2 (hT i hi) e (hF a.1 a.2) (Finset.single_le_sum (f := fun i : Sp K =>
      (row α i.1.idx).u + 2 * (row α i.1.idx).v) (fun _ _ => Nat.zero_le _) hi) s2 s3 h0 h1 hDc hDs
      (fun z hz => hG a _ _ _ (hDf z hz) i hi) hP
  · have e1 := ordinary_eq i.2 (hT i hi)
    have e2 : i.1.len α = (row α i.1.idx).u := by rw [e1]; rfl
    have hv := v_pos α i.1.idx
    have hk1 : k ≤ (row α i.1.idx).u + 1 := by omega
    obtain ⟨v1, v2⟩ := row_vertex α i.1.idx k
    obtain ⟨l, hl⟩ := point_plane (hp₀ a) ((mem_CRect_iff.1 hu).2.trans_lt s3)
      (mem_arcs (q := (rowTau α i.1.idx, 0, (row α i.1.idx).u + 2 * (row α i.1.idx).v)) (hA i hi (by simp [rowArcs]))
        (Nat.zero_le _) (by simp only; omega)) v1 (by rw [v2, ← e1]) hj
    exact ⟨.inl l, hl⟩

/-- The roots on ℝ × ℝ/2πℤ converge to the measure of the strings, from the weak convergence on the cylinder with two ends. -/
theorem roots_plane (e : Ends) {ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} (hD : Dn volume (fun i : Sp K => i.1.len α) fun i => spd ρ τ i.1)
    {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool} (h : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((Plane.target α K ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) :
    RootsTo P (fun L => e.r * L) (fun L ω i => posP (r L ω i))
      (strP volume (fun i : Sp K => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) fun i => spd ρ τ i.1) := by
  have : IsFiniteMeasure (strP volume (fun i : Sp K => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
      fun i => spd ρ τ i.1) := strT_finite hD fun _ _ => measurable_id.prodMk measurable_const
  exact rootsTo_P _ h

/-! ### Irrational α -/

/-- The type U_j of the infinite table, 1 ≤ j ≤ N. -/
def rowU (N : ℕ) : {j // j ∈ Finset.Icc 1 N} ↪ Sp ⊤ where
  toFun j := ⟨.U j.1, (Finset.mem_Icc.1 j.2).1, le_top⟩
  inj' _ _ h := Subtype.ext (congrArg (fun i : Sp ⊤ => i.1.idx) h)

/-- The types of the rows j ≤ N of the infinite table. -/
def typesN (N : ℕ) : Finset (Sp ⊤) := (Finset.Icc 1 N).attach.map (rowU N)

theorem mem_typesN {N : ℕ} {i : Sp ⊤} : i ∈ typesN N ↔ i.1.idx ≤ N := by
  constructor
  · intro h
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    exact (Finset.mem_Icc.1 j.2).2
  · intro h
    exact Finset.mem_map.2 ⟨⟨i.1.idx, Finset.mem_Icc.2 ⟨(Species.idx_mem i.2).1, h⟩⟩, Finset.mem_attach _ _,
      Subtype.ext (ordinary_eq i.2 (ENat.natCast_lt_top _)).symm⟩

section Irrational
variable (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
  (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) (e : Ends) (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
  {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
    (fDf α (fun i => (hole α b z i).fn) j) (d j)) (hh : Tendsto h atTop atTop)
  (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0))
include h0 h1 hi hz hd he hr hν hF h32 hh hh'

/-- **The data near one interval of centres, 0 < α ≤ 1/2 irrational**, for all types of the rows j ≤ N (13b_precision.tex:45-87,
205-292): the points p₀, the zeros of the translates of Q, and p', the zeros of the functions 1 + Ψ_j, with multiplicities, the
common contours for these points with `DataP`, and the origin of every point (`Listed`). -/
theorem data_irrational (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (N : ℕ) :
    ∃ (ε₀ τ b₀ M γ : ℝ) (k k' : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (p' : ∀ a, Fin (k' a) → ℂ), 0 < ε₀ ∧ 0 < γ ∧ τ < π ∧
      (∀ x ∈ Icc (x₁ - τ) (x₂ + τ), x ≠ 0) ∧
      (∀ a i, ∃ σ ∈ arcShifts (π*α) (rowsN α N), Qplane (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ a) u : ℕ∞) =
        ∑ σ ∈ arcShifts (π*α) (rowsN α N), analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) ∧
      ZeroList P (Finset.Icc 1 N) (fun j a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) α j)
        (Rect x₁ x₂ 0 (2*τ)) p' ∧
      DataP α P r x₁ x₂ h e.r (typesN N) (fun a => Sum.elim (p₀ a) (p' a)) (fun a ε η w => ∀ j ∈ Icc 1 N,
          LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α)
            (row α j).u (row α j).v ε η (w + rowTau α j))
        (fun i a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) α i.1.idx)
        (fun i => (row α i.1.idx).σ) ε₀ ε₀ γ τ b₀ M ∧
      ∀ᶠ a : Σ L, Ω L in likely P, ∃ F', Listed id (fun y : ℝ => (y : Circ)) (fun j => posP (r a.1 a.2 j))
        (fun v : arcShifts (π*α) (rowsN α N) => (((v:ℂ).im : ℝ) : Circ)) (typesN N)
        (fun i => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) α i.1.idx) (CRect x₁ x₂ 0 τ)
        (Sum.elim (p₀ a) (p' a)) F' := by
  have : Nonempty (Sp ⊤) := ⟨⟨.U 1, le_rfl, le_top⟩⟩
  obtain ⟨τ₁, k, k', p₀, p', γ, hτ₁, hγ, k1, k2, k3, k4⟩ :=
    local_irrational_of_est P h0 h1 hi hz hd e he r hr hν hF h32 hh hh' h12 hx N
  obtain ⟨ε₀, τ, b₀, M, m1, m2, m3, m4, m5⟩ := data_ordinary P (inf_of_irrational h0 h1 hi) b z e he r hr hν hF
    (fun j h1 _ => h32 j h1) hh hh' h12 hx (T := typesN N) (fun i _ => ENat.natCast_lt_top _) hτ₁ hγ
    (fun i hi q hq => mem_rowsN.2 ⟨_, ⟨(Species.idx_mem i.2).1, mem_typesN.1 hi⟩, hq⟩) k2 k4
    fun a ε η w H i hi => H _ ⟨(Species.idx_mem i.2).1, mem_typesN.1 hi⟩
  refine ⟨ε₀, τ, b₀, M, γ, k, k', p₀, p', m1, hγ, m3, m4, k1, k2, k3.mono (Rect_mono (by linarith)), m5, m5.listed m3
    (fun σ hσ => arcShifts_re (fun q hq => ?_) hσ) k2 (k3.2.2.mono fun a ha u hu => ?_)⟩
  · obtain ⟨j, -, hq⟩ := mem_rowsN.1 hq
    simp only [rowArcs, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> exact rowTau_re α j
  · rw [ha u (CRect_sub (by linarith [m5.width]) hu), typesN, Finset.sum_map]
    exact (Finset.sum_attach (Finset.Icc 1 N) fun j => analyticOrderAt (fun z =>
      1 + psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) α j z) u).symm

/-- **Theorem 6.1, first part, for one interval of centres, 0 < α ≤ 1/2 irrational** (13b_precision.tex:205-327), for every finite
set T of types. -/
theorem piece_irrational (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (T : Finset (Sp ⊤)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => P L {ω | ¬ ∃ S : Strings (fun i : Sp ⊤ => i.1.len α) ℝ (n L ω),
      OnPiece volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
        (fun i => spd (rhoE ⊤ α b z) (tauE ⊤ α b z) i.1) T (Ioo x₁ x₂) (e.r * L) (fun i => posP (r L ω i)) (Real.exp (-h L)) δ S ∧
      (∀ s, Pos (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) α (S.t s).1.idx) (S.c s)) ∧ Sep S})
        atTop (𝓝 0) := by
  have hL := inf_of_irrational h0 h1 hi
  have hD := Dn_of_competitor hL (eqComp hL b z)
  obtain ⟨ε₀, τ, b₀, M, γ, k, k', p₀, p', m1, hγ, -, -, -, -, -, m5, -⟩ :=
    data_irrational P h0 h1 hi hz hd e he r hr hν hF h32 hh hh' h12 hx (T.sup fun i => i.1.idx)
  exact piece_plane hL e.r_pos (roots_plane P e hD (Inv.thmA_irrational_of_est P h0 h1 hi hz hd e he r hr hν hF h32).2.2.2) hD
    h12 hh (fun i => Plane.sg_sq α _) m1 m1 hγ
    (m5.sub fun i hi => mem_typesN.2 (Finset.le_sup (f := fun i : Sp ⊤ => i.1.idx) hi)) hδ

/-- **Theorem 6.1, first part, for Δ = cos πα, 0 < α ≤ 1/2 irrational** (13b_precision.tex:15-28, 205-327).  For h_L → ∞,
h_L = o(L), there are strings with the properties of Theorem A(ii) whose deviations are at most e^{-h_L} and whose centres are
available positions, different for strings of one type, with probability tending to one. -/
theorem strong_irrational :
    ∃ S : ∀ L ω, Strings (fun i : Sp ⊤ => i.1.len α) ℝ (n L ω),
      Strong P e.r volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
        (fun i => spd (rhoE ⊤ α b z) (tauE ⊤ α b z) i.1) (halfR e) (fun L ω i => posP (r L ω i))
        (fun L ω i => Pos (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) α i.1.idx)) h S := by
  have hL := inf_of_irrational h0 h1 hi
  have hD := Dn_of_competitor hL (eqComp hL b z)
  exact strong_line e e.r_pos (roots_plane P e hD (Inv.thmA_irrational_of_est P h0 h1 hi hz hd e he r hr hν hF h32).2.2.2) hD hh
    fun x₁ x₂ h12 hx T _ δ hδ => piece_irrational P h0 h1 hi hz hd e he r hr hν hF h32 hh hh' h12.le
      (fun x hx' => (hx hx').2) T hδ
end Irrational

/-! ### Rational α, the ordinary rows -/

/-- **Theorem 6.1, first part, for one interval of centres and the ordinary rows j < J at a rational angle**
(13b_precision.tex:205-327): the hypotheses are those of `Trunc.local_rational_of_est`. -/
theorem piece_rational_ordinary {J : ℕ} (hJ : Complete α J) {b z ν : ℝ} (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z)
    (e : Ends) (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → j ≤ J → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j)) {Is : ℝ → ℝ → ℝ} (hIs : Ang.DataRow α b z J Is)
    (h523 : Ang.LimitDp α (π * (row α J).c)
      (Ang.calP ((row α J).u + (row α J).v : ℕ) Is fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) (hh : Tendsto h atTop atTop)
    (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (T : Finset (Sp (J:ℕ∞)))
    (hT : ∀ i ∈ T, i.1.idx < J) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => P L {ω | ¬ ∃ S : Strings (fun i : Sp (J:ℕ∞) => i.1.len α) ℝ (n L ω),
      OnPiece volume (fun i : Sp (J:ℕ∞) => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
        (fun i => spd (rhoE J α b z) (tauE J α b z) i.1) T (Ioo x₁ x₂) (e.r * L) (fun i => posP (r L ω i)) (Real.exp (-h L)) δ S ∧
      (∀ s, Pos (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) α (S.t s).1.idx) (S.c s)) ∧ Sep S})
        atTop (𝓝 0) := by
  have hL := hJ.isLen
  have hD := Dn_of_competitor hL (eqComp hL b z)
  obtain ⟨τ₁, ς, k, k', p₀, p', γ, hτ₁, hγ, -, -, k2, -, k4⟩ :=
    local_rational_of_est P hJ hd e he r hr hν hF h32 hIs h523 hh hh' h12 hx
  obtain ⟨ε₀, τ, b₀, M, m1, -, -, -, m5⟩ := data_ordinary P hL b z e he r hr hν hF
    (fun j h1 h2 => h32 j h1 (by exact_mod_cast h2)) hh hh' h12 hx (T := T) (fun i hi => by exact_mod_cast hT i hi) hτ₁ hγ
    (fun i hi q hq => mem_rowsJ.2 (.inl ⟨_, ⟨(Species.idx_mem i.2).1, hT i hi⟩, hq⟩)) k2 k4
    fun a ε η w H i hi => H.1 _ ⟨(Species.idx_mem i.2).1, hT i hi⟩
  exact piece_plane hL e.r_pos (roots_plane P e hD (Inv.thmA_rational_of_est P hJ hd e he r hr hν hF h32 hIs h523).2.2.2) hD
    h12 hh (fun i => Plane.sg_sq α _) m1 m1 hγ m5 hδ
end Rows

#print axioms data_irrational
#print axioms strong_irrational
#print axioms piece_rational_ordinary

end XXZ.AnnalsGibbs.TBA.Bridge.Six
