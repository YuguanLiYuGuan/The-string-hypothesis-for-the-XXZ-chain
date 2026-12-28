import Bridge.SixAxis
import Bridge.SixListed

/-!
The counts and the strings over one interval of centres for 0 ≤ Δ < 1, 13b_precision.tex:45-87, 205-327, Δ = cos πα, 0 < α ≤ 1/2.

The centres are real and the heights are angles modulo 2π (`coord_plane`).  The types are the types of a table with K ≤ ∞ rows
(08_arithmetic.tex, `Plane.Sp`): U_j for the rows, and for K < ∞ the second type V_K of the last row.

* `Counts`: the conclusions of Lemma B.1 for one type over a compact set; `counts_ordinary` proves them for the rows j < K.
* `loc_plane`: `Loc` for finitely many types from `Counts`, by the assignment of `alloc_plane`.
* `hgt_inj`, `hgt_after`: the heights of the members of a string and the height after the last member are different.
* `DataP`: the hypotheses of `piece_of_contours` on one rectangle; `data_plane` proves them from the common contours, the bounds
  of the phases, the reflection z ↦ conj z and `Counts`.
* `piece_plane`: strings over one interval from these data.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Metric Function
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc Axis Lim Plane
open Har (Rect Rect_open Rect_mono)
open Inv (CRect)
open XXZ.Step70.Angles

/-! ### The coordinates of the centres -/

/-- The coordinates for 0 ≤ Δ < 1: the centres on ℝ and the heights modulo 2π. -/
theorem coord_plane : Coord (id : ℝ → ℝ) (fun y : ℝ => (y : Circ)) where
  lipX := LipschitzWith.id
  lipZ := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  zero := rfl
  opn a b := by rw [image_id]; exact isOpen_Ioo
  loc := by
    have hπ := Real.pi_pos
    refine ⟨π/2, by positivity, fun x hx y hy e => circ_inj e ?_, fun ζ _ => ⟨rep ζ, ?_, rep_coe ζ⟩⟩
    · rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    · have h1 := (AddCircle.norm_coe_eq_abs_iff (2*π) (x := rep ζ) (by positivity)).2 (by
        rw [abs_of_pos (by positivity : 0 < 2*π), mul_div_cancel_left₀ _ (two_ne_zero)]; exact rep_abs ζ)
      rw [rep_coe] at h1
      exact h1.ge

/-! ### One compact set -/

theorem heights_cases {Z ι : Type*} [MetricSpace Z] {len : ι → ℕ} {hgt : ι → ℕ → Z} {T : Finset ι} {E : ι → Finset Z} {θ : Z}
    (h : θ ∈ heights len hgt T E) : ∃ i ∈ T, (∃ k, 1 ≤ k ∧ k ≤ len i ∧ θ = hgt i k) ∨ θ ∈ E i := by
  classical
  obtain ⟨i, hi, h1⟩ := Finset.mem_biUnion.1 h
  refine ⟨i, hi, (Finset.mem_union.1 h1).imp_left fun h1 => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h1
  exact ⟨k, (Finset.mem_Icc.1 hk).1, (Finset.mem_Icc.1 hk).2, rfl⟩

theorem heights_sub {Z ι : Type*} [MetricSpace Z] {len : ι → ℕ} {hgt : ι → ℕ → Z} {T T' : Finset ι} {E : ι → Finset Z}
    (h : T' ⊆ T) {θ : Z} (hθ : θ ∈ heights len hgt T' E) : θ ∈ heights len hgt T E := by
  classical
  obtain ⟨i, hi, h1⟩ := Finset.mem_biUnion.1 hθ
  exact Finset.mem_biUnion.2 ⟨i, h hi, h1⟩

section Local
variable {α : ℝ} {K : ℕ∞} {n : ℕ} {r : Fin n → ℂ ⊕ Bool} {D : Set ℂ} {i : Species} {Ψ : ℂ → ℂ}

/-- The heights whose roots are subtracted from the roots at the height of the last member: the height after the last member for
the types of the rows j < K, and none for the last pair of a finite table. -/
def afterP (α : ℝ) (K : ℕ∞) (i : Species) : Finset Circ :=
  if (i.idx : ℕ∞) < K then {((angle α i (i.len α + 1 : ℕ) : ℝ) : Circ)} else ∅

/-- **The conclusions of Lemma B.1 for the type i** over a compact set D (13b_precision.tex:252-292), for the numbers of the roots
over D at the vertices k = 0, …, u_i + 1 of this type. -/
structure Counts (α : ℝ) (K : ℕ∞) (r : Fin n → ℂ ⊕ Bool) (D : Set ℂ) (i : Species) (Ψ : ℂ → ℂ) : Prop where
  low : ∀ k ∈ Finset.Icc 1 (i.len α), (overP r D (angle α i (i.len α))).ncard ≤ (overP r D (angle α i k)).ncard
  ends : (i.idx : ℕ∞) < K → (overP r D (angle α i 0)).ncard = (overP r D (angle α i (i.len α + 1 : ℕ))).ncard ∧
    (overP r D (angle α i (i.len α + 1 : ℕ))).ncard ≤ (overP r D (angle α i (i.len α))).ncard
  le : (((overP r D (angle α i (i.len α))).ncard -
    (if (i.idx : ℕ∞) < K then (overP r D (angle α i (i.len α + 1 : ℕ))).ncard else 0) : ℕ) : ℤ) ≤
      Rouche.count (fun z => 1 + Ψ z) D

/-- The density of a type is the mass of the line of its last member minus the masses at the heights `afterP`. -/
theorem mult_after (hL : IsLen α K) (i i' : Sp K) :
    (mult (fun i : Sp K => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) i' {((angle α i.1 (i.1.len α) : ℝ) : Circ)} : ℤ) -
      ∑ θ ∈ afterP α K i.1, (mult (fun i : Sp K => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) i' {θ} : ℤ) =
        open Classical in if i' = i then 1 else 0 := by
  have e : ∀ O : Set Circ, mult (fun i : Sp K => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) i' O =
      mult (Species.len α) (fun i k => ((angle α i k : ℝ) : Circ)) i'.1 O := fun O => rfl
  classical
  have e' : ((if i'.1 = i.1 then 1 else 0 : ℤ)) = if i' = i then 1 else 0 := by
    by_cases h : i' = i
    · rw [ite_eq_left h, ite_eq_left (congrArg Subtype.val h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (Subtype.ext h')]
  unfold afterP
  rcases (Species.idx_mem i.2).2.lt_or_eq with hi | hi
  · rw [ite_eq_left hi, Finset.sum_singleton, e, e, mult_plane hL i'.2 i.2,
      ite_eq_right (no_partner_of_lt hL i'.2 i.2 hi), sub_zero]
    convert e' using 2
  · rw [ite_eq_right hi.not_lt, Finset.sum_empty, sub_zero, e, mult_last hL i'.2 i.2 hi]
    push_cast
    convert e' using 2

/-- The vertices k and k' of a type, 0 < k' - k ≤ u_i, have different heights: the edges strictly inside the arc of the type are
farther from π than its two ends (Lemma 4.4), and the two ends are different. -/
theorem angle_ne (hL : IsLen α K) (i : Sp K) {k k' : ℕ} (h1 : k < k') (h2 : k' ≤ k + i.1.len α) :
    ((angle α i.1 k : ℝ) : Circ) ≠ ((angle α i.1 k' : ℝ) : Circ) := fun h => by
  have ha := (Species.data hL i.1 (Species.idx_mem i.2)).tiedArc 0
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h1
  have h3 : 2 * ((d+1 : ℕ) : ℝ) * (π*α) = 2 * π * m := by
    rw [zsmul_eq_mul] at hm
    unfold angle at hm
    push_cast at hm ⊢
    linear_combination -hm
  rcases (show d + 1 ≤ i.1.len α by omega).lt_or_eq with h4 | h4
  · have h5 := ha.inside (d+1) (Nat.succ_pos _) h4
    rw [h3, dpi_shift _ m] at h5
    exact lt_irrefl _ h5
  · exact ha.distinct m (h4 ▸ h3)

/-- The members of a string of type i have different heights. -/
theorem hgt_inj (hL : IsLen α K) (i : Sp K) (k k' : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ i.1.len α) (h3 : 1 ≤ k') (h4 : k' ≤ i.1.len α)
    (h : ((angle α i.1 k : ℝ) : Circ) = ((angle α i.1 k' : ℝ) : Circ)) : k = k' := by
  rcases lt_trichotomy k k' with h5 | h5 | h5
  · exact absurd h (angle_ne hL i h5 (by omega))
  · exact h5
  · exact absurd h.symm (angle_ne hL i h5 (by omega))

/-- The height after the last member of a string is not the height of a member. -/
theorem hgt_after (hL : IsLen α K) (i : Sp K) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ i.1.len α) :
    ((angle α i.1 k : ℝ) : Circ) ∉ afterP α K i.1 := fun h => by
  unfold afterP at h
  split_ifs at h with h3
  · exact angle_ne hL i (show k < i.1.len α + 1 by omega) (by omega) (Finset.mem_singleton.1 h)
  · exact absurd h (Finset.notMem_empty _)

/-- **Lemma B.1 for an ordinary row** (13b_precision.tex:252-280) on a compact set D whose frontier carries the premises
`Trunc.LocalO`. -/
theorem counts_ordinary (hi : i.mem K) (hiK : (i.idx : ℕ∞) < K) {h : ℕ → ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} {V : Set ℂ}
    (G : Good h (Qplane r) F (π*α) V) (hD : IsCompact D) (hDV : ∀ z ∈ D, z + rowTau α i.idx ∈ V)
    (hw : ∀ u ∈ D, ∀ u' ∈ D, |u.im - u'.im| < 2 * π) {ε η : ℝ} (hε : 0 ≤ ε)
    (h1 : (((row α i.idx).u + 2 * (row α i.idx).v : ℕ) + 3 : ℝ) * ε < 1)
    (h2 : (((row α i.idx).u + 2 * (row α i.idx).v : ℕ) + 3 : ℝ) * η < 1)
    (hl : ∀ z ∈ frontier D, LocalO h (Qplane r) F (π*α) (row α i.idx).u (row α i.idx).v ε η (z + rowTau α i.idx))
    (hP : AnalyticOnNhd ℂ (psiP h F α i.idx) D) : Counts α K r D i (psiP h F α i.idx) := by
  cases i with
  | V j => exact absurd hi.2 hiK.ne
  | U j =>
    change (j:ℕ∞) < K at hiK
    change ((((row α j).u + 2 * (row α j).v : ℕ) : ℝ) + 3) * ε < 1 at h1
    have h0 : (0:ℝ) ≤ (((row α j).u + 2 * (row α j).v : ℕ) : ℝ) := Nat.cast_nonneg _
    obtain ⟨-, a2, a3, a4, -, a6⟩ := row_counts G hD (a := rowTau α j) hDV (u_pos α j hi.1) (v_pos α j) hε
      (by nlinarith) (by nlinarith) h2 hl hP
    rw [show (row α j).u + (row α j).v + 1 = (row α j).v + ((row α j).u + 1) by omega] at a3 a4 a6
    rw [show (row α j).u + (row α j).v = (row α j).v + (row α j).u from Nat.add_comm _ _] at a2 a4 a6
    have a7 : ∀ k ≤ (row α j).u + 1, cntQ (Qplane r) (π*α) (rowTau α j) D ((row α j).v + k) =
        (overP r D (angle α (.U j) k)).ncard := fun k hk => by
      rw [cntQ_plane hD (rowTau_re α j) hw r _ fun z hz => (hl z hz).1.1 _ (by
        have := v_pos α j; change _ ≤ (row α j).u + 2 * (row α j).v + 1; omega)]
      congr 2
      simp only [rowTau, tU, angle, Species.sg, Species.wid, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      push_cast; ring
    rw [a7 _ (Nat.le_succ _)] at a2 a4 a6
    rw [a7 _ le_rfl] at a3 a4 a6
    have a8 := a7 0 (Nat.zero_le _)
    rw [Nat.add_zero] at a8
    rw [a8] at a3
    refine ⟨fun k hk => ?_, fun _ => ⟨a3, a4⟩, ?_⟩
    · obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
      have k2' : k ≤ (row α j).u := k2
      have := a2 ((row α j).v + k) (by omega) (by omega)
      rwa [a7 k (by omega)] at this
    · rw [ite_eq_left (show ((Species.U j).idx : ℕ∞) < K from hiK)]; exact a6

/-- **The conclusions of Lemma B.1 and the assignment for finitely many types of the table** on a compact set D near the real
axis (13b_precision.tex:252-310).  By `hd` the roots over D at two different heights of the list are different. -/
theorem loc_plane (hL : IsLen α K) {T : Finset (Sp K)} {τ : ℝ} (hDτ : ∀ z ∈ D, |z.im| ≤ τ)
    (hd : ∀ θ ∈ heights (fun i : Sp K => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) T fun i => afterP α K i.1,
      ∀ θ' ∈ heights (fun i : Sp K => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) T fun i => afterP α K i.1,
        ∀ y y' : ℝ, |y| ≤ τ → |y'| ≤ τ → (y : Circ) + θ = (y' : Circ) + θ' → θ = θ' ∧ y = y')
    {Ψ : Sp K → ℂ → ℂ} (hc : ∀ i ∈ T, Counts α K r D i.1 (Ψ i)) :
    ∃ m, Loc id (fun y : ℝ => (y : Circ)) (fun i : Sp K => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) T
      (fun i => afterP α K i.1) (fun j => posP (r j)) Ψ D m := by
  classical
  set w : Fin n → Option (ℝ × Circ) := fun j => posP (r j) with hw
  set R : Circ → Finset (Fin n) := fun θ => (toFinite (rootsOver id (fun y : ℝ => (y : Circ)) w D θ)).toFinset with hR
  have hRm : ∀ θ j, j ∈ R θ ↔ j ∈ rootsOver id (fun y : ℝ => (y : Circ)) w D θ := fun θ i => Finite.mem_toFinset _
  have hcard : ∀ θ, (rootsOver id (fun y : ℝ => (y : Circ)) w D θ).ncard = (R θ).card := fun θ => ncard_eq_toFinset_card _ _
  have hov : ∀ x : ℝ, (overP r D x).ncard = (R (x : Circ)).card := fun x => hcard (x : Circ)
  let e : Species → ℕ := fun i => if (i.idx : ℕ∞) < K then (R (angle α i (i.len α + 1 : ℕ) : ℝ)).card else 0
  obtain ⟨g, hg, hgR⟩ := alloc_plane hL (T.image Subtype.val) (fun i hi => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi; exact j.2) R (fun i hi i' hi' k hk k' hk' hne => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hi'
      refine Finset.disjoint_left.2 fun l hl hl' => hne ?_
      obtain ⟨u, hu, e1⟩ := (hRm _ _).1 hl
      obtain ⟨u', hu', e2⟩ := (hRm _ _).1 hl'
      have e3 := Option.some_injective _ (e1.symm.trans e2)
      rw [Prod.mk.injEq] at e3
      exact (hd _ (mem_heights hj (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2) _
        (mem_heights hj' (Finset.mem_Icc.1 hk').1 (Finset.mem_Icc.1 hk').2) _ _ (hDτ u hu) (hDτ u' hu') e3.2).1)
    e (fun i hi k hk => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      have := (hc j hj).low k hk
      rwa [hov, hov] at this) (fun i hi hiK => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      have := ((hc j hj).ends hiK).1
      rw [hov, hov] at this
      have e1 : e j.1 = (R (angle α j.1 (j.1.len α + 1 : ℕ) : ℝ)).card := ite_eq_left hiK
      exact ⟨this.trans e1.symm, e1.symm⟩) (fun i hi hiK => ite_eq_right hiK.not_lt)
  have hin : ∀ i : T, i.1.1 ∈ T.image Subtype.val := fun i => Finset.mem_image_of_mem _ i.2
  have he : ∀ i : Sp K, ∑ θ ∈ afterP α K i.1, (R θ).card = e i.1 := fun i => by
    unfold afterP
    by_cases hi : (i.1.idx : ℕ∞) < K
    · rw [ite_eq_left hi, Finset.sum_singleton]; exact (ite_eq_left hi).symm
    · rw [ite_eq_right hi, Finset.sum_empty]; exact (ite_eq_right hi).symm
  have he' : ∀ i ∈ T, e i.1 ≤ (R (angle α i.1 (i.1.len α) : ℝ)).card := fun i hi => by
    by_cases hiK : (i.1.idx : ℕ∞) < K
    · have := ((hc i hi).ends hiK).2
      rw [hov, hov] at this
      exact (ite_eq_left hiK).trans_le this
    · exact (ite_eq_right hiK).trans_le (Nat.zero_le _)
  refine ⟨fun i => (R (angle α i.1 (i.1.len α) : ℝ)).card - e i.1, fun i hi => ?_, fun i hi => ?_,
    fun v => g ⟨⟨v.1.1.1, hin v.1⟩, v.2⟩, fun v v' h => ?_, fun v => (hRm _ _).1 (hgR ⟨⟨v.1.1.1, hin v.1⟩, v.2⟩)⟩
  · simp only [hcard]
    rw [he]
    exact Nat.sub_add_cancel (he' i hi)
  · have := (hc i hi).le
    simp only [hov] at this
    exact this
  · obtain ⟨⟨⟨i, hi⟩, hiT⟩, v⟩ := v
    obtain ⟨⟨⟨i', hi'⟩, hiT'⟩, v'⟩ := v'
    have h3 := hg h
    simp only [Sigma.mk.injEq, Subtype.mk.injEq] at h3
    obtain ⟨rfl, h3⟩ := h3
    obtain rfl := eq_of_heq h3
    rfl
end Local

/-! ### One interval of centres -/

section Piece
variable {α : ℝ} {K : ℕ∞} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)}
  {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool} {x₁ x₂ : ℝ} {h : ℕ → ℝ} {q : ℕ} {T : Finset (Sp K)} {κ' : (Σ L, Ω L) → Type*}
  [∀ a, Fintype (κ' a)] {p : ∀ a, κ' a → ℂ} {G : (Σ L, Ω L) → ℝ → ℝ → ℂ → Prop} {Ψ : Sp K → (Σ L, Ω L) → ℂ → ℂ} {σ : Sp K → ℝ}
  {ε₀ η₀ γ : ℝ}

/-- **The data near one interval [x₁,x₂] of centres for 0 ≤ Δ < 1** (13b_precision.tex:45-87, 205-292), in the form of the
hypotheses of `piece_of_contours`, for a finite set T of types and N = qL.  On the closed rectangle of half-width τ about [x₁,x₂]:
`con`, the common contours for the points p, with the premises G off the discs; `phase`, the bounds b₀ and M of the derivatives of
the phases; `modulus`, |Ψ_i| = 1 + O(e^{-γL/2}) on the real axis; `loc`, the counts and the assignment for every compact set
whose frontier carries the premises G with ε ≤ ε₀ and η = η₀; `pts`, every root at a height of the types in T is a point p;
`simple`, the zeros of the functions 1 + Ψ_i are simple. -/
structure DataP (α : ℝ) (P : ∀ L, Measure (Ω L)) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool) (x₁ x₂ : ℝ) (h : ℕ → ℝ) (q : ℕ)
    (T : Finset (Sp K)) (p : ∀ a, κ' a → ℂ) (G : (Σ L, Ω L) → ℝ → ℝ → ℂ → Prop) (Ψ : Sp K → (Σ L, Ω L) → ℂ → ℂ)
    (σ : Sp K → ℝ) (ε₀ η₀ γ τ b₀ M : ℝ) : Prop where
  width : 0 < τ
  low : 0 < b₀
  con : Contours (likely P) (fun a => a.1) (fun a => h a.1) p (CRect x₁ x₂ 0 τ) γ G
  phase : ∀ᶠ a : Σ L, Ω L in likely P, ∀ i ∈ T, PhaseOn (Rect x₁ x₂ 0 τ) (σ i) ((q * a.1 : ℕ) : ℝ) b₀ M (Ψ i a)
  modulus : ∀ᶠ a : Σ L, Ω L in likely P, ∀ i ∈ T, ∀ x ∈ Icc (x₁ - τ) (x₂ + τ),
    |Real.log ‖Ψ i a x‖| ≤ 3 * Real.exp (-(γ/2 * a.1))
  loc : ∀ᶠ a : Σ L, Ω L in likely P, ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ D, IsCompact D → D ⊆ CRect x₁ x₂ 0 τ →
    (∀ z ∈ frontier D, G a ε η₀ z) → ∀ T' ⊆ T, ∃ m, Loc id (fun y : ℝ => (y : Circ)) (fun i : Sp K => i.1.len α)
      (fun i k => ((angle α i.1 k : ℝ) : Circ)) T' (fun i => afterP α K i.1) (fun j => posP (r a.1 a.2 j)) (fun i => Ψ i a) D m
  pts : ∀ a : Σ L, Ω L, ∀ θ ∈ heights (fun i : Sp K => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) T
    (fun i => afterP α K i.1), ∀ j, ∀ z ∈ CRect x₁ x₂ 0 τ, posP (r a.1 a.2 j) = some (z.re, (z.im : Circ) + θ) → ∃ k, p a k = z
  simple : ∀ᶠ a : Σ L, Ω L in likely P, ∀ i ∈ T, ∀ u ∈ CRect x₁ x₂ 0 τ, 1 + Ψ i a u = 0 →
    analyticOrderAt (fun z => 1 + Ψ i a z) u = 1

theorem DataP.sub {τ b₀ M : ℝ} (hd : DataP α P r x₁ x₂ h q T p G Ψ σ ε₀ η₀ γ τ b₀ M) {T' : Finset (Sp K)} (hT : T' ⊆ T) :
    DataP α P r x₁ x₂ h q T' p G Ψ σ ε₀ η₀ γ τ b₀ M :=
  ⟨hd.width, hd.low, hd.con, hd.phase.mono fun _ ha i hi => ha i (hT hi), hd.modulus.mono fun _ ha i hi => ha i (hT hi),
    hd.loc.mono fun _ ha ε h0 h1 D hDc hDs hDf T'' hT'' => ha ε h0 h1 D hDc hDs hDf T'' (hT''.trans hT),
    fun a θ hθ => hd.pts a θ (heights_sub hT hθ), hd.simple.mono fun _ ha i hi => ha i (hT hi)⟩

/-- **The origin of the points of the contours** (13b_precision.tex:210-219), `Listed`: the points p₀ are the zeros of the
translates Q(·+σ), σ ∈ V, and the points p' are the zeros of the functions 1 + Ψ_i, i ∈ T, with multiplicities. -/
theorem DataP.listed [Nonempty (Sp K)] {τ b₀ M : ℝ} (hd : DataP α P r x₁ x₂ h q T p G Ψ σ ε₀ η₀ γ τ b₀ M) (hτ : τ < π)
    {V : Finset ℂ} (hV : ∀ σ ∈ V, σ.re = 0) {k k' : (Σ L, Ω L) → ℕ} {p₀ : ∀ a, Fin (k a) → ℂ} {p' : ∀ a, Fin (k' a) → ℂ}
    (h1 : ∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ a) u : ℕ∞) =
      ∑ σ ∈ V, analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u)
    (h2 : ∀ᶠ a : Σ L, Ω L in likely P, ∀ u ∈ CRect x₁ x₂ 0 τ,
      (mul (p' a) u : ℕ∞) = ∑ i ∈ T, analyticOrderAt (fun z => 1 + Ψ i a z) u) :
    ∀ᶠ a : Σ L, Ω L in likely P, ∃ F, Listed id (fun y : ℝ => (y : Circ)) (fun j => posP (r a.1 a.2 j))
      (fun v : V => (((v:ℂ).im : ℝ) : Circ)) T (fun i => Ψ i a) (CRect x₁ x₂ 0 τ) (Sum.elim (p₀ a) (p' a)) F := by
  filter_upwards [hd.simple, h2] with a h3 h4
  refine exists_listed (fun u hu => mul_plane hV (h1 a u ?_)) h4 h3
  have h5 := abs_lt.1 ((mem_CRect_iff.1 hu).2.trans_lt hτ)
  exact ⟨h5.1.le, by linarith⟩

theorem arcShifts_re {t : ℝ} {B : Finset (ℂ × ℕ × ℕ)} (hB : ∀ q ∈ B, q.1.re = 0) {σ : ℂ} (h : σ ∈ arcShifts t B) : σ.re = 0 := by
  classical
  obtain ⟨q, hq, h1⟩ := Finset.mem_biUnion.1 h
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h1
  simp [sh, hB q hq]

/-- **The data near one interval of centres** (13b_precision.tex:45-87, 205-292) from the common contours with the premises G on
the closed rectangle of half-width τ₀ about [x₁,x₂] (`hcon`), the bounds of the phases (`hPh`), conj Ψ(conj z) Ψ(z) = 1 + O(ε) at
the points where the premises hold (`hrefl`), the conclusions of Lemma B.1 for the sets whose frontier carries the premises
(`hcnt`), and the fact that every root at one of the vertices is one of the points p (`hpts`). -/
theorem data_plane (hL : IsLen α K) (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0))
    (hPh : ∀ i ∈ T, ∃ τ b₀ M : ℝ, 0 < τ ∧ 0 < b₀ ∧ ∀ᶠ a in likely P,
      PhaseOn (Rect x₁ x₂ 0 τ) (σ i) ((q * a.1 : ℕ) : ℝ) b₀ M (Ψ i a)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ)
    (hcon : Contours (likely P) (fun a => a.1) (fun a => h a.1) p (CRect x₁ x₂ 0 τ₀) γ G)
    (hrefl : ∀ a ε z, 0 ≤ ε → ε ≤ 1 → z ∈ CRect x₁ x₂ 0 τ₀ → G a ε 1 z → G a ε 1 (conj z) → ∀ i ∈ T,
      ‖conj (Ψ i a (conj z)) * Ψ i a z - 1‖ ≤ 3 * ε)
    (hcnt : ∀ a : Σ L, Ω L, ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ D, IsCompact D → D ⊆ CRect x₁ x₂ 0 τ₀ →
      (∀ z ∈ frontier D, G a ε η₀ z) → ∀ i ∈ T, AnalyticOnNhd ℂ (Ψ i a) D → (∀ z ∈ D, Ψ i a z ≠ 0) →
        Counts α K (r a.1 a.2) D i.1 (Ψ i a))
    (hpts : ∀ a : Σ L, Ω L, ∀ u ∈ CRect x₁ x₂ 0 τ₀, ∀ i ∈ T, ∀ k : ℕ, k ≤ i.1.len α ∨ (i.1.idx : ℕ∞) < K ∧ k = i.1.len α + 1 →
      ∀ j, posP (r a.1 a.2 j) = some (u.re, ((u.im + angle α i.1 k : ℝ) : Circ)) → ∃ k', p a k' = u) :
    ∃ τ b₀ M : ℝ, τ ≤ τ₀ ∧ DataP α P r x₁ x₂ h q T p G Ψ σ ε₀ η₀ γ τ b₀ M := by
  classical
  obtain ⟨τ₂, b₀, M, hτ₂, -, hb, hPh⟩ := phaseOn_unif P T hPh one_pos
  obtain ⟨y₁, hy₁, hsep⟩ := coord_plane.sep
    (heights (fun i : Sp K => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) T fun i => afterP α K i.1)
  obtain ⟨τ, hτ, g1, g2, g3, -⟩ := exists_width hτ₀ hτ₂ hy₁ one_pos
  have sub1 : CRect x₁ x₂ 0 τ ⊆ CRect x₁ x₂ 0 τ₀ := fun z hz => by
    obtain ⟨h2, h3⟩ := mem_CRect_iff.1 hz
    exact mem_CRect_iff.2 ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith⟩
  have sub2 : CRect (x₁ - τ) (x₂ + τ) 0 τ ⊆ CRect x₁ x₂ 0 τ₀ := fun z hz => by
    obtain ⟨h2, h3⟩ := mem_CRect_iff.1 hz
    exact mem_CRect_iff.2 ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith⟩
  have sub3 : CRect x₁ x₂ 0 τ ⊆ Rect x₁ x₂ 0 τ₂ := CRect_sub (by linarith)
  refine ⟨τ, b₀, M, by linarith, hτ, hb, contours_sub hcon sub1,
    hPh.mono fun a ha i hi => (ha i hi).mono (Rect_mono (by linarith)) le_rfl le_rfl,
    (Filter.eventually_all_finset _).2 fun i hi => modulus_contours (likely_fst P tendsto_id) (likely_fst P hh)
      (likely_fst P hh') hτ hγ (contours_sub hcon sub2) (hPh.mono fun a ha => (ha i hi).hol.mono fun z hz =>
        ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩)
      (Eventually.of_forall fun a ε z h0 h1 hz H H' => hrefl a ε z h0 h1 (sub2 (Inv.Rect_sub _ _ _ _ hz)) H H' i hi), ?_, ?_,
    hPh.mono fun a ha i hi => (phase_simple (Rect_open _ _ _ _) hb (ha i hi) sub3).2⟩
  · filter_upwards [hPh] with a ha ε h0 h1 D hDc hDs hDf T' hT'
    exact loc_plane hL (τ := y₁) (fun z hz => by linarith [(mem_CRect_iff.1 (hDs hz)).2])
      (fun θ hθ θ' hθ' => hsep θ (heights_sub hT' hθ) θ' (heights_sub hT' hθ')) fun i hi =>
      hcnt a ε h0 h1 D hDc (hDs.trans sub1) hDf i (hT' hi)
        (((ha i (hT' hi)).hol.analyticOnNhd (Rect_open _ _ _ _)).mono (hDs.trans sub3))
        fun z hz => (ha i (hT' hi)).ne z (sub3 (hDs hz))
  · intro a θ hθ j z hz hj
    obtain ⟨i, hi, ⟨k, -, h2, rfl⟩ | h1⟩ := heights_cases hθ
    · exact hpts a z (sub1 hz) i hi k (.inl h2) j hj
    · by_cases h2 : (i.1.idx : ℕ∞) < K
      · rw [show afterP α K i.1 = _ from ite_eq_left h2] at h1
        rw [Finset.mem_singleton.1 h1] at hj
        exact hpts a z (sub1 hz) i hi _ (.inr ⟨h2, rfl⟩) j hj
      · rw [show afterP α K i.1 = _ from ite_eq_right h2] at h1
        exact absurd h1 (Finset.notMem_empty _)

/-- **Strings over one interval of centres for 0 ≤ Δ < 1** (13b_precision.tex:205-327) from the data `DataP`, for a finite set T
of types of a table with K ≤ ∞ rows. -/
theorem piece_plane (hL : IsLen α K) (hq : 0 < q) {ρ : Sp K → ℝ → ℝ}
    (hR : RootsTo P (fun L => q * L) (fun L ω i => posP (r L ω i))
      (strP volume (fun i : Sp K => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) ρ))
    (hD : Dn volume (fun i : Sp K => i.1.len α) ρ) (h12 : x₁ ≤ x₂) (hh : Tendsto h atTop atTop) (hσ : ∀ i, σ i * σ i = 1)
    (hε₀ : 0 < ε₀) (hη₀ : 0 < η₀) (hγ : 0 < γ) {τ b₀ M : ℝ} (hd : DataP α P r x₁ x₂ h q T p G Ψ σ ε₀ η₀ γ τ b₀ M) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun L => P L {ω | ¬ ∃ S : Strings (fun i : Sp K => i.1.len α) ℝ (n L ω),
      OnPiece volume (fun i : Sp K => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) ρ T (Ioo x₁ x₂) (q * L)
        (fun i => posP (r L ω i)) (Real.exp (-h L)) δ S ∧ (∀ s, Pos (Ψ (S.t s) ⟨L, ω⟩) (S.c s)) ∧ Sep S}) atTop (𝓝 0) := by
  have h1 := piece_of_contours (E := fun i : Sp K => afterP α K i.1) coord_plane hq hR hD (T := T)
    (fun i _ => (Species.data hL i.1 (Species.idx_mem i.2)).len_pos) (fun i _ i' => by convert mult_after hL i i' using 2) h12
    (injOn_id _) (by rw [image_id]; exact (convex_Ioo x₁ x₂).addHaar_frontier volume) hh hd.width hγ hd.con hσ hd.low hd.phase
    (hd.modulus.mono fun a ha i hi x hx => ha i hi x (Ioo_subset_Icc_self hx)) hε₀ hη₀
    (hd.loc.mono fun a ha ε h0 h1 D hDc hDs hDf => ha ε h0 h1 D hDc hDs hDf T subset_rfl) (Eventually.of_forall hd.pts) hδ
  refine likely_imp h1 fun L ω ⟨S, h2, h3, h4⟩ => ⟨S, by rwa [image_id] at h2, fun s => ?_, h4⟩
  obtain ⟨x, -, h5, h6⟩ := h3 s
  exact (show S.c s = x from h5) ▸ h6
end Piece

#print axioms loc_plane
#print axioms data_plane
#print axioms piece_plane

end XXZ.AnnalsGibbs.TBA.Bridge.Six
