import AnnalsGibbs.ClaudeTBATruncM
import Bridge.SixListed

/-!
Strings over one interval of centres for the table of types of Δ ≥ 1 (one type for every length j ≥ 1), 13b_precision.tex:205-327:
the part that is common to Δ = 1 and Δ > 1, t = η > 0.

The type j has the row U = (j,1).  In the coordinate w of the line of the centres its members have the heights
θ_{j,k} = (2k-j-1)t, and the heights before the first and after the last member are ∓(j+1)t.

* `loc_axis`: Lemma B.1 for the rows 1, …, N and the assignment give `Loc` for a compact set D;
* `DataA`: the hypotheses of `piece_of_contours` and `far_of_contours` for these rows on one rectangle; `data_axis` proves them
  from the common contours of `Trunc.local_isotropic_of_est` and `Trunc.local_easyAxis_of_est` and the bounds of p_j';
* `piece_axis`: the strings over one interval of centres.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Metric Function
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc Axis Lim
open Har (Rect Rect_open Rect_mono EdgeReg PsiO)
open Inv (CRect HolExt UnitTwist MidGeo)
open XXZ.Step70.Angles

section Local
variable {X : Type*} [PseudoMetricSpace X] {φ : ℝ → X} {n : ℕ} {w : Fin n → Option (X × ℝ)} {D : Set ℂ}

/-- The roots over one low set at two heights with a larger distance are different. -/
theorem rootsOver_disjoint {τ θ θ' : ℝ} (hD : ∀ u ∈ D, |u.im| ≤ τ) (h : 2 * τ < |θ - θ'|) :
    Disjoint (rootsOver φ id w D θ) (rootsOver φ id w D θ') := by
  refine disjoint_left.2 ?_
  rintro j ⟨u, hu, e⟩ ⟨u', hu', e'⟩
  have h1 := (Prod.mk.injEq _ _ _ _).mp (Option.some_injective _ (e.symm.trans e'))
  have h2 : θ - θ' = u'.im - u.im := by have := h1.2; simp only [id] at this; linarith
  have h3 := abs_sub u'.im u.im
  rw [← h2] at h3
  linarith [hD u hu, hD u' hu']

variable {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} {t : ℝ} {V : Set ℂ}

/-- **Lemma B.1 and the assignment for the rows 1, …, N** (13b_precision.tex:252-310, appendices/fus_roots.tex:20-74), Δ ≥ 1, on
a compact set D near the real axis whose frontier carries the premises `Trunc.LocalO` of these rows: with m_j the number of the
roots over D at the height (j-1)t minus the number at (j+1)t, `Loc` holds for every set T of types j ≤ N.  By `hcnt` the zeros
of Q are the roots. -/
theorem loc_axis (G : Good h Q F t V) (ht : 0 < t) {N : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 N) (hD : IsCompact D)
    (hV : ∀ z ∈ D, ∀ j, z + rowSh t j ∈ V) {τ : ℝ} (hτ : 2 * τ < t) (hDτ : ∀ z ∈ D, |z.im| ≤ τ)
    (hcnt : ∀ (b : ℂ) (l : ℕ), b.re = 0 → (∀ z ∈ frontier D, Q (z + b + sh t l) ≠ 0) →
      cntQ Q t b D l = (rootsOver φ id w D (b.im + (2*(l:ℝ) - 1) * t)).ncard)
    {ε η₀ : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η₀) (h1 : ((N:ℝ) + 3) * ε < 1) (h2 : ((N:ℝ) + 5) * η₀ < 1)
    (hl : ∀ z ∈ frontier D, ∀ j ∈ Icc 1 N, LocalO h Q F t j 1 ε η₀ (z + rowSh t j))
    (hP : ∀ j ∈ Icc 1 N, AnalyticOnNhd ℂ (psiRow h F t j) D) :
    ∃ m : ℕ → ℕ, Loc φ id (fun j : ℕ => j) (axisH t) T (fun j => {((j:ℝ) + 1) * t}) w (psiRow h F t) D m := by
  classical
  set R : ℝ → Finset (Fin n) := fun θ => (toFinite (rootsOver φ id w D θ)).toFinset with hR
  have hRm : ∀ θ i, i ∈ R θ ↔ i ∈ rootsOver φ id w D θ := fun θ i => Finite.mem_toFinset _
  have hcard : ∀ θ, (rootsOver φ id w D θ).ncard = (R θ).card := fun θ => ncard_eq_toFinset_card _ _
  -- the conclusions of Lemma B.1 for the row j
  have key : ∀ j ∈ Icc 1 N, (∀ k ∈ Icc 1 j, (R (((j:ℝ) - 1) * t)).card ≤ (R (axisH t j k)).card) ∧
      (R (-((j:ℝ) + 1) * t)).card = (R (((j:ℝ) + 1) * t)).card ∧ (R (((j:ℝ) + 1) * t)).card ≤ (R (((j:ℝ) - 1) * t)).card ∧
      (((R (((j:ℝ) - 1) * t)).card - (R (((j:ℝ) + 1) * t)).card : ℕ) : ℤ) ≤ Rouche.count (fun z => 1 + psiRow h F t j z) D := by
    intro j hj
    have hjN : (j:ℝ) ≤ N := by exact_mod_cast hj.2
    have c0 : ((j + 2*1 : ℕ) : ℝ) = j + 2 := by push_cast; ring
    have c1 : ((j:ℝ) + 3) * ε ≤ (N + 3) * ε := by gcongr
    have c2 : ((j:ℝ) + 5) * η₀ ≤ (N + 5) * η₀ := by gcongr
    have c3 : (3:ℝ) * ε ≤ (N + 3) * ε := by gcongr; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    obtain ⟨-, a2, a3, a4, -, a6⟩ := row_counts G hD (a := rowSh t j) (u := j) (v := 1) (fun z hz => hV z hz j) hj.1 le_rfl hε
      (by linarith) (by rw [c0]; linarith) (by rw [c0]; linarith) (fun z hz => hl z hz j hj) (hP j hj)
    have a7 : ∀ l ≤ j + 3, cntQ Q t (rowSh t j) D l = (R ((2*(l:ℝ) - j - 3) * t)).card := fun l hl' => by
      rw [hcnt _ l (by simp [rowSh]) fun z hz => (hl z hz j hj).1.1 l (by omega), hcard]
      congr 2
      simp [rowSh]; ring
    rw [a7 (j+1) (by omega), show (2*((j+1:ℕ):ℝ) - j - 3) * t = ((j:ℝ) - 1) * t by push_cast; ring] at a2 a4 a6
    rw [a7 (j+1+1) (by omega), show (2*((j+1+1:ℕ):ℝ) - j - 3) * t = ((j:ℝ) + 1) * t by push_cast; ring] at a3 a4 a6
    rw [a7 1 (by omega), show (2*((1:ℕ):ℝ) - j - 3) * t = -((j:ℝ) + 1) * t by push_cast; ring] at a3
    refine ⟨fun k hk => ?_, a3, a4, a6⟩
    have a8 := a2 (k+1) (Nat.lt_succ_of_le hk.1) (Nat.succ_le_succ hk.2)
    rwa [a7 (k+1) (by have := hk.2; omega), show (2*((k+1:ℕ):ℝ) - j - 3) * t = axisH t j k by unfold axisH; push_cast; ring] at a8
  have hRd : ∀ a b : ℤ, a ≠ b → Disjoint (R (a*t)) (R (b*t)) := fun a b hab => by
    refine Finset.disjoint_left.2 fun i hi hi' => disjoint_left.1 (rootsOver_disjoint (φ := φ) (w := w) hDτ ?_)
      ((hRm _ _).1 hi) ((hRm _ _).1 hi')
    rw [← sub_mul, abs_mul, abs_of_pos ht]
    have h3 : (1:ℝ) ≤ |(a:ℝ) - b| := by
      have := Int.one_le_abs (sub_ne_zero.2 hab)
      exact_mod_cast this
    nlinarith
  obtain ⟨g, hg, hgR⟩ := alloc_axis ht N R hRd
    (fun j hj k hk => (key j (Finset.mem_Icc.1 hj)).1 k (Finset.mem_Icc.1 hk)) fun j hj => (key j (Finset.mem_Icc.1 hj)).2.1
  refine ⟨fun j => (R (((j:ℝ) - 1) * t)).card - (R (((j:ℝ) + 1) * t)).card, fun j hj => ?_, fun j hj =>
    (key j (Finset.mem_Icc.1 (hT hj))).2.2.2, fun v => g ⟨⟨v.1, hT v.1.2⟩, v.2⟩, fun v v' e => ?_, fun v =>
      (hRm _ _).1 (hgR ⟨⟨v.1, hT v.1.2⟩, v.2⟩)⟩
  · rw [Finset.sum_singleton, hcard, hcard, show axisH t j j = ((j:ℝ) - 1) * t by unfold axisH; ring]
    exact Nat.sub_add_cancel (key j (Finset.mem_Icc.1 (hT hj))).2.2.1
  · obtain ⟨⟨j, hj⟩, v⟩ := v
    obtain ⟨⟨j', hj'⟩, v'⟩ := v'
    have h3 := hg e
    simp only [Sigma.mk.injEq, Subtype.mk.injEq] at h3
    obtain ⟨rfl, h3⟩ := h3
    obtain rfl := eq_of_heq h3
    rfl
end Local

/-! ### The coordinates of the centres -/

theorem coord_line : Coord (id : ℝ → ℝ) (id : ℝ → ℝ) where
  lipX := LipschitzWith.id
  lipZ := LipschitzWith.id
  zero := rfl
  opn a b := by rw [image_id]; exact isOpen_Ioo
  loc := ⟨1, one_pos, injOn_id _, fun ζ _ => ⟨ζ, le_rfl, rfl⟩⟩

theorem coord_circ : Coord (fun x : ℝ => (x : Circ)) (id : ℝ → ℝ) where
  lipX := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  lipZ := LipschitzWith.id
  zero := rfl
  opn a b := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  loc := ⟨1, one_pos, injOn_id _, fun ζ _ => ⟨ζ, le_rfl, rfl⟩⟩

/-! ### The strings over one interval -/

theorem mem_CRect_iff {x₁ x₂ τ : ℝ} {w : ℂ} : w ∈ CRect x₁ x₂ 0 τ ↔ w.re ∈ Icc (x₁ - τ) (x₂ + τ) ∧ |w.im| ≤ τ := by
  unfold CRect
  rw [Complex.mem_reProdIm, neg_zero, zero_sub, zero_add, abs_le]
  rfl

section Piece
variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {lam : Measure X}
  [SFinite lam] {φ : ℝ → X} {ρ : ℕ → X → ℝ} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ}
  {P : ∀ L, Measure (Ω L)} {w : ∀ L ω, Fin (n L ω) → Option (X × ℝ)}

/-- An event that contains an event of probability tending to one. -/
theorem likely_imp {A B : ∀ L, Ω L → Prop} (h : Tendsto (fun L => P L {ω | ¬ A L ω}) atTop (𝓝 0))
    (hAB : ∀ L ω, A L ω → B L ω) : Tendsto (fun L => P L {ω | ¬ B L ω}) atTop (𝓝 0) :=
  (show ∀ᶠ a : Σ L, Ω L in likely P, A a.1 a.2 from h).mono fun _ ha => hAB _ _ ha

/-- The list of the zeros on a smaller set. -/
theorem _root_.XXZ.AnnalsGibbs.TBA.Trunc.ZeroList.mono {κ : Type*} {T : Finset κ} {Ψ : κ → (Σ L, Ω L) → ℂ → ℂ} {U U' : Set ℂ}
    {k : (Σ L, Ω L) → ℕ} {p : ∀ a, Fin (k a) → ℂ} (h : ZeroList P T Ψ U p) (hU : U' ⊆ U) : ZeroList P T Ψ U' p :=
  ⟨h.1.mono fun _ ha j hj => ⟨(ha j hj).1.mono hU, fun w hw => (ha j hj).2 w (hU hw)⟩, h.2.1,
    h.2.2.mono fun _ ha u hu => ha u (hU hu)⟩

/-- One half-width that is small compared with all given ones. -/
theorem exists_width {τ₀ τ₁ τ₂ t : ℝ} (h0 : 0 < τ₀) (h1 : 0 < τ₁) (h2 : 0 < τ₂) (ht : 0 < t) :
    ∃ τ : ℝ, 0 < τ ∧ 2 * τ ≤ τ₀ ∧ 2 * τ ≤ τ₁ ∧ 2 * τ ≤ τ₂ ∧ 2 * τ < t := by
  have a1 := min_le_left (min τ₀ τ₁) (min τ₂ t)
  have a2 := min_le_right (min τ₀ τ₁) (min τ₂ t)
  have a3 := a1.trans (min_le_left _ _)
  have a4 := a1.trans (min_le_right _ _)
  have a5 := a2.trans (min_le_left _ _)
  have a6 := a2.trans (min_le_right _ _)
  have a7 : 0 < min (min τ₀ τ₁) (min τ₂ t) := lt_min (lt_min h0 h1) (lt_min h2 ht)
  exact ⟨min (min τ₀ τ₁) (min τ₂ t) / 3, by linarith, by linarith, by linarith, by linarith, by linarith⟩

variable {s c : ℂ → ℂ} {t : ℝ} {ε₁ : ℂ} {S₀ : Set ℝ} {Q : ∀ L, Ω L → ℂ → ℂ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {N : ℕ}
  {x₁ x₂ τ₀ : ℝ} {h : ℕ → ℝ} {κ' : (Σ L, Ω L) → Type*} [∀ a, Fintype (κ' a)] {p : ∀ a, κ' a → ℂ}

/-- |Ψ_j| = 1 + O(e^{-γL/2}) on the real axis near [x₁,x₂] for the rows j ≤ N (13b_precision.tex:45-58). -/
theorem mod_axis (e : Ends) (he : UnitTwist e) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c)
    (hη : (s (t * Complex.I)).re = 0) (hG : ∀ L ω, MidGeo s c t 0 ε₁ S₀ (Q L ω)) (hS₀ : ∀ x ∈ Icc (x₁ - τ₀) (x₂ + τ₀), x ∉ S₀)
    (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) {τ τ₁ τ₂ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (g1 : 2 * τ ≤ τ₀) (g2 : 2 * τ ≤ τ₁) (g3 : 2 * τ ≤ τ₂)
    (hhol : ∀ᶠ a : Σ L, Ω L in likely P, ∀ j ∈ Finset.Icc 1 N,
      DifferentiableOn ℂ (psiRow (e.h s c (t * Complex.I) a.1) (F a.1 a.2) t j) (Rect x₁ x₂ 0 τ₂))
    (hcon : Contours (likely P) (fun a => a.1) (fun a => h a.1) p (CRect x₁ x₂ 0 τ₁) γ fun a ε η₀ w =>
      ∀ j ∈ Icc 1 N, LocalO (e.h s c (t * Complex.I) a.1) (Q a.1 a.2) (F a.1 a.2) t j 1 ε η₀ (w + rowSh t j)) :
    ∀ᶠ a : Σ L, Ω L in likely P, ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ Icc (x₁ - τ) (x₂ + τ),
      |Real.log ‖psiRow (e.h s c (t * Complex.I) a.1) (F a.1 a.2) t j x‖| ≤ 3 * Real.exp (-(γ/2 * a.1)) := by
  refine (Filter.eventually_all_finset _).2 fun j hj => ?_
  refine modulus_contours (likely_fst P tendsto_id) (likely_fst P hh) (likely_fst P hh') hτ hγ
    (contours_sub hcon fun z hz => ?_) (hhol.mono fun a ha => (ha j hj).mono fun z hz => ?_)
    (Eventually.of_forall fun a ε z h0 h1 hz H H' => ?_)
  · obtain ⟨h2, h3⟩ := mem_CRect_iff.1 hz
    exact mem_CRect_iff.2 ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith⟩
  · exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩
  · exact refl_ordinary (hG a.1 a.2) hs hc hη e he a.1 (a := rowSh t j) (u := j) (v := 1) (by simp [rowSh])
      (by simp [rowSh]) h0 h1 (hS₀ _ ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩) (H j (Finset.mem_Icc.1 hj))
      (H' j (Finset.mem_Icc.1 hj))

/-- **The data near one interval [x₁,x₂] of centres for Δ ≥ 1** (13b_precision.tex:45-87, 205-292), in the form of the hypotheses
of `piece_of_contours` and `far_of_contours`, for the rows j ≤ N, with qL in place of L in the phases.  On the closed rectangle of
half-width τ about [x₁,x₂]: `con`, the common contours for the points p, with the premises G off the discs; `phase`, the bounds
b₀ and M of p_j'; `modulus`, |Ψ_j| = 1 + O(e^{-γL/2}) on the real axis; `loc`, the counts and the assignment for every compact set
whose frontier carries the premises G; `listed`, the points p are the translates of the roots and the zeros of the functions
1 + Ψ_j; `pts`, every root at a height of these rows is a point p. -/
structure DataA (t : ℝ) (P : ∀ L, Measure (Ω L)) (φ : ℝ → X) (w : ∀ L ω, Fin (n L ω) → Option (X × ℝ)) (x₁ x₂ : ℝ) (h : ℕ → ℝ)
    (q N : ℕ) (p : ∀ a, κ' a → ℂ) (G : (Σ L, Ω L) → ℝ → ℝ → ℂ → Prop) (Ψ : ℕ → (Σ L, Ω L) → ℂ → ℂ) (γ τ b₀ M : ℝ) : Prop where
  width : 0 < τ
  low : 0 < b₀
  rate : 0 < γ
  con : Contours (likely P) (fun a => a.1) (fun a => h a.1) p (CRect x₁ x₂ 0 τ) γ G
  phase : ∀ᶠ a : Σ L, Ω L in likely P, ∀ j ∈ Finset.Icc 1 N, PhaseOn (Rect x₁ x₂ 0 τ) 1 ((q * a.1 : ℕ) : ℝ) b₀ M (Ψ j a)
  modulus : ∀ᶠ a : Σ L, Ω L in likely P, ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ Icc (x₁ - τ) (x₂ + τ),
    |Real.log ‖Ψ j a x‖| ≤ 3 * Real.exp (-(γ/2 * a.1))
  loc : ∀ᶠ a : Σ L, Ω L in likely P, ∀ ε, 0 ≤ ε → ε ≤ 1/((N:ℝ) + 4) → ∀ D, IsCompact D → D ⊆ CRect x₁ x₂ 0 τ →
    (∀ z ∈ frontier D, G a ε (1/((N:ℝ) + 6)) z) → ∀ T ⊆ Finset.Icc 1 N, ∃ m, Loc φ id (fun j : ℕ => j) (axisH t) T
      (fun j => {((j:ℝ) + 1) * t}) (w a.1 a.2) (fun j => Ψ j a) D m
  listed : ∀ᶠ a : Σ L, Ω L in likely P, ∃ F, Listed φ id (w a.1 a.2) (fun σ : shifts t N => (σ:ℂ).im) (Finset.Icc 1 N)
    (fun j => Ψ j a) (CRect x₁ x₂ 0 τ) (p a) F
  pts : ∀ a : Σ L, Ω L, ∀ θ ∈ heights (fun j : ℕ => j) (axisH t) (Finset.Icc 1 N) (fun j : ℕ => {((j:ℝ) + 1) * t}), ∀ j,
    ∀ z ∈ CRect x₁ x₂ 0 τ, w a.1 a.2 j = some (φ z.re, z.im + θ) → ∃ k, p a k = z

/-- Every root over K at one of the heights of the rows j ≤ N is one of the points p₀, if the multiplicity of every u ∈ K among
these points is the number of the pairs of a translate and a root at the position of u. -/
theorem points_axis {m k : ℕ} {w : Fin m → Option (X × ℝ)} {p₀ : Fin k → ℂ} {K : Set ℂ}
    (hmul : ∀ u ∈ K, mul p₀ u = {x : shifts t N × Fin m | w x.2 = some (φ u.re, u.im + (x.1:ℂ).im)}.ncard) {θ : ℝ}
    (hθ : θ ∈ heights (fun j : ℕ => j) (axisH t) (Finset.Icc 1 N) fun j : ℕ => {((j:ℝ) + 1) * t}) (j : Fin m) {z : ℂ}
    (hz : z ∈ K) (hj : w j = some (φ z.re, z.im + θ)) : ∃ i, p₀ i = z := by
  classical
  obtain ⟨i, hi, v, hv, hθ'⟩ : ∃ i ∈ Finset.Icc 1 N, ∃ v ≤ i + 3, θ = (rowSh t i + sh t v).im := by
    obtain ⟨i, hi, h1⟩ := Finset.mem_biUnion.1 hθ
    rcases Finset.mem_union.1 h1 with h1 | h1
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h1
      exact ⟨i, hi, k+1, by have h3 : k ≤ i := (Finset.mem_Icc.1 hk).2; omega, by simp [axisH, rowSh, sh]; ring⟩
    · exact ⟨i, hi, i+2, by omega, by rw [Finset.mem_singleton.1 h1]; simp [rowSh, sh]; ring⟩
  have h2 := Finset.mem_Icc.1 hi
  by_contra! hne
  have h3 := (hmul z hz).symm.trans (mul_eq_zero.2 hne)
  rw [ncard_eq_zero] at h3
  exact eq_empty_iff_forall_notMem.1 h3 (⟨_, mem_shifts h2.1 h2.2 hv⟩, j) (by rw [mem_ofPred_eq, hj, hθ'])

theorem shifts_re {σ : ℂ} (h : σ ∈ shifts t N) : σ.re = 0 := by
  classical
  obtain ⟨j, -, h1⟩ := Finset.mem_biUnion.1 h
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h1
  simp [rowSh, sh]

/-- **The data near one interval of centres for Δ ≥ 1** (13b_precision.tex:45-87, 205-292).  The hypotheses are: the weights and
the Baxter polynomials Q of the roots (`hG`, `hF`), whose zeros are the positions of the roots (`hcnt`); the bounds of p_j' near
[x₁,x₂] for the rows j ≤ N (`hPh`); the common contours of these rows (`hcon`) for the zeros p₀ of the translates of Q (`hmul`)
and the zeros p' of the functions 1 + Ψ_j (`hlist`). -/
theorem data_axis (e : Ends) (he : UnitTwist e) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (ht : 0 < t) {η : ℂ}
    (hη : η = t * Complex.I) (hη' : (s η).re = 0) (hQ : ∀ L ω, Differentiable ℂ (Q L ω))
    (hG : ∀ L ω, MidGeo s c t 0 ε₁ S₀ (Q L ω)) (hF : ∀ L ω, HolExt (e.h s c η L) (Q L ω) t S₀ (F L ω))
    (hτ₀ : 0 < τ₀) (hS₀ : ∀ x ∈ Icc (x₁ - τ₀) (x₂ + τ₀), x ∉ S₀) (hh : Tendsto h atTop atTop)
    (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0))
    (hcnt : ∀ L ω D (b : ℂ) (l : ℕ), IsCompact D → D ⊆ CRect x₁ x₂ 0 τ₀ → b.re = 0 →
      (∀ z ∈ frontier D, Q L ω (z + b + sh t l) ≠ 0) →
        cntQ (Q L ω) t b D l = (rootsOver φ id (w L ω) D (b.im + (2*(l:ℝ) - 1) * t)).ncard)
    (hPh : ∀ j ∈ Finset.Icc 1 N, ∃ τ b₀ M : ℝ, 0 < τ ∧ 0 < b₀ ∧ ∀ᶠ a : Σ L, Ω L in likely P,
      PhaseOn (Rect x₁ x₂ 0 τ) 1 ((e.r * a.1 : ℕ) : ℝ) b₀ M (psiRow (e.h s c η a.1) (F a.1 a.2) t j))
    {τ₁ γ : ℝ} (hτ₁ : 0 < τ₁) (hγ : 0 < γ) {k k' : (Σ L, Ω L) → ℕ} {p₀ : ∀ a, Fin (k a) → ℂ} {p' : ∀ a, Fin (k' a) → ℂ}
    (hmul : ∀ a : Σ L, Ω L, ∀ u ∈ CRect x₁ x₂ 0 τ₀, mul (p₀ a) u =
      {x : shifts t N × Fin (n a.1 a.2) | w a.1 a.2 x.2 = some (φ u.re, u.im + (x.1:ℂ).im)}.ncard)
    (hlist : ZeroList P (Finset.Icc 1 N) (fun j a => psiRow (e.h s c η a.1) (F a.1 a.2) t j) (Rect x₁ x₂ 0 (2*τ₁)) p')
    (hcon : Contours (likely P) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) (CRect x₁ x₂ 0 τ₁) γ
      fun a ε η₀ w => ∀ j ∈ Icc 1 N, LocalO (e.h s c η a.1) (Q a.1 a.2) (F a.1 a.2) t j 1 ε η₀ (w + rowSh t j)) :
    ∃ τ b₀ M : ℝ, DataA t P φ w x₁ x₂ h e.r N (fun a => Sum.elim (p₀ a) (p' a))
      (fun a ε η₀ w => ∀ j ∈ Icc 1 N, LocalO (e.h s c η a.1) (Q a.1 a.2) (F a.1 a.2) t j 1 ε η₀ (w + rowSh t j))
      (fun j a => psiRow (e.h s c η a.1) (F a.1 a.2) t j) γ τ b₀ M := by
  subst hη
  obtain ⟨τ₂, b₀, M, hτ₂, -, hb, hPh⟩ := phaseOn_unif P (Finset.Icc 1 N) hPh one_pos
  obtain ⟨τ, hτ, g1, g2, g3, g4⟩ := exists_width hτ₀ hτ₁ hτ₂ ht
  have sub1 : ∀ {τ' : ℝ}, 2 * τ ≤ τ' → CRect x₁ x₂ 0 τ ⊆ CRect x₁ x₂ 0 τ' := fun h1 z hz => by
    obtain ⟨h2, h3⟩ := mem_CRect_iff.1 hz
    exact mem_CRect_iff.2 ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith⟩
  have sub3 : CRect x₁ x₂ 0 τ ⊆ Rect x₁ x₂ 0 τ₂ := CRect_sub (by linarith)
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨τ, b₀, M, hτ, hb, hγ, contours_sub hcon (sub1 g2),
    hPh.mono fun a ha j hj => (ha j hj).mono (Rect_mono (by linarith)) le_rfl le_rfl,
    mod_axis e he hs hc hη' hG hS₀ hh hh' hτ hγ g1 g2 g3 (hPh.mono fun a ha j hj => (ha j hj).hol) hcon, ?_, ?_,
    fun a θ hθ j z hz hj => (points_axis (hmul a) hθ j (sub1 g1 hz) hj).elim fun i hi => ⟨.inl i, hi⟩⟩
  · filter_upwards [hPh] with a ha ε h0 h1 D hDc hDs hDf T hT
    have h3 : ∀ z ∈ D, z.re ∈ Icc (x₁ - τ) (x₂ + τ) ∧ |z.im| ≤ τ := fun z hz => mem_CRect_iff.1 (hDs hz)
    refine loc_axis (Good.of_holExt e hs hc hη' (hG a.1 a.2).closed (hG a.1 a.2).reg (hQ _ _) (hG a.1 a.2).zeros (hF a.1 a.2))
      ht hT hDc (fun z hz j => ?_) g4 (fun z hz => (h3 z hz).2) (fun b l hb => hcnt _ _ D b l hDc (hDs.trans (sub1 g1)) hb) h0
      (by positivity) ?_ ?_ hDf fun j hj =>
        ((ha j (Finset.mem_Icc.2 hj)).hol.analyticOnNhd (Rect_open _ _ _ _)).mono (hDs.trans sub3)
    · change (z + rowSh t j).re ∉ S₀
      rw [rowSh_re]
      exact hS₀ _ ⟨by linarith [(h3 z hz).1.1], by linarith [(h3 z hz).1.2]⟩
    · calc ((N:ℝ) + 3) * ε ≤ (N + 3) * (1/((N:ℝ) + 4)) := by gcongr
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    · rw [mul_one_div, div_lt_one (by positivity)]; linarith
  · filter_upwards [hPh, hlist.2.2] with a ha h1
    exact exists_listed (fun u hu => hmul a u (sub1 g1 hu)) (fun u hu => h1 u (CRect_sub (by linarith) hu)) fun j hj u hu =>
      (phase_simple (Rect_open _ _ _ _) hb (ha j hj) sub3).2 u hu

/-- **Strings over one interval of centres for the infinite table of Δ ≥ 1** (13b_precision.tex:205-327) from the data `DataA`. -/
theorem piece_axis (hC : Coord φ (id : ℝ → ℝ)) (ht : 0 < t) {q : ℕ} (hq : 0 < q)
    (hR : RootsTo P (fun L => q * L) w (strP lam (fun j : ℕ => j) (axisH t) ρ)) (hD : Dn lam (fun j : ℕ => j) ρ)
    {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 N) (h12 : x₁ ≤ x₂) (hφ : InjOn φ (Ioo x₁ x₂))
    (hJ0 : lam (frontier (φ '' Ioo x₁ x₂)) = 0) (hh : Tendsto h atTop atTop) {G : (Σ L, Ω L) → ℝ → ℝ → ℂ → Prop}
    {Ψ : ℕ → (Σ L, Ω L) → ℂ → ℂ} {γ τ b₀ M : ℝ} (H : DataA t P φ w x₁ x₂ h q N p G Ψ γ τ b₀ M) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => P L {ω | ¬ ∃ S : Strings (fun j : ℕ => j) X (n L ω),
      OnPiece lam (fun j : ℕ => j) (axisH t) ρ T (φ '' Ioo x₁ x₂) (q * L) (w L ω) (Real.exp (-h L)) δ S ∧
        (∀ i, ∃ x ∈ Ioo x₁ x₂, S.c i = φ x ∧ Pos (Ψ (S.t i) ⟨L, ω⟩) x) ∧ Sep S}) atTop (𝓝 0) := by
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  refine piece_of_contours (E := fun j : ℕ => {((j:ℝ) + 1) * t}) (Ψ := Ψ)
    hC hq hR hD (fun i hi => (Finset.mem_Icc.1 (hT hi)).1) (fun i hi i' => ?_) h12 hφ hJ0 hh H.width H.rate H.con
    (σ := fun _ => 1) (fun _ => one_mul 1) H.low (H.phase.mono fun a ha j hj => ha j (hT hj))
    (H.modulus.mono fun a ha j hj x hx => ha j (hT hj) x (Ioo_subset_Icc_self hx)) (ε₀ := 1/((N:ℝ) + 4)) (η₀ := 1/((N:ℝ) + 6))
    (by positivity) (by positivity) (H.loc.mono fun a ha ε h0 h1 D hDc hDs hDf => ha ε h0 h1 D hDc hDs hDf T hT)
    (Eventually.of_forall fun a θ hθ => H.pts a θ ?_) hδ
  · have h1 := mult_axis ht i' (Finset.mem_Icc.1 (hT hi)).1
    rw [Finset.sum_singleton, show axisH t i i = ((i:ℝ) - 1) * t by unfold axisH; ring, h1]
    split_ifs <;> rfl
  · classical
    exact Finset.biUnion_subset_biUnion_of_subset_left _ hT hθ
end Piece

#print axioms loc_axis
#print axioms data_axis
#print axioms piece_axis

end XXZ.AnnalsGibbs.TBA.Bridge.Six
