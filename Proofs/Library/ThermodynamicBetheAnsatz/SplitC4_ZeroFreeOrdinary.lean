import AnnalsGibbs.ClaudeTBASplitC2
import AnnalsGibbs.ClaudeTBASplitC3

/-!
The products F_ij of (6.1) have no zeros near a compact interval off the excluded lines, with probability tending to one, by
Proposition 3.2.

If |p_D(ζ) - 1| < 1 then neither F_{0D} nor F_{1,D+1} vanishes at w = ζ + iφ_D - Dη.  The translation by 2iη and, in the easy
plane, by 2πi carries this to all arcs (i,i+D), (i+1,i+D+1).  An arc of length one is an edge factor, which has no zeros off the
excluded lines.  For Δ ≥ 1 the arcs of Ψ_U with u = j+1, v = 1 have the lengths j+1, j+3, 1, 1.  In the easy plane the lengths
u_r, v_r are the dimension of an earlier row or 1, by induction over the table.

`zeroFree_axis`, `zeroFree_ordinary` and `zeroFree_terminal` give the condition `ZeroFree` of (6.1) with probability tending to
one.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Inv
open Axis Lim Seg Plane InnerProductSpace Smooth Har Ang

section General
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)]

/-- The probability that F_ij or F_{i+1,j+1} vanishes at some point of K tends to zero. -/
def NoZero (P : ∀ L, Measure (Ω L)) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) (i j : ℕ) (K : Set ℂ) : Prop :=
  Tendsto (fun L => P L {ω | ∃ w ∈ K, F L ω i j w = 0 ∨ F L ω (i+1) (j+1) w = 0}) atTop (𝓝 0)

variable {P : ∀ L, Measure (Ω L)} {s c : ℂ → ℂ} {t φ T : ℝ} {ε : ℂ} {E : Set ℝ} {Q : ∀ L, Ω L → ℂ → ℂ}
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}

/-- (P1) at the dimension D excludes zeros of F_{i,i+D} and F_{i+1,i+D+1} on every compact set of points w off the excluded lines
with |Im(w + 2iη) - (φ - Dt)| < T. -/
theorem noZero_of_est (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (e : Ends)
    (hQ : ∀ L ω, MidGeo s c t φ ε E (Q L ω)) (hF : ∀ L ω, HolExt (e.h s c (t * Complex.I) L) (Q L ω) t E (F L ω)) {D : ℕ}
    (hD : 0 < D)
    (hP1 : EstP P t φ T E (fun L => e.h s c (t * Complex.I) L) F D) (i : ℕ) {K : Set ℂ} (hK : IsCompact K)
    (hKT : ∀ w ∈ K, w.re ∉ E ∧ |w.im + 2*i*t - (φ - D*t)| < T) : NoZero P F i (i+D) K := by
  have hη : conj ((t : ℂ) * Complex.I) = -(t * Complex.I) := by rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  let g : ℂ → ℂ := fun w => w + ((2*i*t - (φ - D*t) : ℝ) : ℂ) * Complex.I
  have gre : ∀ w, (g w).re = w.re := fun w => by simp [g]
  have gim : ∀ w, (g w).im = w.im + 2*i*t - (φ - D*t) := fun w => by simp [g]; ring
  have gsh : ∀ w, shiftD t φ D (g w) = w + 2*i*(t * Complex.I) := fun w => by unfold shiftD g; push_cast; ring
  have h1 := hP1 (g '' K) (hK.image (by unfold g; fun_prop)) (by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨by rw [gim]; exact (hKT w hw).2, by rw [gre]; exact (hKT w hw).1⟩) (1/2) one_half_pos
  refine prob_mono h1 (Eventually.of_forall fun L ω hω => ?_)
  obtain ⟨w, hw, h2⟩ := hω
  have G := hQ L ω
  have hwE := (hKT w hw).1
  have k0 := (fac_good e hs hc (G.sym.s_im hη) (U := {w | w.re ∉ E}) (fun w hw => G.reg w hw) i).1 w hwE
  refine ⟨g w, mem_image_of_mem _ hw, ?_⟩
  have h3 : F L ω 0 D (shiftD t φ D (g w)) = 0 ∨ F L ω 1 (D+1) (shiftD t φ D (g w)) = 0 := by
    rw [gsh]
    rcases h2 with h2 | h2
    · have h4 := (hF L ω).shift G hs hc e L i (show 0 < D by omega) hwE
      rw [zero_add, add_comm D i, h2] at h4
      exact .inl ((mul_eq_zero.1 h4.symm).resolve_left k0)
    · have h4 := (hF L ω).shift G hs hc e L i (show 1 < D + 1 by omega) hwE
      rw [add_comm 1 i, show D + 1 + i = i + D + 1 by omega, h2] at h4
      exact .inr ((mul_eq_zero.1 h4.symm).resolve_left k0)
  have h5 : quot (fun w => e.h s c (t * Complex.I) L 0 w * e.h s c (t * Complex.I) L D w) (F L ω 0 D) (F L ω 1 (D+1))
      (shiftD t φ D (g w)) = 0 := by
    unfold quot
    rcases h3 with h3 | h3 <;> rw [h3] <;> simp
  beta_reduce
  rw [h5, zero_sub, norm_neg, norm_one]
  norm_num

/-- F_{i,i+1} is the edge factor h_i, and it has no zeros off the excluded lines. -/
theorem HolExt.edge_ne {Q : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} (G : MidGeo s c t φ ε E Q) (hs : Differentiable ℂ s)
    (hc : Differentiable ℂ c) (e : Ends) (L : ℕ) (hF : HolExt (e.h s c (t * Complex.I) L) Q t E F) (i : ℕ) {w : ℂ}
    (hw : w.re ∉ E) : F i (i+1) w ≠ 0 := by
  have hη : conj ((t : ℂ) * Complex.I) = -(t * Complex.I) := by rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have c1 := c₀_good e hs hc (G.sym.s_im hη) (U := {w | w.re ∉ E}) (fun w hw => G.reg w hw) i
  have d1 : Differentiable ℂ fun w : ℂ => s (w/2 + i * (t * Complex.I)) :=
    hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + i * (t * Complex.I))
  have h1 : F i (i+1) w = e.c₀ s c (t * Complex.I) i w * s (w/2 + i * (t * Complex.I)) ^ (e.r * L) := by
    refine eq_off_countable (f := F i (i+1))
      (g := fun w => e.c₀ s c (t * Complex.I) i w * s (w/2 + i * (t * Complex.I)) ^ (e.r * L)) (open_off G.closed)
      (hF.hol _ _ (by omega)).continuousOn
      (c1.2.continuousOn.mul (d1.continuous.pow _).continuousOn) (countable_verts G.zeros t) (fun v hv hZ => ?_) hw
    have h2 : ∀ l : ℕ, Q (v + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0 := not_not.1 hZ
    rw [hF.eq _ _ (by omega) v hv h2, ← e.h_eq]
    exact Fu_succ h2 i
  rw [h1]
  exact mul_ne_zero (c1.1 w hw) (pow_ne_zero _ ((G.reg w hw).s_ne i))

/-- For the functions F_ij given by the sums (2.8), the condition `ZeroFree` is the absence of zeros. -/
theorem zeroFree_of_ne {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} (hF : HolExt h Q t E F) {S : Finset (ℕ × ℕ)}
    (hS : ∀ a ∈ S, a.1 < a.2) {U : Set ℂ} (hU : ∀ w ∈ U, w.re ∉ E) (h0 : ∀ a ∈ S, ∀ w ∈ U, F a.1 a.2 w ≠ 0) :
    ZeroFree h Q t S U F :=
  fun a ha => ⟨(hF.hol _ _ (hS a ha)).mono hU, fun w hw => ⟨h0 a ha w hw, hF.eq _ _ (hS a ha) w (hU w hw)⟩⟩

/-- The closed rectangle x₁-τ ≤ Re w ≤ x₂+τ, |Im w + h| ≤ τ. -/
def CRect (x₁ x₂ h τ : ℝ) : Set ℂ := Icc (x₁ - τ) (x₂ + τ) ×ℂ Icc (-h - τ) (-h + τ)

theorem CRect_compact (x₁ x₂ h τ : ℝ) : IsCompact (CRect x₁ x₂ h τ) := isCompact_Icc.reProdIm isCompact_Icc

theorem mem_CRect {x₁ x₂ h τ : ℝ} {w : ℂ} (hw : w ∈ CRect x₁ x₂ h τ) : w.re ∈ Icc (x₁ - τ) (x₂ + τ) ∧ |w.im + h| ≤ τ := by
  have h1 := Complex.mem_reProdIm.1 hw
  exact ⟨h1.1, abs_le.2 ⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩⟩

theorem Rect_sub (x₁ x₂ h τ : ℝ) : Rect x₁ x₂ h τ ⊆ CRect x₁ x₂ h τ := fun w hw =>
  Complex.mem_reProdIm.2 ⟨Ioo_subset_Icc_self hw.1, by linarith [(abs_lt.1 hw.2).1], by linarith [(abs_lt.1 hw.2).2]⟩

/-- A compact interval in an open set has a neighbourhood [x₁-τ, x₂+τ] in this set, with τ as small as one likes. -/
theorem exists_margin {U : Set ℝ} (hU : IsOpen U) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (h : Icc x₁ x₂ ⊆ U) {b : ℝ} (hb : 0 < b) :
    ∃ τ : ℝ, 0 < τ ∧ τ < b ∧ Icc (x₁ - τ) (x₂ + τ) ⊆ U := by
  obtain ⟨δ, h1, h2⟩ := isCompact_Icc.exists_cthickening_subset_open hU h
  refine ⟨min δ (b/2), lt_min h1 (half_pos hb), (min_le_right _ _).trans_lt (half_lt_self hb), fun x hx' => h2 ?_⟩
  have h3 := min_le_left δ (b/2)
  refine mem_cthickening_of_dist_le x (max x₁ (min x x₂)) δ _ ⟨le_max_left _ _, max_le hx (min_le_right _ _)⟩ ?_
  rw [Real.dist_eq, abs_le]
  obtain ⟨h4, h5⟩ := hx'
  rcases le_total x x₁ with h6 | h6
  · rw [min_eq_left (h6.trans hx), max_eq_left h6]
    constructor <;> linarith
  · rcases le_total x x₂ with h7 | h7
    · rw [min_eq_left h7, max_eq_right h6]
      constructor <;> linarith
    · rw [min_eq_right h7, max_eq_right hx]
      constructor <;> linarith

/-! ### Δ ≥ 1 -/

/-- **The zero-free condition of (6.1) for Δ ≥ 1, from (P1).**  Let [x₁-τ, x₂+τ] contain no excluded point and τ < t.  If (P1)
holds for every D ≥ 2 on the strip |y| < t, then with probability tending to one the products F_ij of Ψ_U, u = j+1, v = 1, are
holomorphic and have no zeros on the rectangle of half-width τ about [x₁,x₂] - i(j+3)t. -/
theorem zeroFree_axis (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (e : Ends)
    (hQ : ∀ L ω, MidGeo s c t 0 ε E (Q L ω)) (hF : ∀ L ω, HolExt (e.h s c (t * Complex.I) L) (Q L ω) t E (F L ω))
    (hP1 : ∀ D : ℕ, 2 ≤ D → EstP P t 0 t E (fun L => e.h s c (t * Complex.I) L) F D) (j : ℕ) {x₁ x₂ τ : ℝ} (hτ : τ < t)
    (hx : ∀ x ∈ Icc (x₁ - τ) (x₂ + τ), x ∉ E) :
    Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h s c (t * Complex.I) L) (Q L ω) t (arcsO (j+1) 1) (Rect x₁ x₂ ((j+3:ℕ)*t) τ)
      (F L ω)}) atTop (𝓝 0) := by
  set K := CRect x₁ x₂ ((j+3:ℕ)*t) τ with hKdef
  have hK : IsCompact K := CRect_compact _ _ _ _
  have k1 : ∀ w ∈ K, w.re ∉ E := fun w hw => hx _ (mem_CRect hw).1
  have k2 : ∀ w ∈ K, |w.im + (j+3:ℕ)*t| < t := fun w hw => (mem_CRect hw).2.trans_lt hτ
  have a1 : 1 ≤ j → NoZero P F 1 (1+(j+1)) K := fun h1 =>
    noZero_of_est hs hc e hQ hF (by omega) (hP1 (j+1) (by omega)) 1 hK fun w hw => ⟨k1 w hw, by
      have := k2 w hw
      push_cast at this ⊢
      rwa [show w.im + 2*1*t - (0 - ((j:ℝ)+1)*t) = w.im + ((j:ℝ)+3)*t by ring]⟩
  have a2 : NoZero P F 0 (0+(j+3)) K :=
    noZero_of_est hs hc e hQ hF (by omega) (hP1 (j+3) (by omega)) 0 hK fun w hw => ⟨k1 w hw, by
      have := k2 w hw
      push_cast at this ⊢
      rwa [show w.im + 2*0*t - (0 - ((j:ℝ)+3)*t) = w.im + ((j:ℝ)+3)*t by ring]⟩
  have a3 : Tendsto (fun L => P L {ω | 1 ≤ j ∧ ∃ w ∈ K, F L ω 1 (1+(j+1)) w = 0 ∨ F L ω (1+1) (1+(j+1)+1) w = 0}) atTop
      (𝓝 0) := by
    rcases Nat.lt_or_ge 0 j with h1 | h1
    · refine prob_mono (a1 h1) (Eventually.of_forall fun L ω hω => hω.2)
    · refine tendsto_const_nhds.congr fun L => ?_
      rw [show {ω | 1 ≤ j ∧ ∃ w ∈ K, F L ω 1 (1+(j+1)) w = 0 ∨ F L ω (1+1) (1+(j+1)+1) w = 0} = ∅ from
        eq_empty_of_forall_notMem fun ω hω => absurd hω.1 (by omega), measure_empty]
  refine prob_union a3 a2 (Eventually.of_forall fun L ω hω => ?_)
  by_contra h1
  rw [mem_union, not_or] at h1
  obtain ⟨h1, h2⟩ := h1
  refine hω (zeroFree_of_ne (hF L ω) (fun a ha => ?_) (fun w hw => k1 w (Rect_sub _ _ _ _ hw)) fun a ha w hw => ?_)
  · simp only [arcsO, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp
  · have hwK := Rect_sub _ _ _ _ hw
    have edge := fun i => (hF L ω).edge_ne (hQ L ω) hs hc e L i (k1 w hwK)
    simp only [arcsO, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · rcases Nat.lt_or_ge 0 j with h3 | h3
      · intro h4
        refine h1 ⟨h3, w, hwK, .inl ?_⟩
        rw [← h4]
        congr 1; omega
      · obtain rfl : j = 0 := by omega
        exact edge 1
    · intro h4
      refine h2 ⟨w, hwK, .inl ?_⟩
      rw [← h4]
      congr 1; omega
    · exact edge (j+3)
    · exact edge 0

end General

/-! ### Δ < 1 -/

section Plane
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {α : ℝ} {Λ : ℕ∞} {n : ∀ L, Ω L → ℕ}
  {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}

/-- |F_ij(w + 2πim)| = |F_ij(w)| for Re w ≠ 0 and every integer m. -/
theorem HolExt.norm_zper (e : Ends) (L : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) {0} F) {i j : ℕ} (hij : i < j) (m : ℤ)
    {w : ℂ} (hw : w.re ≠ 0) : ‖F i j (w + m * ((2 * π : ℝ) * Complex.I))‖ = ‖F i j w‖ := by
  have hre : ∀ w : ℂ, (w + m * ((2 * π : ℝ) * Complex.I)).re = w.re := fun w => by simp
  have hZ := countable_verts (Qplane_zeros r) (π*α)
  have h1 := (hF.hol i j hij).continuousOn
  have h2 : ContinuousOn (fun w => F i j (w + m * ((2 * π : ℝ) * Complex.I))) {w | w.re ∉ ({0} : Set ℝ)} :=
    ContinuousOn.comp (f := fun w : ℂ => w + m * ((2 * π : ℝ) * Complex.I)) h1
      (by fun_prop : Continuous fun w : ℂ => w + m * ((2 * π : ℝ) * Complex.I)).continuousOn fun w hw => by
        change (w + m * ((2 * π : ℝ) * Complex.I)).re ∉ _
        rw [hre]; exact hw
  have key := eq_off_countable (f := fun w => ((‖F i j (w + m * ((2 * π : ℝ) * Complex.I))‖ : ℝ) : ℂ))
    (g := fun w => ((‖F i j w‖ : ℝ) : ℂ)) (open_off isClosed_singleton) (Complex.continuous_ofReal.comp_continuousOn h2.norm)
    (Complex.continuous_ofReal.comp_continuousOn h1.norm)
    (hZ.union (hZ.preimage (add_left_injective ((m:ℂ) * ((2 * π : ℝ) * Complex.I))))) (fun v hv hZ' => ?_) (w := w) hw
  · exact Complex.ofReal_injective key
  · rw [mem_union, not_or] at hZ'
    have h3 : ∀ l : ℕ, Qplane r (v + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I) ≠ 0 := not_not.1 hZ'.1
    have h4 : ∀ l : ℕ, Qplane r (v + m * ((2 * π : ℝ) * Complex.I) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I) ≠ 0 :=
      not_not.1 hZ'.2
    beta_reduce
    rw [hF.eq i j hij v hv h3, hF.eq i j hij _ (by rw [hre]; exact hv) h4,
      fused_zper (Edge.edgeP e (π*α) L) (Qplane_per r) i j v m]

/-- No zeros at the segments of length m whose left edge has the offset y + δ, |y| < T: for every i, every integer k and every
compact set K of points w with Re w ≠ 0 and |Im w - π + 2iπα - δ - 2πk| < T, the probability that F_{i,i+m} or F_{i+1,i+m+1}
vanishes somewhere on K tends to zero. -/
def NoZeroT (P : ∀ L, Measure (Ω L)) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) (α : ℝ) (m : ℕ) (δ T : ℝ) : Prop :=
  ∀ (i : ℕ) (k : ℤ) (K : Set ℂ), IsCompact K → (∀ w ∈ K, w.re ≠ 0 ∧ |w.im - π + 2*i*(π*α) - δ - k*(2*π)| < T) →
    NoZero P F i (i+m) K

theorem NoZeroT.mono {m : ℕ} {δ T T' : ℝ} (h : NoZeroT P F α m δ T) (hT : T' ≤ T) : NoZeroT P F α m δ T' :=
  fun i k K hK hw => h i k K hK fun w hw' => ⟨(hw w hw').1, (hw w hw').2.trans_le hT⟩

variable (e : Ends) (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
include hr hF

/-- The segments of length one are edge factors. -/
theorem noZeroT_one (δ T : ℝ) : NoZeroT P F α 1 δ T := fun i k K hK hw => by
  refine tendsto_const_nhds.congr fun L => ?_
  rw [eq_comm, show {ω | ∃ w ∈ K, F L ω i (i+1) w = 0 ∨ F L ω (i+1) (i+1+1) w = 0} = ∅ from
    eq_empty_of_forall_notMem ?_, measure_empty]
  rintro ω ⟨w, h1, h2⟩
  have h3 := fun i => (hF L ω).edge_ne (geo_plane (π*α) 0 (hr L ω)) Complex.differentiable_sinh Complex.differentiable_cosh e L i
    (w := w) (hw w h1).1
  exact h2.elim (h3 i) (h3 (i+1))

/-- The length D_j, by (P1) for the row j. -/
theorem noZeroT_D (hL : IsLen α Λ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ)
    (hP1 : EstP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j)) :
    NoZeroT P F α (dimR α j) ((row α j).σ * π * (row α j).d) (π * (row α j).c) := fun i k K hK hw => by
  obtain ⟨m, hm⟩ := phD_int α j
  have hD : 0 < dimR α j := Nat.add_pos_left (u_pos α j h1) _
  have hG : ∀ L ω, MidGeo Complex.sinh Complex.cosh (π*α) (Ang.phD α j) ((-1)^m) {0} (Qplane (r L ω)) := fun L ω => by
    rw [hm]; exact geo_plane (π*α) m (hr L ω)
  have h3 : ((dimR α j : ℕ) : ℝ) * (π * α) = π * (1 - (row α j).σ * (row α j).d) - m * π := by
    rw [← hm]; unfold Ang.phD dimR; push_cast; ring
  let g : ℂ → ℂ := fun w => w + ((m - 1 - k : ℤ) : ℂ) * ((2 * π : ℝ) * Complex.I)
  have gre : ∀ w, (g w).re = w.re := fun w => by simp [g]
  have gim : ∀ w, (g w).im = w.im + (m - 1 - k) * (2*π) := fun w => by simp [g]
  have h4 := noZero_of_est (K := g '' K) Complex.differentiable_sinh Complex.differentiable_cosh e hG hF hD hP1 i
    (hK.image (by unfold g; fun_prop)) (by
      rintro _ ⟨w, hw', rfl⟩
      refine ⟨by rw [gre]; exact (hw w hw').1, ?_⟩
      have h5 := (hw w hw').2
      rw [gim, h3, hm]
      rwa [show w.im + (m - 1 - k) * (2*π) + 2*i*(π*α) - (m * π - (π * (1 - (row α j).σ * (row α j).d) - m * π)) =
        w.im - π + 2*i*(π*α) - (row α j).σ * π * (row α j).d - k*(2*π) by ring])
  refine prob_mono h4 (Eventually.of_forall fun L ω hω => ?_)
  obtain ⟨w, h5, h6⟩ := hω
  have h7 := fun (a b : ℕ) (hab : a < b) => (hF L ω).norm_zper e L (r L ω) hab (m - 1 - k) (w := w) (hw w h5).1
  refine ⟨g w, mem_image_of_mem _ h5, h6.imp (fun h8 => ?_) fun h8 => ?_⟩
  · have h9 := h7 i (i + dimR α j) (by omega)
    rw [h8, norm_zero] at h9
    exact norm_eq_zero.1 h9
  · have h9 := h7 (i+1) (i + dimR α j + 1) (by omega)
    rw [h8, norm_zero] at h9
    exact norm_eq_zero.1 h9

/-- The lengths u_j and v_j: they are 1 or the dimension of an earlier row. -/
theorem noZeroT_row (hL : IsLen α Λ)
    (hP1 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → EstP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j)) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ) :
    NoZeroT P F α (row α j).u ((row α j).σ * π * (row α j).A) (π * (row α j).c) ∧
    NoZeroT P F α (row α j).v (-((row α j).σ * π * (row α j).c)) (π * (row α j).A) := by
  induction j, h1 using Nat.le_induction with
  | base => exact ⟨noZeroT_one e hr hF _ _, noZeroT_one e hr hF _ _⟩
  | succ j h1 ih =>
    have h3 := (lt_of_succ h2).le
    obtain ⟨tU, tV⟩ := ih h3
    have tD : NoZeroT P F α ((row α j).u + (row α j).v) ((row α j).σ * π * (row α j).d) (π * (row α j).c) :=
      noZeroT_D e hr hF hL h1 h3 (hP1 j h1 h3)
    have hc := hL.c_pos h1 h3
    have hdA : π * (row α j).d ≤ π * (row α j).A :=
      mul_le_mul_of_nonneg_left (by unfold Step.d; linarith) Real.pi_pos.le
    by_cases hs : (row α j).d < (row α j).c
    · obtain ⟨⟨e1, e2, e3, e4, e5⟩, -⟩ := nxt_sw (H := fun _ _ => 0) (V := fun _ => 0) h1 hs
      rw [e1, e2, e3, e4, e5, show -(row α j).σ * π * (row α j).c = -((row α j).σ * π * (row α j).c) by ring,
        show -(-(row α j).σ * π * (row α j).d) = (row α j).σ * π * (row α j).d by ring]
      exact ⟨tV.mono hdA, tD⟩
    · obtain ⟨⟨e1, e2, e3, e4, e5⟩, -⟩ := nxt_not (H := fun _ _ => 0) (V := fun _ => 0) h1 hs
      rw [e1, e2, e3, e4, e5]
      exact ⟨tD, tV.mono hdA⟩

/-- **The zero-free condition of (6.1) for an ordinary row, from (P1).**  Let 0 ∉ [x₁-τ, x₂+τ], τ < πc_R and τ < πc_{R+1}.  If
(P1) holds for the lengths D_j of all rows, then with probability tending to one the four products F_ij of Ψ_U are holomorphic and
have no zeros on the rectangle of half-width τ about [x₁,x₂]. -/
theorem zeroFree_ordinary (hL : IsLen α Λ)
    (hP1 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → EstP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j)) {R : ℕ} (h1 : 1 ≤ R)
    (h2 : ((R+1:ℕ):ℕ∞) ≤ Λ) {x₁ x₂ τ : ℝ} (hτ : τ < π * (row α R).c) (hτ' : τ < π * (row α (R+1)).c)
    (hx : ∀ x ∈ Icc (x₁ - τ) (x₂ + τ), x ≠ 0) :
    Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      (arcsO (row α R).u (row α R).v) (Rect x₁ x₂ (hgtO α R) τ) (F L ω)}) atTop (𝓝 0) := by
  have h3 := (lt_of_succ h2).le
  obtain ⟨tU, tV⟩ := noZeroT_row e hr hF hL hP1 h1 h3
  have tD := noZeroT_D e hr hF hL (show 1 ≤ R+1 by omega) h2 (hP1 (R+1) (by omega) h2)
  obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := phase_int α R
  obtain ⟨hc, hd, hA, -⟩ := row_data hL h1 h3
  obtain ⟨n1, n2⟩ := next_D α h1
  have hv : 1 ≤ (row α R).v := ((hL.adm h1 h3).inv R le_rfl).v_pos
  have hu : 1 ≤ (row α R).u := u_pos α R h1
  have hπ := Real.pi_pos
  have hdd : (row α R).d = (row α R).A - (row α R).c := rfl
  have bd : |(row α R).σ * π * (row α R).d| = π * (row α R).d := by rw [mul_assoc, sg_abs', abs_of_nonneg (by positivity)]
  have dD : dimR α (R+1) = (row α R).u + 2 * (row α R).v := n1
  rw [dD, n2] at tD
  set K := CRect x₁ x₂ (hgtO α R) τ with hKdef
  have hK : IsCompact K := CRect_compact _ _ _ _
  have k1 : ∀ w ∈ K, w.re ≠ 0 := fun w hw => hx _ (mem_CRect hw).1
  have k2 : ∀ w ∈ K, |w.im + hgtO α R| ≤ τ := fun w hw => (mem_CRect hw).2
  have eh : hgtO α R = π * (1 - (row α R).σ * (row α R).A) + 2 * (row α R).v * (π*α) := rfl
  have a1 := tU (row α R).v (-1) K hK fun w hw => ⟨k1 w hw, by
    refine lt_of_eq_of_lt ?_ ((k2 w hw).trans_lt hτ)
    rw [eh]; congr 1; push_cast; ring⟩
  have a2 := tD 0 (-(1+k)) K hK fun w hw => ⟨k1 w hw, by
    refine lt_of_eq_of_lt ?_ ((k2 w hw).trans_lt hτ')
    rw [eh, hdd]; congr 1; push_cast; linear_combination (-(2 * π)) * hk⟩
  have a3 := tV ((row α R).u + (row α R).v) (m-1) K hK fun w hw => ⟨k1 w hw, by
    have h4 : |w.im + hgtO α R - (row α R).σ * π * (row α R).d| < π * (row α R).A := by
      refine (abs_sub _ _).trans_lt ?_
      rw [bd, hA, mul_add]; linarith [k2 w hw]
    refine lt_of_eq_of_lt ?_ h4
    rw [eh, hdd]; congr 1; push_cast; linear_combination (2 * π) * hm⟩
  have a4 := tV 0 (-(1+k)) K hK fun w hw => ⟨k1 w hw, by
    have h4 : |w.im + hgtO α R + (row α R).σ * π * (row α R).d| < π * (row α R).A := by
      refine (abs_add_le _ _).trans_lt ?_
      rw [bd, hA, mul_add]; linarith [k2 w hw]
    refine lt_of_eq_of_lt ?_ h4
    rw [eh, hdd]; congr 1; push_cast; linear_combination (-(2 * π)) * hk⟩
  have a12 := prob_union a1 a2 (Eventually.of_forall fun L => subset_rfl)
  have a34 := prob_union a3 a4 (Eventually.of_forall fun L => subset_rfl)
  refine prob_union a12 a34 (Eventually.of_forall fun L ω hω => ?_)
  by_contra h4
  rw [mem_union, not_or, mem_union, not_or, mem_union, not_or] at h4
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h4
  refine hω (zeroFree_of_ne (hF L ω) (fun a ha => ?_) (fun w hw => k1 w (Rect_sub _ _ _ _ hw)) fun a ha w hw h5 => ?_)
  · simp only [arcsO, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · have hwK := Rect_sub _ _ _ _ hw
    simp only [arcsO, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact b1 ⟨w, hwK, .inl (by rw [add_comm (row α R).v]; exact h5)⟩
    · exact b2 ⟨w, hwK, .inl (by rw [zero_add]; exact h5)⟩
    · exact b3 ⟨w, hwK, .inr (by
        rw [show (row α R).u + (row α R).v + (row α R).v + 1 = (row α R).u + 2 * (row α R).v + 1 by omega]; exact h5)⟩
    · exact b4 ⟨w, hwK, .inl (by rw [zero_add]; exact h5)⟩

/-- **The zero-free condition of (6.1) for the terminal pair, from (P1).**  Let α = p/s ≤ 1/2, 0 ∉ [x₁-τ, x₂+τ] and τ < πc_J.
If (P1) holds for the lengths D_j of the J rows, then with probability tending to one F_{0,u} and F_{u,s} are holomorphic and have
no zeros on the rectangle of half-width τ about [x₁,x₂]. -/
theorem zeroFree_terminal {J : ℕ} (hJ : Complete α J)
    (hP1 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → EstP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j)) {x₁ x₂ τ : ℝ} (hτ : τ < π * (row α J).c)
    (hx : ∀ x ∈ Icc (x₁ - τ) (x₂ + τ), x ≠ 0) :
    Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      (arcsT (row α J).u (row α J).v) (Rect x₁ x₂ (hgtT α J) τ) (F L ω)}) atTop (𝓝 0) := by
  have hL := hJ.isLen
  obtain ⟨tU, tV⟩ := noZeroT_row e hr hF hL hP1 hJ.one_le le_rfl
  obtain ⟨⟨m, hm⟩, -⟩ := phase_int α J
  have hA : (row α J).A = (row α J).c := by rw [(row_data hL hJ.one_le le_rfl).2.2.1, hJ.d_last, add_zero]
  have hv : 1 ≤ (row α J).v := (hJ.inv J le_rfl).v_pos
  have hu : 1 ≤ (row α J).u := u_pos α J hJ.one_le
  set K := CRect x₁ x₂ (hgtT α J) τ with hKdef
  have hK : IsCompact K := CRect_compact _ _ _ _
  have k1 : ∀ w ∈ K, w.re ≠ 0 := fun w hw => hx _ (mem_CRect hw).1
  have k2 : ∀ w ∈ K, |w.im + hgtT α J| ≤ τ := fun w hw => (mem_CRect hw).2
  have eh : hgtT α J = π * (1 - (row α J).σ * (row α J).A) := rfl
  have a1 := tU 0 (-1) K hK fun w hw => ⟨k1 w hw, by
    refine lt_of_eq_of_lt ?_ ((k2 w hw).trans_lt hτ)
    rw [eh]; congr 1; push_cast; ring⟩
  have a2 := tV (row α J).u (m-1) K hK fun w hw => ⟨k1 w hw, by
    rw [hA]
    refine lt_of_eq_of_lt ?_ ((k2 w hw).trans_lt hτ)
    rw [hA] at hm
    rw [eh, hA]; congr 1; push_cast; linear_combination (2 * π) * hm⟩
  refine prob_union a1 a2 (Eventually.of_forall fun L ω hω => ?_)
  by_contra h4
  rw [mem_union, not_or] at h4
  obtain ⟨b1, b2⟩ := h4
  refine hω (zeroFree_of_ne (hF L ω) (fun a ha => ?_) (fun w hw => k1 w (Rect_sub _ _ _ _ hw)) fun a ha w hw h5 => ?_)
  · simp only [arcsT, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> dsimp only <;> omega
  · have hwK := Rect_sub _ _ _ _ hw
    simp only [arcsT, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact b1 ⟨w, hwK, .inl (by rw [zero_add]; exact h5)⟩
    · exact b2 ⟨w, hwK, .inl h5⟩

end Plane

#print axioms zeroFree_axis
#print axioms zeroFree_ordinary
#print axioms zeroFree_terminal
end XXZ.AnnalsGibbs.TBA.Inv
end
