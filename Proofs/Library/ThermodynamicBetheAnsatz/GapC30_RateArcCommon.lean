import AnnalsGibbs.ClaudeTBASplitC4
import AnnalsGibbs.ClaudeTBAGapC2
import AnnalsGibbs.ClaudeTBAGapC8

/-!
Proposition 3.2 on the arcs of Ψ_U: |Ψ_U| = 1 + O(e^{-c₀L}) on the real interval (13b_precision.tex:45-58).

`RateP` is the first statement of Proposition 3.2 (04_inversion.tex:161-163): p_D = 1 + O(e^{-γL}) on the compact sets K of the
strip |Im ζ| < T without the excluded lines, with probability tending to one.  The function p_ij = F_ijF_{i+1,j+1}/(h_ih_j) of the
arc from the edge i to the edge j = i+D is p_D at the translated point (`relP_shift`), and in the easy plane it is invariant under
w ↦ w + 2πi (`relP_zper`).  For an arc of length one p_ij = 1 (`relP_edge`).  In the easy plane the lengths u_j, v_j are the
dimension of an earlier row or 1, so that the bound for the lengths D_j of all rows gives the bound for these arcs
(`rateT_row`), at the offsets of the table.

`norm_axis`, `norm_ordinary` and `norm_terminal` combine this with `Har.norm_psiO_likely` and `Har.norm_psiT_likely`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Inv
open Axis Lim Seg Plane InnerProductSpace Smooth Har Ang

section General
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)]

/-- **Proposition 3.2, first statement** (04_inversion.tex:161-163).  For every compact subset K of the strip |Im ζ| < T without
the excluded lines there are C and γ > 0 such that |p_D(ζ) - 1| ≤ Ce^{-γL} for all ζ ∈ K, with probability tending to one.  Here
p_D is the function of `EstP`. -/
def RateP (P : ∀ L, Measure (Ω L)) (t φ T : ℝ) (E : Set ℝ) (h : ℕ → ℕ → ℂ → ℂ) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) (D : ℕ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ offLines T E → ∃ C γ : ℝ, 0 < γ ∧
    Tendsto (fun L => P L {ω | ¬ ∀ ζ ∈ K, ‖quot (fun w => h L 0 w * h L D w) (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ) - 1‖ ≤
      C * Real.exp (-(γ * L))}) atTop (𝓝 0)

/-- The same bound for p_ij = F_ijF_{i+1,j+1}/(h_ih_j) at the points w of the set K. -/
def RateArc (P : ∀ L, Measure (Ω L)) (h : ℕ → ℕ → ℂ → ℂ) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) (i j : ℕ) (K : Set ℂ) : Prop :=
  ∃ C γ : ℝ, 0 < γ ∧ Tendsto (fun L => P L {ω | ¬ ∀ w ∈ K, ‖relP (h L) (F L ω) i j w - 1‖ ≤ C * Real.exp (-(γ * L))}) atTop (𝓝 0)

variable {P : ∀ L, Measure (Ω L)} {s c : ℂ → ℂ} {t φ T : ℝ} {ε : ℂ} {E : Set ℝ} {Q : ∀ L, Ω L → ℂ → ℂ}
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}

theorem rate_zero (C : ℝ) {γ : ℝ} (hγ : 0 < γ) : Tendsto (fun L : ℕ => C * Real.exp (-(γ * L))) atTop (𝓝 0) := by
  have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hγ)).const_mul C
  rwa [mul_zero] at this

/-- The bound with the rate implies (P1). -/
theorem RateP.estP {h : ℕ → ℕ → ℂ → ℂ} {D : ℕ} (hR : RateP P t φ T E h F D) : EstP P t φ T E h F D := fun K hK hKU ε hε => by
  obtain ⟨C, γ, hγ, h1⟩ := hR K hK hKU
  refine prob_mono h1 ?_
  filter_upwards [(rate_zero C hγ).eventually_lt_const hε] with L hL ω ⟨ζ, hζ, h3⟩ h4
  exact absurd (h3.trans (h4 ζ hζ)) (not_le.2 hL)

theorem cancel_two {k a b c d : ℂ} (hk : k ≠ 0) : k * a * (k * b) / (k * c * (k * d)) = a * b / (c * d) := by
  rw [show k * a * (k * b) = (k * k) * (a * b) by ring, show k * c * (k * d) = (k * k) * (c * d) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hk hk)]

/-- p_{i,i+D}(w) = p_{0,D}(w + 2iη) off the excluded lines. -/
theorem relP_shift {Q : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} (G : MidGeo s c t φ ε E Q) (hs : Differentiable ℂ s)
    (hc : Differentiable ℂ c) (e : Ends) (L : ℕ) (hF : HolExt (e.h s c (t * Complex.I) L) Q t E F) (i : ℕ) {D : ℕ} (hD : 0 < D)
    {w : ℂ} (hw : w.re ∉ E) : relP (e.h s c (t * Complex.I) L) F i (i+D) w =
      relP (e.h s c (t * Complex.I) L) F 0 D (w + 2*i*(t * Complex.I)) := by
  have hη : conj ((t : ℂ) * Complex.I) = -(t * Complex.I) := by rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have k0 := (fac_good e hs hc (G.sym.s_im hη) (U := {w | w.re ∉ E}) (fun w hw => G.reg w hw) i).1 w hw
  have a1 := hF.shift G hs hc e L i (a := 0) (b := D) hD hw
  have a2 := hF.shift G hs hc e L i (a := 0+1) (b := D+1) (by omega) hw
  have a3 := h_shift e s c t L i 0 w
  have a4 := h_shift e s c t L i D w
  have e1 : ((2 * i * t : ℝ) : ℂ) * Complex.I = 2*i*(t * Complex.I) := by push_cast; ring
  rw [e1] at a3 a4
  unfold relP
  rw [show i + D + 1 = D + 1 + i by omega, show i + 1 = 0 + 1 + i by omega, show F i (i+D) w = F (0+i) (D+i) w by
    rw [zero_add, add_comm], a1, a2, show e.h s c (t * Complex.I) L i w = e.h s c (t * Complex.I) L (0+i) w by rw [zero_add],
    a3, add_comm i D, a4, cancel_two k0]

/-- F_{i,i+1} is the edge factor h_i off the excluded lines. -/
theorem HolExt.edge_eq {Q : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} (G : MidGeo s c t φ ε E Q) (hs : Differentiable ℂ s)
    (hc : Differentiable ℂ c) (e : Ends) (L : ℕ) (hF : HolExt (e.h s c (t * Complex.I) L) Q t E F) (i : ℕ) {w : ℂ}
    (hw : w.re ∉ E) : F i (i+1) w = e.h s c (t * Complex.I) L i w := by
  have hη : conj ((t : ℂ) * Complex.I) = -(t * Complex.I) := by rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have c1 := c₀_good e hs hc (G.sym.s_im hη) (U := {w | w.re ∉ E}) (fun w hw => G.reg w hw) i
  have d1 : Differentiable ℂ fun w : ℂ => s (w/2 + i * (t * Complex.I)) :=
    hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + i * (t * Complex.I))
  refine eq_off_countable (f := F i (i+1)) (g := e.h s c (t * Complex.I) L i) (open_off G.closed)
    (hF.hol _ _ (by omega)).continuousOn ?_ (countable_verts G.zeros t) (fun v hv hZ => ?_) hw
  · refine (c1.2.continuousOn.mul (d1.continuous.pow (e.r * L)).continuousOn).congr fun v _ => ?_
    exact e.h_eq s c (t * Complex.I) L i v
  · have h2 : ∀ l : ℕ, Q (v + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0 := not_not.1 hZ
    rw [hF.eq _ _ (by omega) v hv h2]
    exact Fu_succ h2 i

/-- p_ij = 1 for an arc of length one. -/
theorem relP_edge {Q : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} (G : MidGeo s c t φ ε E Q) (hs : Differentiable ℂ s)
    (hc : Differentiable ℂ c) (e : Ends) (L : ℕ) (hF : HolExt (e.h s c (t * Complex.I) L) Q t E F) (i : ℕ) {w : ℂ}
    (hw : w.re ∉ E) : relP (e.h s c (t * Complex.I) L) F i (i+1) w = 1 := by
  have hη : conj ((t : ℂ) * Complex.I) = -(t * Complex.I) := by rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  unfold relP
  rw [hF.edge_eq G hs hc e L i hw, hF.edge_eq G hs hc e L (i+1) hw]
  exact div_self (mul_ne_zero (h_ne hs hc (G.sym.s_im hη) e L i (G.reg w hw)) (h_ne hs hc (G.sym.s_im hη) e L (i+1) (G.reg w hw)))

/-- Proposition 3.2 for the dimension D gives the bound for the arcs (i,i+D) on every compact set of points w off the excluded
lines with |Im(w + 2iη) - (φ - Dt)| < T. -/
theorem RateP.arc (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (e : Ends) (hQ : ∀ L ω, MidGeo s c t φ ε E (Q L ω))
    (hF : ∀ L ω, HolExt (e.h s c (t * Complex.I) L) (Q L ω) t E (F L ω)) {D : ℕ} (hD : 0 < D)
    (hR : RateP P t φ T E (fun L => e.h s c (t * Complex.I) L) F D) (i : ℕ) {K : Set ℂ} (hK : IsCompact K)
    (hKT : ∀ w ∈ K, w.re ∉ E ∧ |w.im + 2*i*t - (φ - D*t)| < T) :
    RateArc P (fun L => e.h s c (t * Complex.I) L) F i (i+D) K := by
  let g : ℂ → ℂ := fun w => w + ((2*i*t - (φ - D*t) : ℝ) : ℂ) * Complex.I
  have gre : ∀ w, (g w).re = w.re := fun w => by simp [g]
  have gim : ∀ w, (g w).im = w.im + 2*i*t - (φ - D*t) := fun w => by simp [g]; ring
  have gsh : ∀ w, shiftD t φ D (g w) = w + 2*i*(t * Complex.I) := fun w => by unfold shiftD g; push_cast; ring
  obtain ⟨C, γ, hγ, h1⟩ := hR (g '' K) (hK.image (by unfold g; fun_prop)) (by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨by rw [gim]; exact (hKT w hw).2, by rw [gre]; exact (hKT w hw).1⟩)
  refine ⟨C, γ, hγ, prob_mono h1 (Eventually.of_forall fun L ω hω h2 => hω fun w hw => ?_)⟩
  have h3 := h2 (g w) (mem_image_of_mem _ hw)
  rw [gsh] at h3
  rw [relP_shift (hQ L ω) hs hc e L (hF L ω) i hD (hKT w hw).1]
  exact h3

/-- The bound for an arc of length one. -/
theorem rateArc_one (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (e : Ends) (hQ : ∀ L ω, MidGeo s c t φ ε E (Q L ω))
    (hF : ∀ L ω, HolExt (e.h s c (t * Complex.I) L) (Q L ω) t E (F L ω)) (i : ℕ) {K : Set ℂ} (hK : ∀ w ∈ K, w.re ∉ E) :
    RateArc P (fun L => e.h s c (t * Complex.I) L) F i (i+1) K := by
  refine ⟨0, 1, one_pos, tendsto_const_nhds.congr fun L => ?_⟩
  rw [eq_comm, show {ω | ¬ ∀ w ∈ K, ‖relP (e.h s c (t * Complex.I) L) (F L ω) i (i+1) w - 1‖ ≤ 0 * Real.exp (-(1 * L))} = ∅ from
    eq_empty_of_forall_notMem fun ω h => h fun w hw => ?_, measure_empty]
  rw [relP_edge (hQ L ω) hs hc e L (hF L ω) i (hK w hw), sub_self, norm_zero, zero_mul]

/-- Two arcs have a common rate δ_L = Ce^{-γL}, C ≥ 0. -/
theorem RateArc.common {h : ℕ → ℕ → ℂ → ℂ} {i j i' j' : ℕ} {K : Set ℂ} (h1 : RateArc P h F i j K) (h2 : RateArc P h F i' j' K) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧
      Tendsto (fun L => P L {ω | ∃ w ∈ K, C * Real.exp (-(γ * L)) < ‖relP (h L) (F L ω) i j w - 1‖}) atTop (𝓝 0) ∧
      Tendsto (fun L => P L {ω | ∃ w ∈ K, C * Real.exp (-(γ * L)) < ‖relP (h L) (F L ω) i' j' w - 1‖}) atTop (𝓝 0) := by
  obtain ⟨C, γ, hγ, a1⟩ := h1
  obtain ⟨C', γ', hγ', a2⟩ := h2
  have key : ∀ (C C' γ γ' : ℝ) (L : ℕ), C * Real.exp (-(γ * L)) ≤ max (max C C') 0 * Real.exp (-(min γ γ' * L)) := by
    intro C C' γ γ' L
    have b1 : Real.exp (-(γ * L)) ≤ Real.exp (-(min γ γ' * L)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg L)))
    calc C * Real.exp (-(γ * L)) ≤ max (max C C') 0 * Real.exp (-(γ * L)) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left b1 (le_max_right _ _)
  refine ⟨max (max C C') 0, min γ γ', le_max_right _ _, lt_min hγ hγ', prob_mono a1 (Eventually.of_forall ?_),
    prob_mono a2 (Eventually.of_forall ?_)⟩
  · rintro L ω ⟨w, hw, h3⟩ h4
    exact absurd ((h4 w hw).trans (key C C' γ γ' L)) (not_le.2 h3)
  · rintro L ω ⟨w, hw, h3⟩ h4
    have h5 := key C' C γ' γ L
    rw [max_comm C' C, min_comm γ' γ] at h5
    exact absurd ((h4 w hw).trans h5) (not_le.2 h3)

/-- The points x - ia, x ∈ [x₁,x₂]. -/
def lineK (a x₁ x₂ : ℝ) : Set ℂ := (fun x : ℝ => (x:ℂ) - a * Complex.I) '' Icc x₁ x₂

theorem lineK_compact (a x₁ x₂ : ℝ) : IsCompact (lineK a x₁ x₂) := isCompact_Icc.image (by fun_prop)

theorem mem_lineK {a x₁ x₂ : ℝ} {w : ℂ} (hw : w ∈ lineK a x₁ x₂) : w.re ∈ Icc x₁ x₂ ∧ w.im = -a := by
  obtain ⟨x, hx, rfl⟩ := hw
  exact ⟨by simpa using hx, by simp⟩

/-- **|Ψ_U| = 1 + O(e^{-c₀L}) on the real interval, ordinary rows** (13b_precision.tex:52-58), from the bounds of Proposition 3.2
for the arcs U and Z on the real interval [x₁,x₂] - ia, a = (u+2v)t - φ, if W₋ has no zero there with probability tending to
one. -/
theorem norm_O (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (e : Ends) (he : UnitTwist e)
    (hQ : ∀ L ω, MidGeo s c t φ ε E (Q L ω)) (hF : ∀ L ω, HolExt (e.h s c (t * Complex.I) L) (Q L ω) t E (F L ω)) {u v : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) {a x₁ x₂ : ℝ} (ha : a = ((u+2*v : ℕ):ℝ) * t - φ) (hE : ∀ x ∈ Icc x₁ x₂, x ∉ E) (hEc : IsClosed E)
    (hη : (s (t * Complex.I)).re = 0)
    (hne : Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, F L ω 0 v ((x:ℂ) - a * Complex.I) = 0}) atTop (𝓝 0))
    (h1 : RateArc P (fun L => e.h s c (t * Complex.I) L) F v (u+v) (lineK a x₁ x₂))
    (h2 : RateArc P (fun L => e.h s c (t * Complex.I) L) F 0 (u+2*v) (lineK a x₁ x₂)) :
    ∃ C γ : ℝ, 0 < γ ∧ Tendsto (fun L => P L {ω | ¬ ∀ x ∈ Icc x₁ x₂,
      |‖PsiO (e.h s c (t * Complex.I) L) (F L ω) u v ((x:ℂ) - a * Complex.I)‖ - 1| ≤ C * Real.exp (-(γ * L))}) atTop (𝓝 0) := by
  obtain ⟨C, γ, -, hγ, r1, r2⟩ := h1.common h2
  simp only [lineK, exists_mem_image] at r1 r2
  refine ⟨C, γ, hγ, prob_mono (norm_psiO_likely P hQ hs hc hη e he (u := u) (v := v) (open_off hEc)
    (fun L ω => (hF L ω).contExt fun b hb => ?_) ha hE (fun x hx => ?_) ((rate_zero C hγ).eventually_le_const one_pos)
    hne r1 r2) (Eventually.of_forall fun L ω hω => ?_)⟩
  · simp only [arcsR, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · change ((x:ℂ) - a * Complex.I).re ∉ E
    simpa using hE x hx
  · simp only [mem_ofPred_eq, not_forall, not_le, exists_prop] at hω ⊢
    exact hω

end General

/-! ### Δ ≥ 1 -/

section Axis
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {s c : ℂ → ℂ} {t : ℝ} {ε : ℂ} {E : Set ℝ}
  {Q : ∀ L, Ω L → ℂ → ℂ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}

/-- **|Ψ_U| = 1 + O(e^{-c₀L}) on the real interval for Δ ≥ 1** (13b_precision.tex:45-58), row j ≥ 1, from Proposition 3.2 for the
dimensions D ≥ 2. -/
theorem norm_axis (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (e : Ends) (he : UnitTwist e) (ht : 0 < t)
    (hQ : ∀ L ω, MidGeo s c t 0 ε E (Q L ω)) (hF : ∀ L ω, HolExt (e.h s c (t * Complex.I) L) (Q L ω) t E (F L ω))
    (hR : ∀ D : ℕ, 2 ≤ D → RateP P t 0 t E (fun L => e.h s c (t * Complex.I) L) F D) (hη : (s (t * Complex.I)).re = 0)
    (hEc : IsClosed E) {j : ℕ} (hj : 1 ≤ j) {x₁ x₂ : ℝ} (hE : ∀ x ∈ Icc x₁ x₂, x ∉ E) :
    ∃ C γ : ℝ, 0 < γ ∧ Tendsto (fun L => P L {ω | ¬ ∀ x ∈ Icc x₁ x₂,
      |‖PsiO (e.h s c (t * Complex.I) L) (F L ω) j 1 ((x:ℂ) - (((j:ℝ)+2) * t : ℝ) * Complex.I)‖ - 1| ≤
        C * Real.exp (-(γ * L))}) atTop (𝓝 0) := by
  have hK := lineK_compact (((j:ℝ)+2) * t) x₁ x₂
  have a1 : RateArc P (fun L => e.h s c (t * Complex.I) L) F 1 (j+1) (lineK (((j:ℝ)+2) * t) x₁ x₂) := by
    rcases hj.eq_or_lt with rfl | hj
    · exact rateArc_one hs hc e hQ hF 1 fun w hw => hE _ (mem_lineK hw).1
    · have := (hR j hj).arc hs hc e hQ hF (by omega) 1 hK fun w hw => ⟨hE _ (mem_lineK hw).1, by
        rw [(mem_lineK hw).2]
        refine lt_of_eq_of_lt ?_ ht
        rw [abs_eq_zero]; push_cast; ring⟩
      rwa [add_comm 1 j] at this
  have a2 : RateArc P (fun L => e.h s c (t * Complex.I) L) F 0 (j+2*1) (lineK (((j:ℝ)+2) * t) x₁ x₂) := by
    have := (hR (j+2) (by omega)).arc hs hc e hQ hF (by omega) 0 hK fun w hw => ⟨hE _ (mem_lineK hw).1, by
      rw [(mem_lineK hw).2]
      refine lt_of_eq_of_lt ?_ ht
      rw [abs_eq_zero]; push_cast; ring⟩
    rwa [zero_add] at this
  refine norm_O hs hc e he hQ hF hj le_rfl (by push_cast; ring) hE hEc hη ?_ a1 a2
  refine tendsto_const_nhds.congr fun L => ?_
  rw [eq_comm, show {ω | ∃ x ∈ Icc x₁ x₂, F L ω 0 1 ((x:ℂ) - (((j:ℝ)+2) * t : ℝ) * Complex.I) = 0} = ∅ from
    eq_empty_of_forall_notMem ?_, measure_empty]
  rintro ω ⟨x, hx, h3⟩
  exact (hF L ω).edge_ne (hQ L ω) hs hc e L 0 (by simpa using hE x hx) h3

end Axis

/-! ### Δ < 1 -/

section Plane
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {α : ℝ} {Λ : ℕ∞} {n : ∀ L, Ω L → ℕ}
  {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}

/-- F_ij(w + 2πim) = ((-1)^{rL})^m F_ij(w) for Re w ≠ 0 and every integer m. -/
theorem HolExt.zper (e : Ends) (L : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) {0} F) {i j : ℕ} (hij : i < j) (m : ℤ)
    {w : ℂ} (hw : w.re ≠ 0) : F i j (w + m * ((2 * π : ℝ) * Complex.I)) = ((-1) ^ (e.r * L)) ^ m * F i j w := by
  have hre : ∀ w : ℂ, (w + m * ((2 * π : ℝ) * Complex.I)).re = w.re := fun w => by simp
  have hZ := countable_verts (Qplane_zeros r) (π*α)
  have h1 := (hF.hol i j hij).continuousOn
  have h2 : ContinuousOn (fun w => F i j (w + m * ((2 * π : ℝ) * Complex.I))) {w | w.re ∉ ({0} : Set ℝ)} :=
    ContinuousOn.comp (f := fun w : ℂ => w + m * ((2 * π : ℝ) * Complex.I)) h1
      (by fun_prop : Continuous fun w : ℂ => w + m * ((2 * π : ℝ) * Complex.I)).continuousOn fun w hw => by
        change (w + m * ((2 * π : ℝ) * Complex.I)).re ∉ _
        rw [hre]; exact hw
  refine eq_off_countable (f := fun w => F i j (w + m * ((2 * π : ℝ) * Complex.I)))
    (g := fun w => ((-1) ^ (e.r * L)) ^ m * F i j w) (open_off isClosed_singleton) h2 (continuousOn_const.mul h1)
    (hZ.union (hZ.preimage (add_left_injective ((m:ℂ) * ((2 * π : ℝ) * Complex.I))))) (fun v hv hZ' => ?_) (w := w) hw
  rw [mem_union, not_or] at hZ'
  have h3 : ∀ l : ℕ, Qplane r (v + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I) ≠ 0 := not_not.1 hZ'.1
  have h4 : ∀ l : ℕ, Qplane r (v + m * ((2 * π : ℝ) * Complex.I) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I) ≠ 0 :=
    not_not.1 hZ'.2
  obtain ⟨θ, hθ, hq⟩ := Qplane_zper r m
  beta_reduce
  rw [hF.eq i j hij v hv h3, hF.eq i j hij _ (by rw [hre]; exact hv) h4]
  unfold fused
  have e1 : (fun l : ℕ => Qplane r (v + m * ((2 * π : ℝ) * Complex.I) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) =
      fun l : ℕ => θ * Qplane r (v + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I) := by
    funext l; rw [← hq]; congr 1; ring
  have e2 : (fun l : ℕ => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L l (v + m * ((2 * π : ℝ) * Complex.I))) =
      fun l : ℕ => ((-1) ^ (e.r * L)) ^ m * e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L l v := by
    funext l
    rw [← h_zper e (π*α) L l m v]
    congr 1; push_cast; ring
  rw [e1, e2, Fu_sign _ _ hθ, Fu_mul]

/-- p_ij(w + 2πim) = p_ij(w). -/
theorem relP_zper (e : Ends) (L : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) {0} F) {i j : ℕ} (hij : i < j) (m : ℤ)
    {w : ℂ} (hw : w.re ≠ 0) :
    relP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F i j (w + m * ((2 * π : ℝ) * Complex.I)) =
      relP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F i j w := by
  have k0 : (((-1 : ℂ) ^ (e.r * L)) ^ m) ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  have e2 : ∀ l : ℕ, e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L l (w + m * ((2 * π : ℝ) * Complex.I)) =
      ((-1) ^ (e.r * L)) ^ m * e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L l w := fun l => by
    rw [← h_zper e (π*α) L l m w]
    congr 1; push_cast; ring
  unfold relP
  rw [hF.zper e L r hij m hw, hF.zper e L r (show i+1 < j+1 by omega) m hw, e2, e2, cancel_two k0]

/-- The bound p_{i,i+m} = 1 + O(e^{-γL}) for the arcs of length m whose left edge has the offset y + δ, |y| < T: for every i,
every integer k and every compact set K of points w with Re w ≠ 0 and |Im w - π + 2iπα - δ - 2πk| < T. -/
def RateT (P : ∀ L, Measure (Ω L)) (e : Ends) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) (α : ℝ) (m : ℕ) (δ T : ℝ) : Prop :=
  ∀ (i : ℕ) (k : ℤ) (K : Set ℂ), IsCompact K → (∀ w ∈ K, w.re ≠ 0 ∧ |w.im - π + 2*i*(π*α) - δ - k*(2*π)| < T) →
    RateArc P (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F i (i+m) K

theorem RateT.mono {e : Ends} {m : ℕ} {δ T T' : ℝ} (h : RateT P e F α m δ T) (hT : T' ≤ T) : RateT P e F α m δ T' :=
  fun i k K hK hw => h i k K hK fun w hw' => ⟨(hw w hw').1, (hw w hw').2.trans_le hT⟩

variable (e : Ends) (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
include hr hF

theorem rateT_one (δ T : ℝ) : RateT P e F α 1 δ T := fun i k K _ hw =>
  rateArc_one Complex.differentiable_sinh Complex.differentiable_cosh e (fun L ω => geo_plane (π*α) 0 (hr L ω)) hF i
    fun w hw' => (hw w hw').1

/-- The length D_j, by Proposition 3.2 for the row j. -/
theorem rateT_D (hL : IsLen α Λ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ)
    (hR : RateP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j)) :
    RateT P e F α (dimR α j) ((row α j).σ * π * (row α j).d) (π * (row α j).c) := fun i k K hK hw => by
  obtain ⟨m, hm⟩ := phD_int α j
  have hD : 0 < dimR α j := Nat.add_pos_left (u_pos α j h1) _
  have hG : ∀ L ω, MidGeo Complex.sinh Complex.cosh (π*α) (Ang.phD α j) ((-1)^m) {0} (Qplane (r L ω)) := fun L ω => by
    rw [hm]; exact geo_plane (π*α) m (hr L ω)
  have h3 : ((dimR α j : ℕ) : ℝ) * (π * α) = π * (1 - (row α j).σ * (row α j).d) - m * π := by
    rw [← hm]; unfold Ang.phD dimR; push_cast; ring
  let g : ℂ → ℂ := fun w => w + ((m - 1 - k : ℤ) : ℂ) * ((2 * π : ℝ) * Complex.I)
  have gre : ∀ w, (g w).re = w.re := fun w => by simp [g]
  have gim : ∀ w, (g w).im = w.im + (m - 1 - k) * (2*π) := fun w => by simp [g]
  obtain ⟨C, γ, hγ, h4⟩ := hR.arc (K := g '' K) Complex.differentiable_sinh Complex.differentiable_cosh e hG hF hD i
    (hK.image (by unfold g; fun_prop)) (by
      rintro _ ⟨w, hw', rfl⟩
      refine ⟨by rw [gre]; exact (hw w hw').1, ?_⟩
      have h5 := (hw w hw').2
      rw [gim, h3, hm]
      rwa [show w.im + (m - 1 - k) * (2*π) + 2*i*(π*α) - (m * π - (π * (1 - (row α j).σ * (row α j).d) - m * π)) =
        w.im - π + 2*i*(π*α) - (row α j).σ * π * (row α j).d - k*(2*π) by ring])
  refine ⟨C, γ, hγ, prob_mono h4 (Eventually.of_forall fun L ω hω h5 => hω fun w hw' => ?_)⟩
  have h6 := h5 (g w) (mem_image_of_mem _ hw')
  rwa [relP_zper e L (r L ω) (hF L ω) (by omega) (m - 1 - k) (hw w hw').1] at h6

/-- The lengths u_j and v_j: they are 1 or the dimension of an earlier row. -/
theorem rateT_row (hL : IsLen α Λ)
    (hR : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → RateP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j)) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ) :
    RateT P e F α (row α j).u ((row α j).σ * π * (row α j).A) (π * (row α j).c) ∧
    RateT P e F α (row α j).v (-((row α j).σ * π * (row α j).c)) (π * (row α j).A) := by
  induction j, h1 using Nat.le_induction with
  | base => exact ⟨rateT_one e hr hF _ _, rateT_one e hr hF _ _⟩
  | succ j h1 ih =>
    have h3 := (lt_of_succ h2).le
    obtain ⟨tU, tV⟩ := ih h3
    have tD : RateT P e F α ((row α j).u + (row α j).v) ((row α j).σ * π * (row α j).d) (π * (row α j).c) :=
      rateT_D e hr hF hL h1 h3 (hR j h1 h3)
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

/-- The arcs U and Z of an ordinary row at the height of the real interval. -/
theorem rate_ordinary (hL : IsLen α Λ)
    (hR : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → RateP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j)) {R : ℕ} (h1 : 1 ≤ R)
    (h2 : ((R+1:ℕ):ℕ∞) ≤ Λ) {K : Set ℂ} (hK : IsCompact K) (hKT : ∀ w ∈ K, w.re ≠ 0 ∧ w.im = -hgtO α R) :
    RateArc P (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (row α R).v ((row α R).u + (row α R).v) K ∧
      RateArc P (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F 0 ((row α R).u + 2 * (row α R).v) K := by
  have h3 := (lt_of_succ h2).le
  have hπ := Real.pi_pos
  obtain ⟨tU, -⟩ := rateT_row e hr hF hL hR h1 h3
  have tD := rateT_D e hr hF hL (show 1 ≤ R+1 by omega) h2 (hR (R+1) (by omega) h2)
  obtain ⟨-, ⟨k, hk⟩⟩ := phase_int α R
  obtain ⟨n1, n2⟩ := next_D α h1
  have hdd : (row α R).d = (row α R).A - (row α R).c := rfl
  have dD : dimR α (R+1) = (row α R).u + 2 * (row α R).v := n1
  rw [dD, n2] at tD
  have eh : hgtO α R = π * (1 - (row α R).σ * (row α R).A) + 2 * (row α R).v * (π*α) := rfl
  have a1 := tU (row α R).v (-1) K hK fun w hw => ⟨(hKT w hw).1, by
    rw [(hKT w hw).2, eh]
    refine lt_of_eq_of_lt ?_ (mul_pos hπ (hL.c_pos h1 h3))
    rw [abs_eq_zero]; push_cast; ring⟩
  have a2 := tD 0 (-(1+k)) K hK fun w hw => ⟨(hKT w hw).1, by
    rw [(hKT w hw).2, eh, hdd]
    refine lt_of_eq_of_lt ?_ (mul_pos hπ (hL.c_pos (show 1 ≤ R+1 by omega) h2))
    rw [abs_eq_zero]; push_cast; linear_combination (-(2 * π)) * hk⟩
  rw [add_comm (row α R).v] at a1
  rw [zero_add] at a2
  exact ⟨a1, a2⟩

/-- The arcs U and V of the terminal pair at the height of the real interval. -/
theorem rate_terminal {J : ℕ} (hJ : Complete α J)
    (hR : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → RateP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j)) {K : Set ℂ} (hK : IsCompact K)
    (hKT : ∀ w ∈ K, w.re ≠ 0 ∧ w.im = -hgtT α J) :
    RateArc P (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F 0 (row α J).u K ∧
      RateArc P (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (row α J).u ((row α J).u + (row α J).v)
        K := by
  have hL := hJ.isLen
  have hπ := Real.pi_pos
  obtain ⟨tU, tV⟩ := rateT_row e hr hF hL hR hJ.one_le le_rfl
  obtain ⟨⟨m, hm⟩, -⟩ := phase_int α J
  have hA : (row α J).A = (row α J).c := by rw [(row_data hL hJ.one_le le_rfl).2.2.1, hJ.d_last, add_zero]
  have hc := hL.c_pos hJ.one_le le_rfl
  have eh : hgtT α J = π * (1 - (row α J).σ * (row α J).A) := rfl
  have a1 := tU 0 (-1) K hK fun w hw => ⟨(hKT w hw).1, by
    rw [(hKT w hw).2, eh]
    refine lt_of_eq_of_lt ?_ (mul_pos hπ hc)
    rw [abs_eq_zero]; push_cast; ring⟩
  have a2 := tV (row α J).u (m-1) K hK fun w hw => ⟨(hKT w hw).1, by
    rw [(hKT w hw).2, eh, hA]
    rw [hA] at hm
    refine lt_of_eq_of_lt ?_ (mul_pos hπ hc)
    rw [abs_eq_zero]; push_cast; linear_combination (2 * π) * hm⟩
  rw [zero_add] at a1
  exact ⟨a1, a2⟩

/-- **|Ψ_U| = 1 + O(e^{-c₀L}) on the real interval, ordinary rows, Δ < 1** (13b_precision.tex:45-58), from Proposition 3.2 for
the lengths D_j of all rows. -/
theorem norm_ordinary (he : UnitTwist e) (hL : IsLen α Λ)
    (hR : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → RateP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j)) {R : ℕ} (h1 : 1 ≤ R)
    (h2 : ((R+1:ℕ):ℕ∞) ≤ Λ) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    ∃ C γ : ℝ, 0 < γ ∧ Tendsto (fun L => P L {ω | ¬ ∀ x ∈ Icc x₁ x₂,
      |‖PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α R).u (row α R).v
        ((x:ℂ) - hgtO α R * Complex.I)‖ - 1| ≤ C * Real.exp (-(γ * L))}) atTop (𝓝 0) := by
  have h3 := (lt_of_succ h2).le
  obtain ⟨m, hm⟩ := hgtO_mid α R
  obtain ⟨a1, a2⟩ := rate_ordinary e hr hF hL hR h1 h2 (lineK_compact (hgtO α R) x₁ x₂) fun w hw =>
    ⟨hx _ (mem_lineK hw).1, (mem_lineK hw).2⟩
  have hv : 1 ≤ (row α R).v := ((hL.adm h1 h3).inv R le_rfl).v_pos
  refine norm_O Complex.differentiable_sinh Complex.differentiable_cosh e he (fun L ω => geo_plane (π*α) m (hr L ω)) hF
    (u_pos α R h1) hv hm (fun x hx' => hx x hx') isClosed_singleton (sinh_eta _) ?_ a1 a2
  have c1 := mul_pos Real.pi_pos (hL.c_pos h1 h3)
  have c2 := mul_pos Real.pi_pos (hL.c_pos (show 1 ≤ R+1 by omega) h2)
  obtain ⟨τ, t0, t1, t2⟩ := exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx (lt_min c1 c2)
  refine prob_mono (zeroFree_ordinary e hr hF hL (fun j h1 h2 => (hR j h1 h2).estP) h1 h2 (t1.trans_le (min_le_left _ _))
    (t1.trans_le (min_le_right _ _)) fun x hx' => t2 hx') (Eventually.of_forall fun L ω hω h4 => ?_)
  obtain ⟨x, hx', h5⟩ := hω
  refine ((h4 (0, (row α R).v) (by simp [arcsO])).2 _ ⟨?_, ?_⟩).1 h5
  · constructor <;> simp <;> linarith [hx'.1, hx'.2]
  · simpa using t0

/-- **|Ψ_U| and |Ψ_V| are 1 + O(e^{-c₀L}) on the real interval, terminal pair** (13b_precision.tex:45-58), from Proposition 3.2
for the lengths D_j of all rows; ς_L² = 1. -/
theorem norm_terminal (he : UnitTwist e) {J : ℕ} (hJ : Complete α J)
    (hR : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → RateP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j)) {ς : ∀ L, Ω L → ℂ}
    (hς : ∀ L ω, ς L ω * ς L ω = 1) {p : ℤ} (hp : (((row α J).u + (row α J).v : ℕ):ℝ) * α = p) {x₁ x₂ : ℝ}
    (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    ∃ C γ : ℝ, 0 < γ ∧ Tendsto (fun L => P L {ω | ¬ ∀ x ∈ Icc x₁ x₂,
      |‖PsiT (ς L ω) (F L ω) (row α J).u (row α J).v ((x:ℂ) - hgtT α J * Complex.I)‖ - 1| ≤ C * Real.exp (-(γ * L)) ∧
      |‖PsiV (ς L ω) (mult e ((π*α : ℝ) * Complex.I) L p ((row α J).u + (row α J).v)) (F L ω) (row α J).u (row α J).v
        ((x:ℂ) - hgtT α J * Complex.I)‖ - 1| ≤ C * Real.exp (-(γ * L))}) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := hgtT_mid α J
  obtain ⟨a1, a2⟩ := rate_terminal e hr hF hJ hR (lineK_compact (hgtT α J) x₁ x₂) fun w hw =>
    ⟨hx _ (mem_lineK hw).1, (mem_lineK hw).2⟩
  have hv : 1 ≤ (row α J).v := (hJ.inv J le_rfl).v_pos
  have hu : 1 ≤ (row α J).u := u_pos α J hJ.one_le
  obtain ⟨C, γ, -, hγ, r1, r2⟩ := a1.common a2
  simp only [lineK, exists_mem_image] at r1 r2
  refine ⟨2 * C, γ, hγ, prob_mono (norm_psiT_likely P hp r hr e he hς (open_off isClosed_singleton)
    (fun L ω => (hF L ω).contExt fun b hb => ?_) hm hx (fun x hx' => ?_)
    ((rate_zero C hγ).eventually_le_const one_half_pos) r1 r2) (Eventually.of_forall fun L ω hω => ?_)⟩
  · simp only [arcsTR, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · change ((x:ℂ) - hgtT α J * Complex.I).re ∉ ({0} : Set ℝ)
    simpa using hx x hx'
  · simp only [mem_ofPred_eq, not_forall, exists_prop, mul_assoc] at hω ⊢
    exact hω

end Plane

#print axioms relP_shift
#print axioms rateT_row
#print axioms norm_axis
#print axioms norm_ordinary
#print axioms norm_terminal
end XXZ.AnnalsGibbs.TBA.Inv
end
