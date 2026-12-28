import AnnalsGibbs.ClaudeTBASplitA2
import AnnalsGibbs.ClaudeTBASplitB2
import AnnalsGibbs.ClaudeTBAFactor

/-!
(3.15) for the fused eigenvalues F_{0D} and F_{1,D+1}, from the two estimates of Section 3.2 (04_inversion.tex:300-376).

The functions F_ij are holomorphic off the lines Re w ∈ E on which the edge factors have zeros or poles, and they are equal to the
sums (2.8) wherever the Baxter polynomials at the vertices do not vanish (`HolExt`).  With w = ζ + iφ_D - Dη, η = it, and
p_D = F_{0D}F_{1,D+1}/(h_0h_D) the premises are

  (P1)  p_D → 1 in probability, uniformly on compact subsets of the strip |Im ζ| < T without the excluded lines (`EstP`),
  (P2)  sup_ζ E_L|p_D((B'/B - A'/A)/(2rL) - d(ζ))| → 0 on such sets, A = F_{0D}, B = F_{1,D+1} (`EstDer`).

The function d = d_D is holomorphic on the strip without the excluded lines, and Im d_D(x) = πf_D(x) for the real x that are not
excluded (`SecEst`); nothing is assumed about d_D on the excluded lines.

`limit_row` gives (3.15) for A and B, uniformly on such sets in probability.  Here I is a harmonic function that vanishes at y = 0
and has the normal derivative Im d(x) + ∂_yH_D(x,0) there, for the real x that are not excluded.  The identity |A| = |B| on the
midline follows from the invariance of the roots under conjugation (`MidGeo.norm_mid`).

`area_small` passes from uniform convergence on compact subsets of an open set to convergence in measure for the product of the
law and area on a compact set that meets the complement in a null set.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Inv
open Lim Seg InnerProductSpace Smooth Har

/-! ### The fused eigenvalues as holomorphic functions -/

/-- The functions F_ij, i < j, are holomorphic off the lines Re w ∈ E, and there they are equal to the sums
Q_iQ_j Σ_l h_l/(Q_lQ_{l+1}) of (2.8) wherever the Baxter polynomials at the vertices do not vanish. -/
structure HolExt (h : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (t : ℝ) (E : Set ℝ) (F : ℕ → ℕ → ℂ → ℂ) : Prop where
  hol : ∀ i j, i < j → DifferentiableOn ℂ (F i j) {w | w.re ∉ E}
  eq : ∀ i j, i < j → ∀ w : ℂ, w.re ∉ E → (∀ l : ℕ, Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0) →
    F i j w = fused h Q t i j w

theorem open_off {E : Set ℝ} (hE : IsClosed E) : IsOpen {w : ℂ | w.re ∉ E} := hE.isOpen_compl.preimage Complex.continuous_re

/-- Two continuous functions on an open set that agree off a countable set are equal. -/
theorem eq_off_countable {f g : ℂ → ℂ} {V Z : Set ℂ} (hV : IsOpen V) (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (hZ : Z.Countable) (h : ∀ w ∈ V, w ∉ Z → f w = g w) {w : ℂ} (hw : w ∈ V) : f w = g w := by
  have h1 : EqOn f g (V ∩ Zᶜ) := fun y hy => h y hy.1 hy.2
  exact h1.of_subset_closure hf hg inter_subset_left ((hZ.dense_compl ℝ).open_subset_closure_inter hV) hw

/-- The zeros of the Baxter polynomials at the vertices are countable. -/
theorem countable_verts {Q : ℂ → ℂ} (hQ : {v | Q v = 0}.Countable) (t : ℝ) :
    {w : ℂ | ¬ ∀ l : ℕ, Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0}.Countable := by
  have h1 : {w : ℂ | ¬ ∀ l : ℕ, Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0} =
      ⋃ l : ℕ, (fun w : ℂ => w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ⁻¹' {v | Q v = 0} := by
    ext x; simp
  rw [h1]
  exact countable_iUnion fun l => hQ.preimage (add_left_injective _)

theorem HolExt.contExt {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {t : ℝ} {E : Set ℝ} {F : ℕ → ℕ → ℂ → ℂ} (hF : HolExt h Q t E F)
    {S : Finset (ℕ × ℕ)} (hS : ∀ a ∈ S, a.1 < a.2) : ContExt h Q t S {w | w.re ∉ E} F := fun a ha =>
  ⟨(hF.hol _ _ (hS a ha)).continuousOn, fun w hw h1 => hF.eq _ _ (hS a ha) w hw h1⟩

section Shift
variable {s c : ℂ → ℂ} {η : ℂ}

/-- The factor k_i of the translation by 2iη is holomorphic and without zeros off the excluded lines. -/
theorem fac_good (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0) {U : Set ℂ}
    (h : ∀ w ∈ U, EdgeReg s c η w) (i : ℕ) : (∀ w ∈ U, Ang.Edge.fac s c η e i w ≠ 0) ∧
      DifferentiableOn ℂ (Ang.Edge.fac s c η e i) U := by
  cases e with
  | per tw h0 => exact ⟨fun w _ => inv_ne_zero (pow_ne_zero _ h0), differentiableOn_const _⟩
  | op gm gp =>
    have b1 : ∀ w ∈ U, ∀ l : ℕ, BEnd s c η gm gp (w/2 + l*η) ≠ 0 := fun w hw l =>
      mul_ne_zero (bEnd_ne hη _ (h w hw l).1) (bEnd_ne hη _ (h w hw l).1)
    have b2 : ∀ w ∈ U, ∀ l : ℕ, BEnd s c η gm gp (-(w/2 + l*η)) ≠ 0 := fun w hw l =>
      mul_ne_zero (bEnd_ne hη _ (h w hw l).2.1) (bEnd_ne hη _ (h w hw l).2.1)
    have d := BEnd_diff η gm gp hs hc
    constructor
    · intro w hw
      change rEnd s c η gm gp i w ≠ 0
      unfold rEnd
      exact Finset.prod_ne_zero_iff.2 fun l _ => div_ne_zero (b1 w hw l) (b2 w hw l)
    · change DifferentiableOn ℂ (rEnd s c η gm gp i) U
      have d1 : ∀ l : ℕ, DifferentiableOn ℂ (fun w : ℂ => BEnd s c η gm gp (w/2 + l*η)) U := fun l =>
        (d.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + l*η)).differentiableOn
      have d2 : ∀ l : ℕ, DifferentiableOn ℂ (fun w : ℂ => BEnd s c η gm gp (-(w/2 + l*η))) U := fun l =>
        (d.comp (by fun_prop : Differentiable ℂ fun w : ℂ => -(w/2 + l*η))).differentiableOn
      exact DifferentiableOn.fun_finsetProd fun l _ => (d1 l).div (d2 l) fun w hw => b2 w hw l

end Shift

section Ext
variable {s c : ℂ → ℂ} {t φ : ℝ} {ε : ℂ} {E : Set ℝ} {Q : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ}

/-- F_{a+i,b+i}(w) = k_i(w)F_ab(w+2iη) for the holomorphic functions F_ij, at every point off the excluded lines. -/
theorem HolExt.shift (G : MidGeo s c t φ ε E Q) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (e : Ends) (L : ℕ)
    (hF : HolExt (e.h s c (t * Complex.I) L) Q t E F) (i : ℕ) {a b : ℕ} (hab : a < b) {w : ℂ} (hw : w.re ∉ E) :
    F (a+i) (b+i) w = Ang.Edge.fac s c (t * Complex.I) e i w * F a b (w + 2*i*(t * Complex.I)) := by
  have hη : conj ((t : ℂ) * Complex.I) = -(t * Complex.I) := by rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hre : ∀ w : ℂ, (w + 2*i*(t * Complex.I)).re = w.re := fun w => by simp
  have f2 := (fac_good e hs hc (G.sym.s_im hη) (U := {w | w.re ∉ E}) (fun w hw => G.reg w hw) i).2
  refine eq_off_countable (open_off G.closed) (hF.hol _ _ (by omega)).continuousOn
    (f2.continuousOn.mul (ContinuousOn.comp (f := fun w : ℂ => w + 2*i*(t * Complex.I)) (hF.hol a b hab).continuousOn
      (by fun_prop : Continuous fun w : ℂ => w + 2*i*(t * Complex.I)).continuousOn fun w hw => ?_))
    ((countable_verts G.zeros t).union ((countable_verts G.zeros t).preimage (add_left_injective (2*i*(t * Complex.I)))))
    (fun w hw hZ => ?_) hw
  · change (w + 2*i*(t * Complex.I)).re ∉ E
    rw [hre]; exact hw
  · rw [mem_union, not_or] at hZ
    have h1 : ∀ l : ℕ, Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0 := not_not.1 hZ.1
    have h2 : ∀ l : ℕ, Q (w + 2*i*(t * Complex.I) + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0 := not_not.1 hZ.2
    change F (a+i) (b+i) w = Ang.Edge.fac s c (t * Complex.I) e i w * F a b (w + 2*i*(t * Complex.I))
    rw [hF.eq _ _ (by omega) w hw h1, hF.eq a b hab _ (by rw [hre]; exact hw) h2]
    exact fused_shift e s c t L Q i a b w

end Ext

/-! ### The two estimates -/

/-- The spectral parameter w = ζ + iφ - Dη, η = it. -/
def shiftD (t φ : ℝ) (D : ℕ) (ζ : ℂ) : ℂ := ζ + ((φ - D * t : ℝ) : ℂ) * Complex.I

theorem shiftD_re (t φ : ℝ) (D : ℕ) (ζ : ℂ) : (shiftD t φ D ζ).re = ζ.re := by simp [shiftD]

theorem shiftD_im (t φ : ℝ) (D : ℕ) (ζ : ℂ) : (shiftD t φ D ζ).im = ζ.im + (φ - D * t) := by simp [shiftD]

section Est
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)]

/-- **(P1), Proposition 3.2.**  Let p_D = AB/(h_0h_D) with A = F_{0D}, B = F_{1,D+1} at w = ζ + iφ - Dη.  For every compact
subset K of the strip |Im ζ| < T without the lines Re ζ ∈ E and every ε > 0, the probability that |p_D(ζ) - 1| ≥ ε for some ζ ∈ K
tends to zero. -/
def EstP (P : ∀ L, Measure (Ω L)) (t φ T : ℝ) (E : Set ℝ) (h : ℕ → ℕ → ℂ → ℂ) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) (D : ℕ) : Prop :=
  ProbZero P (offLines T E) fun L ω ζ => quot (fun w => h L 0 w * h L D w) (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ) - 1

/-- **(P2), the estimate before (3.14).**  With the notation of `EstP`, the supremum over ζ ∈ K of the means
E_L|p_D((B'/B - A'/A)/(2N_L) - d(ζ))| tends to zero, where p_D(B'/B - A'/A) stands for (AB' - A'B)/(h_0h_D). -/
def EstDer (P : ∀ L, Measure (Ω L)) (t φ T : ℝ) (E : Set ℝ) (h : ℕ → ℕ → ℂ → ℂ) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) (D : ℕ)
    (N : ℕ → ℕ) (d : ℂ → ℂ) : Prop :=
  MeanZero P (offLines T E) fun L ω ζ =>
    wron (fun w => h L 0 w * h L D w) (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ) / (2 * (N L : ℂ)) -
      quot (fun w => h L 0 w * h L D w) (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ) * d ζ

/-- The premises of Section 3.2 for the dimension D, with the function d = d_D: (P1), (P2) with d holomorphic on the strip
|Im ζ| < T without the lines Re ζ ∈ E, and (P3), the boundary values Im d_D(x) = πf_D(x) for the real x ∉ E. -/
structure SecEst (P : ∀ L, Measure (Ω L)) (t φ T : ℝ) (E : Set ℝ) (h : ℕ → ℕ → ℂ → ℂ) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) (N : ℕ → ℕ)
    (D : ℕ) (f : ℝ → ℝ) (d : ℂ → ℂ) : Prop where
  p1 : EstP P t φ T E h F D
  hol : DifferentiableOn ℂ d (offLines T E)
  p2 : EstDer P t φ T E h F D N d
  p3 : ∀ x : ℝ, x ∉ E → (d x).im = π * f x

variable [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} [∀ L, IsProbabilityMeasure (P L)]
  {s c : ℂ → ℂ} {t φ T : ℝ} {ε : ℂ} {E : Set ℝ} {Q : ∀ L, Ω L → ℂ → ℂ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {d : ℂ → ℂ} {D : ℕ}

/-- 𝗌(u_0) = 𝗌(v) as a function of ζ, v = (ζ + iφ - Dη)/2. -/
def edge0 (s : ℂ → ℂ) (t φ : ℝ) (D : ℕ) (ζ : ℂ) : ℂ := s (shiftD t φ D ζ / 2)

/-- 𝗌(u_D) = 𝗌(v + Dη) as a function of ζ. -/
def edgeD (s : ℂ → ℂ) (t φ : ℝ) (D : ℕ) (ζ : ℂ) : ℂ := s (shiftD t φ D ζ / 2 + D * (t * Complex.I))

/-- The boundary factors of h_0h_D as a function of ζ: h_0h_D = c_0c_D(𝗌(u_0)𝗌(u_D))^{rL}. -/
def c0D (e : Ends) (s c : ℂ → ℂ) (t φ : ℝ) (D : ℕ) (ζ : ℂ) : ℂ :=
  e.c₀ s c (t * Complex.I) 0 (shiftD t φ D ζ) * e.c₀ s c (t * Complex.I) D (shiftD t φ D ζ)

/-- The two edges: 𝗌(u_0), 𝗌(u_D) are holomorphic and have no zeros in the strip, and |𝗌(u_0)| at x + iy is |𝗌(u_D)| at x - iy. -/
theorem edges_row {Q : ℂ → ℂ} (hs : Differentiable ℂ s) (G : MidGeo s c t φ ε E Q)
    (hsT : ∀ ζ ∈ Smooth.strip T, s (shiftD t φ D ζ / 2) ≠ 0) :
    Differentiable ℂ (edge0 s t φ D) ∧ Differentiable ℂ (edgeD s t φ D) ∧ (∀ ζ ∈ Smooth.strip T, edge0 s t φ D ζ ≠ 0) ∧
      (∀ ζ ∈ Smooth.strip T, edgeD s t φ D ζ ≠ 0) ∧ ∀ ζ, ‖edge0 s t φ D ζ‖ = ‖edgeD s t φ D (conj ζ)‖ := by
  have hsym : ∀ ζ, ‖edge0 s t φ D ζ‖ = ‖edgeD s t φ D (conj ζ)‖ := fun ζ => by
    have h1 : conj (shiftD t φ D ζ / 2) = shiftD t φ D (conj ζ) / 2 + D * (t * Complex.I) - φ * Complex.I := by
      unfold shiftD
      rw [map_div₀, map_add, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    unfold edge0 edgeD
    rw [← Complex.norm_conj, G.sym.sc, h1, G.sym.st, norm_mul, G.sym.norm_eps, one_mul]
  have n0 : ∀ ζ ∈ Smooth.strip T, edge0 s t φ D ζ ≠ 0 := hsT
  refine ⟨hs.comp (by unfold shiftD; fun_prop : Differentiable ℂ fun ζ : ℂ => shiftD t φ D ζ / 2),
    hs.comp (by unfold shiftD; fun_prop : Differentiable ℂ fun ζ : ℂ => shiftD t φ D ζ / 2 + D * (t * Complex.I)), n0,
    fun ζ hζ => ?_, hsym⟩
  have h1 := hsym (conj ζ)
  rw [Complex.conj_conj] at h1
  refine norm_ne_zero_iff.1 (h1 ▸ norm_ne_zero_iff.2 (n0 _ ?_))
  change |(conj ζ).im| < T
  rw [Complex.conj_im, abs_neg]; exact hζ

/-- (P1) and (P2) in the variable ζ, for A = F_{0D} and B = F_{1,D+1} at w = ζ + iφ - Dη. -/
theorem twoEst_row (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (e : Ends) {Q₀ : ℂ → ℂ} (G : MidGeo s c t φ ε E Q₀)
    (hF : ∀ L ω, HolExt (e.h s c (t * Complex.I) L) (Q L ω) t E (F L ω)) (hD : 0 < D)
    (hP1 : EstP P t φ T E (fun L => e.h s c (t * Complex.I) L) F D)
    (hP2 : EstDer P t φ T E (fun L => e.h s c (t * Complex.I) L) F D (fun L => e.r * L) d) :
    DifferentiableOn ℂ (c0D e s c t φ D) (offLines T E) ∧ (∀ ζ ∈ offLines T E, c0D e s c t φ D ζ ≠ 0) ∧
      (∀ L ω, DifferentiableOn ℂ (fun ζ => F L ω 0 D (shiftD t φ D ζ)) (offLines T E)) ∧
      (∀ L ω, DifferentiableOn ℂ (fun ζ => F L ω 1 (D+1) (shiftD t φ D ζ)) (offLines T E)) ∧
      TwoEst P (offLines T E) (fun L => e.r * L) (c0D e s c t φ D) (fun ζ => edge0 s t φ D ζ * edgeD s t φ D ζ) d
        (fun L ω ζ => F L ω 0 D (shiftD t φ D ζ)) fun L ω ζ => F L ω 1 (D+1) (shiftD t φ D ζ) := by
  have hη : conj ((t : ℂ) * Complex.I) = -(t * Complex.I) := by rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have m1 : MapsTo (shiftD t φ D) (offLines T E) {w | w.re ∉ E} := fun ζ hζ => by
    change (shiftD t φ D ζ).re ∉ E
    rw [shiftD_re]; exact hζ.2
  have c1 := fun j => c₀_good e hs hc (G.sym.s_im hη) (U := {w | w.re ∉ E}) (fun w hw => G.reg w hw) j
  have da : DifferentiableOn ℂ (shiftD t φ D) (offLines T E) := by unfold shiftD; fun_prop
  have eH : ∀ L ζ, e.h s c (t * Complex.I) L 0 (shiftD t φ D ζ) * e.h s c (t * Complex.I) L D (shiftD t φ D ζ) =
      c0D e s c t φ D ζ * (edge0 s t φ D ζ * edgeD s t φ D ζ) ^ (e.r * L) := fun L ζ => by
    rw [e.h_eq, e.h_eq, Nat.cast_zero, zero_mul, add_zero, mul_pow]
    unfold c0D edge0 edgeD
    ring
  have q1 : ∀ L ω ζ, quot (fun w => e.h s c (t * Complex.I) L 0 w * e.h s c (t * Complex.I) L D w) (F L ω 0 D) (F L ω 1 (D+1))
      (shiftD t φ D ζ) = quot (fun ζ => c0D e s c t φ D ζ * (edge0 s t φ D ζ * edgeD s t φ D ζ) ^ (e.r * L))
        (fun ζ => F L ω 0 D (shiftD t φ D ζ)) (fun ζ => F L ω 1 (D+1) (shiftD t φ D ζ)) ζ := fun L ω ζ => by
    unfold quot; beta_reduce; rw [← eH]
  have q2 : ∀ L ω ζ, wron (fun w => e.h s c (t * Complex.I) L 0 w * e.h s c (t * Complex.I) L D w) (F L ω 0 D) (F L ω 1 (D+1))
      (shiftD t φ D ζ) = wron (fun ζ => c0D e s c t φ D ζ * (edge0 s t φ D ζ * edgeD s t φ D ζ) ^ (e.r * L))
        (fun ζ => F L ω 0 D (shiftD t φ D ζ)) (fun ζ => F L ω 1 (D+1) (shiftD t φ D ζ)) ζ := fun L ω ζ => by
    have e1 : ∀ f : ℂ → ℂ, deriv (fun ζ => f (shiftD t φ D ζ)) ζ = deriv f (shiftD t φ D ζ) := fun f => by
      unfold shiftD; exact deriv_comp_add_const _ _ _
    unfold wron; beta_reduce; rw [← eH, e1, e1]
  refine ⟨((c1 0).2.comp da m1).mul ((c1 D).2.comp da m1), fun ζ hζ => mul_ne_zero ((c1 0).1 _ (m1 hζ)) ((c1 D).1 _ (m1 hζ)),
    fun L ω => ((hF L ω).hol 0 D hD).comp da m1, fun L ω => ((hF L ω).hol 1 (D+1) (by omega)).comp da m1, ⟨?_, ?_⟩⟩
  · refine fun K hK hKU δ hδ => (hP1 K hK hKU δ hδ).congr fun L => congrArg (P L) (Set.ext fun ω => ?_)
    refine exists_congr fun ζ => and_congr_right fun _ => ?_
    beta_reduce
    rw [q1]
  · refine fun K hK hKU => (hP2 K hK hKU).congr fun L => iSup_congr fun ζ => iSup_congr fun _ => lintegral_congr fun ω => ?_
    beta_reduce
    rw [q1, q2]

section Row
variable (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (e : Ends) (he : UnitTwist e) (hT : 0 < T)
  (hQ : ∀ L ω, MidGeo s c t φ ε E (Q L ω)) (hF : ∀ L ω, HolExt (e.h s c (t * Complex.I) L) (Q L ω) t E (F L ω)) (hD : 0 < D)
  (hd : DifferentiableOn ℂ d (offLines T E)) (hsT : ∀ ζ ∈ Smooth.strip T, s (shiftD t φ D ζ / 2) ≠ 0)
  (hP1 : EstP P t φ T E (fun L => e.h s c (t * Complex.I) L) F D)
  (hP2 : EstDer P t φ T E (fun L => e.h s c (t * Complex.I) L) F D (fun L => e.r * L) d)
include hs hc he hT hQ hF hD hd hsT hP1 hP2

omit he in
/-- **(3.14).**  Let A = F_{0D}, B = F_{1,D+1} at w = ζ + iφ - Dη and G_D(ζ) = 𝗌(v)𝗌(v+Dη), v = w/2.  By (P1) and (P2), in
probability and uniformly on compact subsets of the strip |Im ζ| < T without the excluded lines, A and B have no zeros,
B'/(rLB) → G_D'/(2G_D) + d and A'/(rLA) → G_D'/(2G_D) - d. -/
theorem eq_314 {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines T E) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => P L {ω | ¬ ∀ ζ ∈ K, F L ω 0 D (shiftD t φ D ζ) ≠ 0 ∧ F L ω 1 (D+1) (shiftD t φ D ζ) ≠ 0 ∧
      ‖logDeriv (F L ω 1 (D+1)) (shiftD t φ D ζ) / (e.r * L : ℕ) -
        (logDeriv (fun ζ => edge0 s t φ D ζ * edgeD s t φ D ζ) ζ / 2 + d ζ)‖ < δ ∧
      ‖logDeriv (F L ω 0 D) (shiftD t φ D ζ) / (e.r * L : ℕ) -
        (logDeriv (fun ζ => edge0 s t φ D ζ * edgeD s t φ D ζ) ζ / 2 - d ζ)‖ < δ}) atTop (𝓝 0) := by
  obtain ⟨ω₀, -⟩ := exists_outside (P := P 0) (S := ∅) (by simp)
  have G := hQ 0 ω₀
  obtain ⟨a1, a2, a3, a4, -⟩ := edges_row hs G hsT
  obtain ⟨b1, b2, b3, b4, b5⟩ := twoEst_row hs hc e G hF hD hP1 hP2
  have hsub := offLines_sub T E
  have hG : DifferentiableOn ℂ (fun ζ => edge0 s t φ D ζ * edgeD s t φ D ζ) (offLines T E) := (a1.mul a2).differentiableOn
  have h1 := split_prob (offLines_open T G.closed) b1 b2 hG
    (fun ζ hζ => mul_ne_zero (a3 ζ (hsub hζ)) (a4 ζ (hsub hζ))) hd e.tendsto_rL b3 b4 b5 hK hKU hδ
  have e1 : ∀ (f : ℂ → ℂ) ζ, logDeriv (fun ζ => f (shiftD t φ D ζ)) ζ = logDeriv f (shiftD t φ D ζ) := fun f ζ => by
    rw [logDeriv_apply, logDeriv_apply]
    unfold shiftD
    rw [deriv_comp_add_const]
  simpa only [e1] using h1

/-- (3.15) with the function I_D of the text, and d imaginary for y = 0, x ∉ E. -/
theorem limit_ID : (∀ x : ℝ, x ∉ E → (d x).re = 0) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ offLines T E → ∀ δ : ℝ, 0 < δ → Tendsto (fun L => P L {ω | ¬ ∀ ζ ∈ K,
      (F L ω 0 D (shiftD t φ D ζ) ≠ 0 ∧ |lg ((e.r * L : ℕ) : ℝ) (F L ω 0 D (shiftD t φ D ζ)) -
        (Real.log ‖edge0 s t φ D ζ‖ + ID (edge0 s t φ D) (edgeD s t φ D) d ζ)| < δ) ∧
      (F L ω 1 (D+1) (shiftD t φ D ζ) ≠ 0 ∧ |lg ((e.r * L : ℕ) : ℝ) (F L ω 1 (D+1) (shiftD t φ D ζ)) -
        (Real.log ‖edgeD s t φ D ζ‖ - ID (edge0 s t φ D) (edgeD s t φ D) d ζ)| < δ)}) atTop (𝓝 0) := by
  obtain ⟨ω₀, -⟩ := exists_outside (P := P 0) (S := ∅) (by simp)
  have G := hQ 0 ω₀
  obtain ⟨a1, a2, a3, a4, -⟩ := edges_row hs G hsT
  obtain ⟨b1, b2, b3, b4, b5⟩ := twoEst_row hs hc e G hF hD hP1 hP2
  have hsub := offLines_sub T E
  refine limitAB_unif hT G.closed b1 b2 a1.differentiableOn (fun ζ hζ => a3 ζ (hsub hζ)) a2.differentiableOn
    (fun ζ hζ => a4 ζ (hsub hζ)) hd e.tendsto_rL b3 b4 b5 fun L ω x hx => ?_
  refine (hQ L ω).norm_mid e he L D (open_off G.closed) ((hF L ω).contExt fun a ha => ?_) ?_ ?_
  · unfold arcsAB at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hD
    · change 1 < D + 1; omega
  · change (shiftD t φ D (x:ℂ)).re ∉ E
    rw [shiftD_re]; simpa using hx
  · rw [shiftD_im, Complex.ofReal_im, zero_add]

/-- **(3.15).**  With H_0 = log|𝗌(u_0)|, H_D = log|𝗌(u_D)| and I_D(x,y) = (H_D - H_0)/2 + ∫_0^y Im d(x+ih) dh, by (P1), (P2) and
the conjugation symmetry of the roots: in probability and uniformly on compact subsets of the strip without the excluded lines, A
and B have no zeros, (rL)⁻¹ log|A| → H_0 + I_D and (rL)⁻¹ log|B| → H_D - I_D. -/
theorem eq_315 {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines T E) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => P L {ω | ¬ ∀ ζ ∈ K,
      (F L ω 0 D (shiftD t φ D ζ) ≠ 0 ∧ |lg ((e.r * L : ℕ) : ℝ) (F L ω 0 D (shiftD t φ D ζ)) -
        (Real.log ‖edge0 s t φ D ζ‖ + ID (edge0 s t φ D) (edgeD s t φ D) d ζ)| < δ) ∧
      (F L ω 1 (D+1) (shiftD t φ D ζ) ≠ 0 ∧ |lg ((e.r * L : ℕ) : ℝ) (F L ω 1 (D+1) (shiftD t φ D ζ)) -
        (Real.log ‖edgeD s t φ D ζ‖ - ID (edge0 s t φ D) (edgeD s t φ D) d ζ)| < δ)}) atTop (𝓝 0) :=
  (limit_ID hs hc e he hT hQ hF hD hd hsT hP1 hP2).2 K hK hKU δ hδ

/-- **(3.16).**  On the strip without the excluded lines the function I_D is harmonic, zero for y = 0 and odd in y, and for x ∉ E
d_D(x) is imaginary and ∂_yI_D(x,0) = Im d_D(x) + ∂_yH_D(x,0). -/
theorem eq_316 : (∀ x : ℝ, x ∉ E → (d x).re = 0) ∧ HarmonicOnNhd (ID (edge0 s t φ D) (edgeD s t φ D) d) (offLines T E) ∧
    (∀ x : ℝ, x ∉ E → ID (edge0 s t φ D) (edgeD s t φ D) d x = 0) ∧
    (∀ ζ ∈ offLines T E, ID (edge0 s t φ D) (edgeD s t φ D) d (conj ζ) = -ID (edge0 s t φ D) (edgeD s t φ D) d ζ) ∧
    ∀ x : ℝ, x ∉ E → ∀ e' : ℝ, HasDerivAt (fun y : ℝ => Real.log ‖edgeD s t φ D (x + y * Complex.I)‖) e' 0 →
      HasDerivAt (fun y : ℝ => ID (edge0 s t φ D) (edgeD s t φ D) d (x + y * Complex.I)) ((d x).im + e') 0 := by
  obtain ⟨ω₀, -⟩ := exists_outside (P := P 0) (S := ∅) (by simp)
  obtain ⟨a1, a2, a3, a4, a5⟩ := edges_row hs (hQ 0 ω₀) hsT
  have hsub := offLines_sub T E
  have h0 := (limit_ID hs hc e he hT hQ hF hD hd hsT hP1 hP2).1
  exact ⟨h0, ID_spec hT (hQ 0 ω₀).closed a1.differentiableOn (fun ζ hζ => a3 ζ (hsub hζ)) a2.differentiableOn
    (fun ζ hζ => a4 ζ (hsub hζ)) (fun ζ _ => a5 ζ) hd h0⟩

/-- (3.15) for F_{0D} and F_{1,D+1} with any function I that is harmonic on the strip without the excluded lines, zero for y = 0,
and has the normal derivative Im d(x) + ∂_y log|𝗌(u_D)| there, x ∉ E. -/
theorem limit_row {I : ℂ → ℝ} (i1 : HarmonicOnNhd I (offLines T E)) (i2 : ∀ x : ℝ, x ∉ E → I x = 0) {e' : ℝ → ℝ}
    (he' : ∀ x : ℝ, x ∉ E →
      HasDerivAt (fun y : ℝ => Real.log ‖s (shiftD t φ D (x + y * Complex.I) / 2 + D * (t * Complex.I))‖) (e' x) 0)
    (i3 : ∀ x : ℝ, x ∉ E → HasDerivAt (fun y : ℝ => I (x + y * Complex.I)) ((d x).im + e' x) 0) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ offLines T E → ∀ δ : ℝ, 0 < δ → Tendsto (fun L => P L {ω | ¬ ∀ ζ ∈ K,
      (F L ω 0 D (shiftD t φ D ζ) ≠ 0 ∧ |lg ((e.r * L : ℕ) : ℝ) (F L ω 0 D (shiftD t φ D ζ)) -
        (Real.log ‖s (shiftD t φ D ζ / 2)‖ + I ζ)| < δ) ∧
      (F L ω 1 (D+1) (shiftD t φ D ζ) ≠ 0 ∧ |lg ((e.r * L : ℕ) : ℝ) (F L ω 1 (D+1) (shiftD t φ D ζ)) -
        (Real.log ‖s (shiftD t φ D ζ / 2 + D * (t * Complex.I))‖ - I ζ)| < δ)}) atTop (𝓝 0) := by
  obtain ⟨ω₀, -⟩ := exists_outside (P := P 0) (S := ∅) (by simp)
  obtain ⟨a1, a2, a3, a4, a5⟩ := edges_row hs (hQ 0 ω₀) hsT
  obtain ⟨h0, key⟩ := limit_ID hs hc e he hT hQ hF hD hd hsT hP1 hP2
  intro K hK hKU δ hδ
  have hsub := offLines_sub T E
  have h2 : ∀ ζ ∈ K, I ζ = ID (edge0 s t φ D) (edgeD s t φ D) d ζ := fun ζ hζ =>
    ID_unique hT (hQ 0 ω₀).closed a1.differentiableOn (fun ζ hζ => a3 ζ (hsub hζ)) a2.differentiableOn
      (fun ζ hζ => a4 ζ (hsub hζ)) (fun ζ _ => a5 ζ) hd h0 i1 i2 he' i3 (hKU hζ)
  refine (key K hK hKU δ hδ).congr fun L => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  refine not_congr (forall₂_congr fun ζ hζ => ?_)
  rw [← h2 ζ hζ]
  exact Iff.rfl

end Row

end Est

/-! ### Convergence in measure -/

section Area
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
  [∀ L, IsProbabilityMeasure (P L)] {μ : Measure (ℝ × ℝ)} [IsFiniteMeasureOnCompacts μ]

/-- Let K be compact and let V contain almost every point of K.  If for every compact subset K' of K ∩ V the probability that the
exceptional set meets K' tends to zero, then the mean area of the exceptional set in K tends to zero. -/
theorem area_small {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKV : μ (K \ V) = 0)
    {S S' : ∀ L, Ω L → Set (ℝ × ℝ)} (hS : ∀ L ω, ∀ᵐ p ∂μ, p ∈ S L ω → p ∈ K ∧ p ∈ S' L ω)
    (h : ∀ K' : Set (ℝ × ℝ), IsCompact K' → K' ⊆ K ∩ V → Tendsto (fun L => P L {ω | ∃ p ∈ K', p ∈ S' L ω}) atTop (𝓝 0)) :
    Tendsto (fun L => ∫⁻ ω, μ (S L ω) ∂P L) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hfin : μ (K ∩ V) ≠ ⊤ := ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left)
  haveI : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  obtain ⟨K', k1, k2, k3⟩ := (hK.measurableSet.inter hV).exists_isCompact_sdiff_lt hfin (ENNReal.half_pos hε.ne').ne'
  have b : ∀ L ω, μ (S L ω) ≤ {ω | ∃ p ∈ K', p ∈ S' L ω}.indicator (fun _ => μ K) ω + ε/2 := by
    intro L ω
    by_cases hω : ω ∈ {ω | ∃ p ∈ K', p ∈ S' L ω}
    · rw [indicator_of_mem hω]
      exact le_add_right (measure_mono_ae ((hS L ω).mono fun p hp h1 => (hp h1).1))
    · rw [indicator_of_notMem hω, zero_add]
      calc μ (S L ω) ≤ μ (((K ∩ V) \ K') ∪ (K \ V)) := measure_mono_ae ((hS L ω).mono fun p hp h1 => by
            obtain ⟨h2, h3⟩ := hp h1
            by_cases h4 : p ∈ V
            · exact .inl ⟨⟨h2, h4⟩, fun h5 => hω ⟨p, h5, h3⟩⟩
            · exact .inr ⟨h2, h4⟩)
        _ ≤ μ ((K ∩ V) \ K') + μ (K \ V) := measure_union_le _ _
        _ ≤ ε/2 := by rw [hKV, add_zero]; exact k3.le
  have ht : Tendsto (fun L => μ K * P L {ω | ∃ p ∈ K', p ∈ S' L ω}) atTop (𝓝 (μ K * 0)) :=
    ENNReal.Tendsto.const_mul (h K' k2 k1) (.inr hK.measure_lt_top.ne)
  rw [mul_zero] at ht
  filter_upwards [ENNReal.tendsto_nhds_zero.1 ht (ε/2) (ENNReal.half_pos hε.ne')] with L hL
  calc ∫⁻ ω, μ (S L ω) ∂P L ≤ ∫⁻ ω, ({ω | ∃ p ∈ K', p ∈ S' L ω}.indicator (fun _ => μ K) ω + ε/2) ∂P L := lintegral_mono (b L)
    _ = μ K * P L {ω | ∃ p ∈ K', p ∈ S' L ω} + ε/2 := by
      rw [lintegral_add_right _ measurable_const, lintegral_indicator_const MeasurableSet.of_discrete, lintegral_const,
        measure_univ, mul_one]
    _ ≤ ε/2 + ε/2 := by gcongr
    _ = ε := ENNReal.add_halves ε

/-- The step from uniform convergence of the normalized logarithms of g on compact subsets of V to convergence in measure for
f = kg, where k does not depend on the length and has no zeros on V. -/
theorem fail_area {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKV : μ (K \ V) = 0)
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {k : ℝ × ℝ → ℂ} (hk : ContinuousOn k V) (hk0 : ∀ p ∈ V, k p ≠ 0)
    {f g : ∀ L, Ω L → ℝ × ℝ → ℂ} (hfg : ∀ L ω, ∀ᵐ p ∂μ, p ∈ V → f L ω p = k p * g L ω p) {ψ : ℝ × ℝ → ℝ}
    (hg : ∀ K' : Set (ℝ × ℝ), IsCompact K' → K' ⊆ V → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun L => P L {ω | ¬ ∀ p ∈ K', g L ω p ≠ 0 ∧ |lg (N L) (g L ω p) - ψ p| < δ}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => ∫⁻ ω, μ {p | p ∈ K ∧ ¬ (f L ω p ≠ 0 ∧ |lg (N L) (f L ω p) - ψ p| < ε)} ∂P L) atTop (𝓝 0) := by
  refine area_small hV hK hKV (S' := fun L ω => {p | ¬ (k p * g L ω p ≠ 0 ∧ |lg (N L) (k p * g L ω p) - ψ p| < ε)})
    (fun L ω => ?_) fun K' hK' hKV' => ?_
  · have h1 : ∀ᵐ p ∂μ, p ∉ K \ V := measure_eq_zero_iff_ae_notMem.1 hKV
    filter_upwards [h1, hfg L ω] with p h2 h3 h4
    have h5 : p ∈ V := by by_contra h6; exact h2 ⟨h4.1, h6⟩
    refine ⟨h4.1, ?_⟩
    have h6 := h4.2
    rw [h3 h5] at h6
    exact h6
  · have hKV2 : K' ⊆ V := hKV'.trans inter_subset_right
    have hc : ContinuousOn (fun p => Real.log ‖k p‖) K' :=
      ((hk.norm).log fun p hp => norm_ne_zero_iff.2 (hk0 p hp)).mono hKV2
    obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn hc
    refine prob_mono (hg K' hK' hKV2 (ε/2) (half_pos hε)) ?_
    filter_upwards [hN.eventually_gt_atTop (2 * C / ε), hN.eventually_gt_atTop 0] with L h1 h2 ω hω h3
    obtain ⟨p, hp, h4⟩ := hω
    refine h4 ?_
    obtain ⟨g0, g1⟩ := h3 p hp
    have k0 := hk0 p (hKV2 hp)
    refine ⟨mul_ne_zero k0 g0, ?_⟩
    rw [lg_mul k0 g0]
    have h5 : |lg (N L) (k p)| < ε/2 := by
      unfold lg
      rw [abs_div, abs_of_pos h2, div_lt_iff₀ h2]
      have h6 := hC p hp
      rw [Real.norm_eq_abs] at h6
      rw [div_lt_iff₀ hε] at h1
      linarith
    calc |lg (N L) (k p) + lg (N L) (g L ω p) - ψ p| = |lg (N L) (k p) + (lg (N L) (g L ω p) - ψ p)| := by rw [add_sub_assoc]
      _ ≤ |lg (N L) (k p)| + |lg (N L) (g L ω p) - ψ p| := abs_add_le _ _
      _ < ε := by linarith

end Area

/-! ### (3.15) for all segments, Δ ≥ 1 -/

section Axis
open Axis
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {Γ : Axis.Chars X μ}
  (h : Axis.Heights M Γ)
  {mX : Measure ℝ} [SFinite mX] [IsFiniteMeasureOnCompacts (mX.prod (volume : Measure ℝ))] {pr : ℝ → X}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
  [∀ L, IsProbabilityMeasure (P L)] {s c : ℂ → ℂ} {ε : ℂ} {E : Set ℝ} {Q : ∀ L, Ω L → ℂ → ℂ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}

/-- The normal derivative of the edge term for Δ ≥ 1 is πa_D. -/
theorem edge_axis (hU : ∀ (w : ℂ) (l : ℕ), Real.log ‖s (w/2 + l*(h.t * Complex.I))‖ = h.U (pr w.re) (w.im + 2*l*h.t)) {D : ℕ}
    (hD : 0 < D) (x : ℝ) : HasDerivAt (fun y : ℝ => Real.log ‖s (shiftD h.t 0 D (x + y * Complex.I) / 2 + D * (h.t * Complex.I))‖)
      (π * M.a D (pr x)) 0 := by
  have ht := h.t_pos
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  have h1 : 0 < (((n+1:ℕ):ℝ) * h.t) := by positivity
  have h2 := h.U_deriv (pr x) h1
  have h3 : M.a (n+1) = h.A (((n+1:ℕ):ℝ) * h.t) := by rw [h.A_row]
  rw [← h3] at h2
  have h4 : HasDerivAt (fun y : ℝ => h.U (pr x) (y + ((n+1:ℕ):ℝ) * h.t)) (π * M.a (n+1) (pr x)) 0 := by
    have h5 : HasDerivAt (h.U (pr x)) (π * M.a (n+1) (pr x)) (0 + ((n+1:ℕ):ℝ) * h.t) := by rwa [zero_add]
    exact h5.comp_add_const (0:ℝ) _
  refine h4.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [hU, shiftD_re, shiftD_im]
  congr 1
  · simp
  · simp; ring

/-- **(3.15) for Δ ≥ 1, from (P1), (P2) and (P3).**  Let the edge factors be those of (2.7), with real fields and |𝔱| = 1, let
the roots be invariant under conjugation, and let F_ij be the holomorphic functions given by the sums (2.8).  Let (P1), (P2) hold
for every D ≥ 2 on the strip |y| < t without the lines x ∈ E, with d_D holomorphic there and Im d_D(x) = πf_D(x) for x ∉ E.  Let
I_1 = 0, and for D ≥ 2 let I_D(x,y) be harmonic in the strip, zero for y = 0 and with the normal derivative π(f_D + a_D) there.
Then (3.15) holds for all segments (i,j) in measure. -/
theorem limitAB_of_est (hs : Differentiable ℂ s) (hc : Differentiable ℂ c)
    (hU : ∀ (w : ℂ) (l : ℕ), Real.log ‖s (w/2 + l*(h.t * Complex.I))‖ = h.U (pr w.re) (w.im + 2*l*h.t)) (hE0 : mX E = 0)
    (e : Ends) (he : UnitTwist e) (hQ : ∀ L ω, MidGeo s c h.t 0 ε E (Q L ω))
    (hF : ∀ L ω, HolExt (e.h s c (h.t * Complex.I) L) (Q L ω) h.t E (F L ω))
    (hsT : ∀ D : ℕ, 2 ≤ D → ∀ ζ ∈ Smooth.strip h.t, s (shiftD h.t 0 D ζ / 2) ≠ 0) {f : ℕ → X → ℝ} {d : ℕ → ℂ → ℂ}
    (h34 : ∀ D : ℕ, 2 ≤ D →
      SecEst P h.t 0 h.t E (fun L => e.h s c (h.t * Complex.I) L) F (fun L => e.r * L) D (fun x => f D (pr x)) (d D))
    {I : ℕ → X → ℝ → ℝ} (I1 : ∀ x y, I 1 x y = 0)
    (i1 : ∀ D : ℕ, 2 ≤ D → HarmonicOnNhd (fun w : ℂ => I D (pr w.re) w.im) {w | |w.im| < h.t})
    (i2 : ∀ D : ℕ, 2 ≤ D → ∀ x : ℝ, I D (pr x) 0 = 0)
    (i3 : ∀ D : ℕ, 2 ≤ D → ∀ x : ℝ, HasDerivAt (I D (pr x)) (π * (M.a D (pr x) + f D (pr x))) 0) :
    LimitAB h P I pr mX (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => fused (e.h s c (h.t * Complex.I) L) (Q L ω) h.t := by
  obtain ⟨ω₀, -⟩ := exists_outside (P := P 0) (S := ∅) (by simp)
  have G := hQ 0 ω₀
  have ht := h.t_pos
  have hη : conj ((h.t : ℂ) * Complex.I) = -(h.t * Complex.I) := by rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hN : Tendsto (fun L => ((e.r * L : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp e.tendsto_rL
  intro i j hij K hK hKt δ hδ
  -- the domain
  let V : Set (ℝ × ℝ) := {p | |p.2| < h.t ∧ p.1 ∉ E}
  have hVo : IsOpen V := (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
    (G.closed.isOpen_compl.preimage continuous_fst)
  have hKV : (mX.prod volume) (K \ V) = 0 := by
    refine measure_mono_null (t := E ×ˢ univ) (fun p hp => ⟨?_, mem_univ _⟩) ?_
    · by_contra h1; exact hp.2 ⟨hKt p hp.1, h1⟩
    · rw [Measure.prod_prod, hE0, zero_mul]
  let W : ℝ × ℝ → ℂ := fun p => wL (p.1, p.2 - (i+j)*h.t)
  have hW : Continuous W := by unfold W wL; fun_prop
  have Wre : ∀ p, (W p).re = p.1 := fun p => by simp [W, wL]
  have Wim : ∀ p, (W p).im = p.2 - (i+j)*h.t := fun p => by simp [W, wL]
  have Winj : Function.Injective W := fun p q hpq => by
    have h1 := congrArg Complex.re hpq
    have h2 := congrArg Complex.im hpq
    rw [Wre, Wre] at h1
    rw [Wim, Wim] at h2
    exact Prod.ext h1 (by linarith)
  have mW : MapsTo W V {w | w.re ∉ E} := fun p hp => by
    change (W p).re ∉ E
    rw [Wre]; exact hp.2
  have ae : ∀ L ω, ∀ᵐ p ∂(mX.prod volume), ∀ l : ℕ, Q L ω (W p + ((2*(l:ℝ) - 1) * h.t : ℝ) * Complex.I) ≠ 0 := fun L ω => by
    have h1 := ((countable_verts (hQ L ω).zeros h.t).preimage Winj).measure_zero (mX.prod volume)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with p hp
    exact not_not.1 hp
  rcases Nat.lt_or_ge (i+1) j with h1 | h1
  · -- the segments of length at least two
    obtain ⟨D, hD2, rfl⟩ : ∃ D, 2 ≤ D ∧ j = D + i := ⟨j - i, by omega, by omega⟩
    have hsub : D + i - i = D := by omega
    have f1 := fac_good e hs hc (G.sym.s_im hη) (U := {w | w.re ∉ E}) (fun w hw => G.reg w hw) i
    have eW : ∀ p, W p + 2*i*(h.t * Complex.I) = shiftD h.t 0 D (wL p) := fun p => by
      unfold W wL shiftD; push_cast; ring
    refine fail_area hVo.measurableSet hK hKV hN (k := fun p => Ang.Edge.fac s c (h.t * Complex.I) e i (W p))
      (f1.2.continuousOn.comp hW.continuousOn mW) (fun p hp => f1.1 _ (mW hp))
      (g := fun L ω p => F L ω 0 D (shiftD h.t 0 D (wL p))) (fun L ω => ?_) (fun K' hK' hKV' δ' hδ' => ?_) hδ
    · filter_upwards [ae L ω] with p hp hpV
      have h2 := (hF L ω).eq i (D+i) hij (W p) (mW hpV) hp
      have h3 := (hF L ω).shift (hQ L ω) hs hc e L i (show 0 < D by omega) (mW hpV)
      rw [zero_add] at h3
      rw [← eW p, ← h3, h2]
    · have hwc : Continuous wL := by unfold wL; fun_prop
      have hS := h34 D hD2
      have h2 := limit_row (P := P) (d := d D) hs hc e he ht hQ hF (show 0 < D by omega) hS.hol (hsT D hD2) hS.p1 hS.p2
        (I := fun w => I D (pr w.re) w.im) ((i1 D hD2).mono (offLines_sub h.t E)) (fun x _ => by simpa using i2 D hD2 x)
        (fun x _ => edge_axis h hU (show 0 < D by omega) x)
        (fun x hx => by
          have h3 := i3 D hD2 x
          rw [hS.p3 x hx]
          have h4 : (fun y : ℝ => I D (pr ((x:ℂ) + y * Complex.I).re) ((x:ℂ) + y * Complex.I).im) = I D (pr x) := by
            funext y; simp
          rw [h4]
          exact h3.congr_deriv (by ring))
        (wL '' K') (hK'.image hwc) (by
          rintro _ ⟨p, hp, rfl⟩
          have h3 := hKV' hp
          exact ⟨by simpa [wL] using h3.1, by simpa [wL] using h3.2⟩) δ' hδ'
      refine prob_mono h2 (Eventually.of_forall fun L ω hω h3 => hω fun p hp => ?_)
      obtain ⟨h4, -⟩ := h3 (wL p) (mem_image_of_mem _ hp)
      have h5 := hU (shiftD h.t 0 D (wL p)) 0
      rw [Nat.cast_zero, zero_mul, add_zero, shiftD_re, shiftD_im] at h5
      rw [h5] at h4
      have r1 : (wL p).re = p.1 := by simp [wL]
      have r2 : (wL p).im = p.2 := by simp [wL]
      rw [r1, r2, show p.2 + (0 - (D:ℝ) * h.t) + 2 * ((0:ℕ):ℝ) * h.t = p.2 + ((i:ℝ) - ((D+i:ℕ):ℝ)) * h.t by push_cast; ring] at h4
      rw [hsub]
      exact h4
  · -- the edges
    obtain rfl : j = i + 1 := by omega
    have c1 := c₀_good e hs hc (G.sym.s_im hη) (U := {w | w.re ∉ E}) (fun w hw => G.reg w hw) i
    refine fail_area hVo.measurableSet hK hKV hN (k := fun p => e.c₀ s c (h.t * Complex.I) i (W p))
      (c1.2.continuousOn.comp hW.continuousOn mW) (fun p hp => c1.1 _ (mW hp))
      (g := fun L ω p => s (W p / 2 + i * (h.t * Complex.I)) ^ (e.r * L)) (fun L ω => ?_) (fun K' hK' hKV' δ' hδ' => ?_) hδ
    · filter_upwards [ae L ω] with p hp hpV
      rw [← e.h_eq]
      exact Fu_succ hp i
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [e.tendsto_rL.eventually_gt_atTop 0] with L hL
      rw [eq_comm, measure_eq_zero_iff_ae_notMem]
      refine ae_of_all _ fun ω hω => hω fun p hp => ?_
      have hs0 : s (W p / 2 + i * (h.t * Complex.I)) ≠ 0 := (G.reg (W p) (mW (hKV' hp))).s_ne i
      refine ⟨pow_ne_zero _ hs0, ?_⟩
      have h2 : lg ((e.r * L : ℕ) : ℝ) (s (W p / 2 + i * (h.t * Complex.I)) ^ (e.r * L)) =
          Real.log ‖s (W p / 2 + i * (h.t * Complex.I))‖ := by
        unfold lg
        rw [norm_pow, Real.log_pow, mul_div_cancel_left₀]
        exact_mod_cast hL.ne'
      rw [h2, hU, Wre, Wim, show i + 1 - i = 1 by omega, I1, add_zero,
        show p.2 - ((i:ℝ) + ((i+1:ℕ):ℝ)) * h.t + 2 * i * h.t = p.2 + ((i:ℝ) - ((i+1:ℕ):ℝ)) * h.t by push_cast; ring, sub_self,
        abs_zero]
      exact hδ'

end Axis

#print axioms HolExt.shift
#print axioms eq_314
#print axioms eq_315
#print axioms eq_316
#print axioms limit_row
#print axioms fail_area
#print axioms limitAB_of_est
end XXZ.AnnalsGibbs.TBA.Inv
end
