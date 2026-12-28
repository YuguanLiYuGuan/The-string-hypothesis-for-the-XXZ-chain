import AnnalsGibbs.ClaudeTBAPlaneX
import AnnalsGibbs.ClaudeTBAEvenP
import AnnalsGibbs.ClaudeTBATiePV

/-!
Definition 1.1 for 1/2 < α < 1 in terms of the original Bethe roots.  By 02_spectrum.tex:262-284 the solution of the original
chain is Q̃(Ω - w) with Ω = iπ, so its roots are iπ - w̃ for the roots w̃ of the transformed chain.  Definition 1.1
(01_statement.tex:103-107) translates the angles by π and reverses the order, which is the map w̃ ↦ w̃ + iπ.  The equilibrium
densities are even and the angles of a string are symmetric, so the string measure (1.6) is invariant under w ↦ -w and the two
maps give the same limits.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open scoped LogQuad
open Axis Lim Plane Raw Asg

/-! ### The reflection w ↦ -w -/

/-- w ↦ -w on the roots; the two ends are exchanged. -/
def negP : ℂ ⊕ Bool → ℂ ⊕ Bool := Sum.map (fun w => -w) not

/-- w ↦ -w on the cylinder with its two ends. -/
def negCyl : Cyl → Cyl := Sum.map (fun p => (-p.1, -p.2)) not

theorem meas_negCyl : Measurable negCyl :=
  Measurable.sumMap (measurable_fst.neg.prodMk measurable_snd.neg) (measurable_of_finite _)

theorem cylP_neg (w : ℂ ⊕ Bool) : cylP (negP w) = negCyl (cylP w) := by
  rcases w with w | b
  · change (Sum.inl ((((-w).im : ℝ) : Circ), (-w).re) : Cyl) = Sum.inl (-((w.im : ℝ) : Circ), -w.re)
    rw [Complex.neg_im, Complex.neg_re, AddCircle.coe_neg]
  · rfl

/-- The point iπ - w is the translate by iπ of -w. -/
theorem shiftP_negP (w : ℂ) : shiftP (negP (.inl w)) = .inl ((π : ℝ) * Complex.I - w) := by
  change (Sum.inl (-w + (π : ℝ) * Complex.I) : ℂ ⊕ Bool) = _
  rw [neg_add_eq_sub]

open Classical in
/-- ζ ↦ ζ⁻¹ on the sphere. -/
def invFun : OnePoint ℂ → OnePoint ℂ
  | none => ((0:ℂ) : OnePoint ℂ)
  | some z => if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ)

theorem invFun_infty : invFun OnePoint.infty = ((0:ℂ) : OnePoint ℂ) := rfl

theorem invFun_zero : invFun ((0:ℂ) : OnePoint ℂ) = OnePoint.infty := ite_eq_left rfl

theorem invFun_coe {z : ℂ} (h : z ≠ 0) : invFun (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := ite_eq_right h

theorem invFun_cont : Continuous invFun := by
  rw [continuous_iff_continuousAt]
  intro p
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', invFun_infty]
    have h1 : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (coclosedCompact ℂ) (𝓝 ((0:ℂ) : OnePoint ℂ)) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact (OnePoint.continuous_coe.tendsto (0:ℂ)).comp tendsto_inv₀_cobounded
    refine h1.congr' ?_
    have h2 : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ 0 := by
      rw [coclosedCompact_eq_cocompact]
      exact (isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact
    filter_upwards [h2] with z hz
    exact (invFun_coe hz).symm
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    by_cases hz : z = 0
    · subst hz
      change Tendsto (invFun ∘ fun z : ℂ => (z : OnePoint ℂ)) (𝓝 0) (𝓝 (invFun ((0:ℂ) : OnePoint ℂ)))
      rw [invFun_zero, ← pure_sup_nhdsNE, tendsto_sup]
      refine ⟨?_, ?_⟩
      · rw [tendsto_pure_left]
        intro s hs
        change invFun ((0:ℂ) : OnePoint ℂ) ∈ s
        rw [invFun_zero]
        exact mem_of_mem_nhds hs
      · have h1 : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 OnePoint.infty) := by
          refine Tendsto.comp ?_ tendsto_inv₀_nhdsNE_zero
          rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
          exact tendsto_comap
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (invFun_coe hz).symm
    · have h1 : ContinuousAt (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) z :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with y hy
      exact (invFun_coe hy).symm

/-- ζ ↦ ζ⁻¹ on the sphere, as a continuous map. -/
def invS : C(OnePoint ℂ, OnePoint ℂ) := ⟨invFun, invFun_cont⟩

/-- In the coordinate ζ of the sphere the map w ↦ -w is ζ ↦ ζ⁻¹. -/
theorem zeta_neg (c : Cyl) : zeta (negCyl c) = invS (zeta c) := by
  rcases c with ⟨x, u⟩ | b
  · change ((zC (-x) (-u) : ℂ) : OnePoint ℂ) = invFun ((zC x u : ℂ) : OnePoint ℂ)
    have h0 : zC x u ≠ 0 := by rw [← norm_pos_iff, zC_norm]; exact Real.exp_pos _
    rw [invFun_coe h0]
    congr 1
    refine eq_inv_of_mul_eq_one_left ?_
    unfold zC
    rw [AddCircle.toCircle_neg, neg_neg, Circle.coe_inv, mul_mul_mul_comm, inv_mul_cancel₀ (Circle.coe_ne_zero _), mul_one,
      ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  · cases b
    · change ((0:ℂ) : OnePoint ℂ) = invFun OnePoint.infty
      rw [invFun_infty]
    · change OnePoint.infty = invFun ((0:ℂ) : OnePoint ℂ)
      rw [invFun_zero]

/-! ### The invariance of the string measure -/

variable {α : ℝ} {N : ℕ∞}

/-- With even densities the string measure is invariant under x ↦ -x. -/
theorem target_even {ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} (he : ∀ i : Sp N, ∀ x, spd ρ τ i.1 (-x) = spd ρ τ i.1 x) :
    (Plane.target α N ρ τ).map (fun p => (-p.1, p.2)) = Plane.target α N ρ τ := by
  unfold Plane.target
  rw [Asg.strT_map volume _ _ (fun i r => by fun_prop) (by fun_prop)]
  unfold strT
  congr 1
  funext i
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : (volume.withDensity fun x => ENNReal.ofReal (spd ρ τ i.1 x)).map Neg.neg =
      volume.withDensity fun x => ENNReal.ofReal (spd ρ τ i.1 x) := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs,
      ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs, ← lintegral_neg_eq_self]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ s
    · rw [indicator_of_mem h, indicator_of_mem (by change - -x ∈ s; rwa [neg_neg]), he]
    · rw [indicator_of_notMem h, indicator_of_notMem (by change ¬ - -x ∈ s; rwa [neg_neg])]
  conv_rhs => rw [← h1, Measure.map_map (by fun_prop) measurable_neg]
  rfl

/-- The equilibrium string measure of the table is invariant under w ↦ -w. -/
theorem targetE_neg (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) :
    ((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl)).map negCyl =
      (targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl) := by
  have hL := isLen_len h0 h1
  have hm : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  rw [targetE_small h1, Measure.map_map meas_negCyl hm]
  have h2 : Measurable fun p : ℝ × Circ => (-p.1, p.2) := by fun_prop
  have h3 : Measurable fun p : ℝ × Circ => (p.1, -p.2) := by fun_prop
  conv_rhs => rw [← target_even (spd_even hL b z), Measure.map_map hm h2, ← target_flip, Measure.map_map (hm.comp h2) h3]
  rfl

/-! ### The original roots -/

section Conv
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {n : ∀ L, Ω L → ℕ}

/-- If the normalized counting measures of the roots w̃ converge weakly in probability to the string measure (1.6), those of the
points -w̃ converge in the same sense to the same measure. -/
theorem weak_neg (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) {M : ℕ → ℕ} {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool}
    (hc : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (M L) (cylP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0))
    (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (M L) (cylP ∘ negP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0) := by
  have hf : ∀ g : C(OnePoint ℂ, ℝ), Measurable fun q => g (zeta q) := fun g => g.continuous.measurable.comp zeta_meas
  have e0 : ∀ ν : Measure Cyl, ∫ q, f (zeta q) ∂(ν.map negCyl) = ∫ q, (f.comp invS) (zeta q) ∂ν := fun ν => by
    rw [integral_map meas_negCyl.aemeasurable (hf f).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    change f (zeta (negCyl q)) = f (invS (zeta q))
    rw [zeta_neg]
  have e1 : ∀ L ω, ∫ q, f (zeta q) ∂(rootM (M L) (cylP ∘ negP ∘ r L ω)) =
      ∫ q, (f.comp invS) (zeta q) ∂(rootM (M L) (cylP ∘ r L ω)) := fun L ω => by
    rw [← e0, rootM_map _ _ meas_negCyl]
    congr 2
    funext i
    exact cylP_neg _
  have e2 : ∫ q, f (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl)) =
      ∫ q, (f.comp invS) (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl)) := by
    rw [← e0, targetE_neg h0 h1]
  simp only [e1, e2]
  exact hc (f.comp invS) hε

/-- **Theorem A(i) for 1/2 < α < 1, original roots.**  If at the transformed parameters (1-α, -b, z) the normalized counting
measures of the roots w̃ converge weakly in probability to the string measure (1.6), then those of the roots iπ - w̃ of the
original chain converge in the same sense to the string measure at (α, b, z) with the angles of Definition 1.1.  The points
w̃ + iπ of `strings_equilibrium` have the same limit. -/
theorem strings_original (h : 1/2 < α) (h1 : α < 1) (b z : ℝ) {M : ℕ → ℕ} {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool}
    (hc : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (M L) (cylP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE (1-α) (-b) z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0))
    (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (M L) (cylP ∘ shiftP ∘ negP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0) :=
  strings_equilibrium P h b z M (fun L ω => negP ∘ r L ω) (weak_neg (by linarith) (by linarith) (-b) z hc) f hε

/-- **Theorem A(ii) for 1/2 < α < 1, original roots.**  Under the same hypothesis the roots iπ - w̃ of the original chain form
strings with the lengths and angles of Definition 1.1 at α, and their centre measures have the densities of Definition 1.1 at
(α, b, z). -/
theorem assigned_original (e : Ends) (h : 1/2 < α) (h1 : α < 1) (b z : ℝ) {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool}
    (hc : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE (1-α) (-b) z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) :
    Assigned P e.r volume (fun i : Sp (rowsR α) => lenR α i.1) (fun i k => ((angleR α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoR α b z) (tauR α b z) i.1) (halfR e) fun L ω i => posP (shiftP (negP (r L ω i))) :=
  assigned_equilibrium e h h1 b z (r := fun L ω => negP ∘ r L ω)
    (weak_neg (by linarith) (by linarith) (-b) z hc)

end Conv

#print axioms strings_original
#print axioms assigned_original

end XXZ.AnnalsGibbs.TBA.Ang
end
