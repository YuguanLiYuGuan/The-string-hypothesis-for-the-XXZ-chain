import Bridge.AngleCont
import Bridge.AxisSplitLimit
import Bridge.CluLink

/-! Thermal/04_inversion.tex:292–293. Compact sine parameters in
the argument of Bridge.AngleCont.caps_compact. Replace the strip
estimate by the actual sine operator and quotient estimates. -/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge
open StringsIX StringsIX.Resonance StringsIX.Resonance.Opp
open Inversion.Reorder Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Product Product.ScalarQuotient Resonance.Model
open Gibbs Gibbs.Bond Gibbs.Centered
open Step61.Site.Fusion.Spin.MetricForm.Line
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1350000
namespace AxPass

section
variable {T : Type} [TopologicalSpace T] [CompactSpace T] {M : ℕ}
variable {a x y b z Δ : T → ℝ}

theorem sine_caps_compact (M : ℕ) (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (h : ∀ s, |y s| < a s) (hne : ∀ s, Real.sin (x s/2) ≠ 0)
    (hp : ∀ s, Interior (M+1) (a s:ℂ)) :
    ∃ B K δ : ℝ, ∀ s, Caps (hp s) (Product.Sine.pt (M+1) (a s) (x s) (y s))
      (b s) (z s) (Δ s) B K δ := by
  let η : T → ℂ := fun s => a s
  let u : T → ℂ := fun s => Product.Sine.pt (M+1) (a s) (x s) (y s)
  have hη : Continuous η := by unfold η; fun_prop
  have hu : Continuous u := by unfold u Product.Sine.pt; fun_prop
  have hg : ∀ s, Spin.scalar (M+1) (η s) (u s) ≠ 0 :=
    fun s => (Product.Sine.pt_shifts (M+1) (a s) (y s) (hne s)).scalar_ne _
  obtain ⟨H,hH,hU⟩ := uniform_U (M:=M) (η:=η) (v:=u)
    (Product.Sine.local_bound (M:=M) ha hx hy h hne)
  obtain ⟨C, hC, hw⟩ := bounded_family (T := T) (ι := Fin (M+2) × Fin (M+2))
    (f := fun q s => Spin.wt (M+1) (η s) q.1.val / Spin.wt (M+1) (η s) q.2.val) fun q =>
      (wt_continuous hη hp (Nat.lt_succ_iff.1 q.1.isLt)).div (wt_continuous hη hp (Nat.lt_succ_iff.1 q.2.isLt))
        fun s => wt_ne_interior (hp s) (Nat.lt_succ_iff.1 q.2.isLt)
  obtain ⟨W₁, h1, hW₁⟩ := bounded_family fun i => unitLine_continuous hη hp i
  obtain ⟨W₂, h2, hW₂⟩ := bounded_family fun i => trWeight_continuous hη hp i
  obtain ⟨W₃, h3, hW₃⟩ := bounded_family (ι := (Opp.Aux (M+1) × Opp.Aux (M+1)) × Coord (M+1) × Coord (M+1))
    fun q => coeff_continuous hη hp q.1.1 q.1.2 q.2.1 q.2.2
  obtain ⟨W₄, h4, hW₄⟩ : ∃ W : ℝ, 0 < W ∧ ∀ (i j : Opp.Aux (M+1)) s, ‖derivPass (M+1) (η s) (u s) 0 1 i j‖ ≤ W := by
    choose W hW using fun q : Opp.Aux (M+1) × Opp.Aux (M+1) =>
      isCompact_univ.exists_bound_of_continuousOn (derivPass_continuous hη hu hg 1 q.1 q.2).continuousOn
    obtain ⟨B, hB⟩ := (Set.finite_range W).bddAbove
    exact ⟨max B 1, lt_max_of_lt_right one_pos, fun i j s => (hW (i, j) s (Set.mem_univ s)).trans
      ((hB (Set.mem_range_self (i, j))).trans (le_max_left _ _))⟩
  obtain ⟨J, hJ⟩ := Gibbs.Bond.compact_size hb hz hΔ
  obtain ⟨_, hρ⟩ := Gibbs.Bond.free_actual hb hz hΔ
  obtain ⟨W, g, hW, hg', hw'⟩ := Product.Sine.compact_decay (M:=M) ha hx hy h hne hρ
  let N : ℝ := Fintype.card (Opp.Aux (M+1))
  let N' : ℝ := Fintype.card (Coord (M+1) × Coord (M+1))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hN' : 0 ≤ N' := Nat.cast_nonneg _
  let R := C * H
  have hR : 0 < R := mul_pos hC hH
  have hpass : ∀ s (n : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Opp.Aux (M+1)), ‖pass0 (M+1) (η s) (u s) σ i j‖ ≤ R := fun s n σ i j =>
    Inversion.Reorder.Interior.norm_pair_of_U (d := bare (M+1) (η s) (u s)) (hp s) rfl σ (hU s n σ) hC.le
      (fun i j => hw (i, j) s) i j
  let Q := R * (N * (N * W₄)) * R
  have hQ : 0 ≤ Q := by positivity
  have hder : ∀ s (n : ℕ) (d : ℂ) (i j : Opp.Aux (M+1)), ‖derivPass (M+1) (η s) (u s) d n i j‖ ≤ (Q + R) * (1 + ‖d‖) * n := by
    intro s n d i j
    have h5 : siteBound (M+1) (η s) (u s) (Spin.scalar (M+1) (η s) (u s)) false R ≤ Q := by
      unfold siteBound Q
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hR.le) hR.le
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hW₄ j i s).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    rw [derivPass, error_sum]
    have h6 := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun k _ => Opp.site_bound (M := M+1) (η := η s) (u := u s)
      (G := Spin.scalar (M+1) (η s) (u s)) (r := false) (C := R)
      (fun n i j => by rw [← normal_P]; exact hpass s n _ i j) n d i j k)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    refine h6.trans ?_
    rw [mul_comm _ (n:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    nlinarith [norm_nonneg d, mul_nonneg hQ (norm_nonneg d)]
  have hcol : ∀ s (n : ℕ) (d : ℂ) (i : Opp.Aux (M+1)),
      ‖columnD (M+1) (η s) (u s) d n i‖ ≤ (N * (W₁ * (Q + R))) * (1 + ‖d‖) * n := fun s n d i =>
    (sum_smul_norm h1.le (fun j => hW₁ j s) fun j => hder s n d i j).trans (le_of_eq (by ring))
  have htr : ∀ s (n : ℕ) (d : ℂ),
      ‖Opp.traceD (hp s) (u s) d n‖ ≤ (N * (W₂ * (N * (W₁ * (Q + R))))) * (1 + ‖d‖) * n := fun s n d =>
    (sum_smul_norm h2.le (fun j => hW₂ j s) fun j => hcol s n d j).trans (le_of_eq (by ring))
  let V₁ := N * (W₁ * (Q + R))
  let V₂ := N * (W₂ * V₁)
  let V₃ := 2 * (N' * W₃) * W
  let V₄ := N * (W₂ * R)
  have k1 : 0 ≤ V₁ := by positivity
  have k2 : 0 ≤ V₂ := by positivity
  have k3 : 0 ≤ V₃ := by positivity
  have k4 : 0 ≤ V₄ := by positivity
  let B := W₁ + R + Q + V₁ + V₂ + V₃ + V₄
  have key : ∀ {V : ℝ} {n : ℕ} {d : ℂ}, V ≤ B → V * (1 + ‖d‖) * n ≤ B * (1 + ‖d‖) * n := fun hV => by gcongr
  refine ⟨B, cutConstant J, g, fun s => ⟨by positivity, cutConstant_pos J, hg', xxz_cut (hJ s), fun i => (hW₁ i s).trans ?_,
    fun n i => (sum_smul_norm h2.le (fun j => hW₂ j s) fun j => hpass s n _ j i).trans ?_,
    fun n i j => (hpass s n _ i j).trans ?_,
    fun n i j => ?_, fun n d i j => (hder s n d i j).trans (key ?_), fun n d i => (hcol s n d i).trans (key ?_),
    fun n d => (htr s n d).trans (key ?_)⟩⟩
  · linarith
  · change V₄ ≤ B; linarith
  · linarith
  · have h7 := rem_both (hp s) h3.le (fun i j a b => hW₃ ((i, j), (a, b)) s) (S := rootAt (b s) (z s) (Δ s))
      (σ := Product.order false n) (b := W * Real.exp (-g*n)) (by positivity) (hw' s s n false) i j
    refine (Both.of_add h7).le ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    change V₃ ≤ B; linarith
  · linarith
  · change V₁ ≤ B; linarith
  · change V₂ ≤ B; linarith

theorem sine_centre_continuous (M : ℕ) (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (h : ∀ s, |y s| < a s) (hne : ∀ s, Real.sin (x s/2) ≠ 0)
    (hp : ∀ s, Interior (M+1) (a s:ℂ)) :
    Continuous fun s => centre (hp s) (Product.Sine.pt (M+1) (a s) (x s) (y s))
      (b s) (Δ s) (z s) := by
  obtain ⟨B,K,δ,hc⟩ := sine_caps_compact M ha hx hy hb hz hΔ h hne hp
  obtain ⟨C,γ,hC,hγ,hB⟩ := compact_link_bulk hb hz hΔ Clu.bergamaschiChen
  obtain ⟨J,hJ⟩ := Gibbs.Bond.compact_size hb hz hΔ
  have hη : Continuous (fun s => (a s:ℂ)) := by fun_prop
  have hu : Continuous (fun s => Product.Sine.pt (M+1) (a s) (x s) (y s)) := by
    unfold Product.Sine.pt
    fun_prop
  have hg : ∀ s, Spin.scalar (M+1) (a s:ℂ) (Product.Sine.pt (M+1) (a s) (x s) (y s)) ≠ 0 :=
    fun s => (Product.Sine.pt_shifts (M+1) (a s) (y s) (hne s)).scalar_ne _
  have hl : Tendsto (fun n : ℕ => 2 * blockCost ((1 + cutConstant J) * incrementCost (M+1) B K δ) C γ δ / Real.sqrt n) atTop
      (𝓝 0) := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hU : TendstoUniformly (fun (n : ℕ) s => finiteMean (hp s) (b s) (z s) (Δ s) n (Product.Sine.pt (M+1) (a s) (x s) (y s)))
      (fun s => centre (hp s) (Product.Sine.pt (M+1) (a s) (x s) (y s)) (b s) (Δ s) (z s)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε he
    filter_upwards [eventually_gt_atTop 0, hl.eventually_lt_const he] with n hn hε s
    rw [dist_comm]
    exact (finite_error_bound (hc s) (hg s) hC hγ (hB s) (hJ s) hn).trans_lt hε
  exact hU.continuous (Frequently.of_forall fun n => finiteMean_continuous hη hu hg hp hb hz hΔ n)


end

/-- Joint continuity in Δ, b, z and ζ, within the physical region Δ > 1.
The subtype retains the proof argument of dSin. -/
theorem dSin_joint {Δ : Set.Ioi (1:ℝ)} {b z : ℝ} {ζ : ℂ} (D : ℕ)
    (hy : |ζ.im| < Real.arcosh Δ.val) (hx : Real.sin (ζ.re/2) ≠ 0) :
    ContinuousAt (fun p : Set.Ioi (1:ℝ) × ℝ × ℝ × ℂ =>
      dSin p.1.property p.2.1 p.2.2.1 D p.2.2.2) (Δ,b,z,ζ) := by
  let E := Set.Ioi (1:ℝ) × ℝ × ℝ × ℂ
  let t (p : E) := Real.arcosh p.1.val
  have ht : Continuous t := Real.continuousOn_arcosh.comp_continuous
    (continuous_subtype_val.comp continuous_fst) (fun p => (show 1 < p.1.val from p.1.property).le)
  let x (p : E) := p.2.2.2.re
  let y (p : E) := p.2.2.2.im
  have cx : Continuous x := by unfold x; fun_prop
  have cy : Continuous y := by unfold y; fun_prop
  have cn : Continuous fun p => Real.sin (x p/2) := by fun_prop
  have near : ∀ᶠ p : E in 𝓝 (Δ,b,z,ζ), |y p| < t p ∧ Real.sin (x p/2) ≠ 0 :=
    (cy.abs.continuousAt.eventually_lt ht.continuousAt hy).and (cn.continuousAt.eventually_ne hx)
  let : LocallyCompactSpace (Set.Ioi (1:ℝ)) := isOpen_Ioi.locallyCompactSpace
  obtain ⟨S,hS,hs,hK⟩ := LocallyCompactSpace.local_compact_nhds (Δ,b,z,ζ)
    {p:E | |y p| < t p ∧ Real.sin (x p/2) ≠ 0} near
  have hZ : CompactSpace S := isCompact_iff_compactSpace.mp hK
  have hc := sine_centre_continuous (T:=S) (D-2)
    (ht.comp continuous_subtype_val) (cx.comp continuous_subtype_val) (cy.comp continuous_subtype_val)
    (b:=fun p => p.1.2.1) (z:=fun p => p.1.2.2.1) (Δ:=fun p => p.1.1.val)
    (by fun_prop) (by fun_prop) (by fun_prop) (fun p => (hs p.property).1)
    (fun p => (hs p.property).2) (fun p => sine_interior (Real.arcosh_pos p.1.1.property) (D-2))
  apply ContinuousOn.continuousAt (s:=S) _ hS
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_const.mul hc

#print axioms sine_caps_compact
#print axioms sine_centre_continuous
#print axioms dSin_joint
end AxPass
end XXZ.AnnalsGibbs.TBA.Bridge
end
