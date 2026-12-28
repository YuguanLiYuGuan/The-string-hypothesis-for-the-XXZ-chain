import AnnalsGibbs.ClaudeTBAMainHe

/-!
Theorem A(i), (ii) for 0 ≤ Δ < 1 in the coordinates of ℂ/2πiℤ: the weak convergence, the choice of strings, the Baxter
polynomial, and the translation of all roots by iπ, which is used for 1/2 < α < 1.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal NNReal

namespace XXZ.AnnalsGibbs.TBA.Main
namespace Regime
open Raw Axis Lim Asg Ang
open scoped LogQuad

/-! ### ℂ/2πiℤ on the sphere -/

/-- The points of ℂ/2πiℤ on the sphere. -/
def sphP (x : ℂ) : OnePoint ℂ := sphC (((x.im : ℝ) : Circ), x.re)

theorem sphP_cont : Continuous sphP := sphC_cont.comp
  (((AddCircle.continuous_mk' (2 * π)).comp Complex.continuous_im).prodMk Complex.continuous_re)

theorem sphP_open : IsOpenMap sphP := by
  have h1 : IsOpenMap fun q : ℝ × ℝ => (((q.2 : ℝ) : Circ), q.1) :=
    (QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id).comp (Homeomorph.prodComm ℝ ℝ).isOpenMap
  exact sphC_open.comp (h1.comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap)

theorem hyp_p (α : ℝ) : (hyperbolic α).p = ((2 * π : ℝ) : ℂ) * Complex.I := rfl

theorem hyp_re (α : ℝ) (x : ℂ) (k : ℤ) : (x + k * (hyperbolic α).p).re = x.re := by
  change (x + k * (((2 * π : ℝ) : ℂ) * Complex.I)).re = _; simp

theorem hyp_im (α : ℝ) (x : ℂ) (k : ℤ) : (x + k * (hyperbolic α).p).im = x.im + k * (2 * π) := by
  change (x + k * (((2 * π : ℝ) : ℂ) * Complex.I)).im = _; simp

theorem sphP_fib {α : ℝ} (x y : ℂ) (h : sphP x = sphP y) : ∃ k : ℤ, y = x + k * (hyperbolic α).p := by
  have h1 := Sum.inl_injective (zeta_inl (c := .inl (((x.im : ℝ) : Circ), x.re)) h)
  obtain ⟨k, hk⟩ := coe_eq (Prod.ext_iff.1 h1).1
  exact ⟨k, Complex.ext (by rw [hyp_re]; exact (Prod.ext_iff.1 h1).2.symm) (by rw [hyp_im]; exact hk.symm)⟩

theorem sphP_per (α : ℝ) (x : ℂ) : sphP (x + (hyperbolic α).p) = sphP x := by
  have h1 := hyp_re α x 1
  have h2 := hyp_im α x 1
  rw [Int.cast_one, one_mul] at h1 h2
  unfold sphP
  rw [h1, h2, coe_add_int]

/-! ### The Baxter polynomial -/

theorem Qplane_eq {α : ℝ} {m : ℕ} (r : Fin m → ℂ ⊕ Bool) : Qplane r = (hyperbolic α).Q r := by
  have h : ∀ (v : ℂ) (y : ℂ ⊕ Bool), facP v y =
      Sum.elim (fun x => (hyperbolic α).s ((v - x) / 2)) (fun e => (hyperbolic α).atE e v) y := by
    rintro v (x | a)
    · rfl
    · change Complex.exp (cond a (-1) 1 * (v / 2)) = Complex.exp (if a then -(v / 2) else v / 2)
      cases a <;> simp
  exact funext fun v => Finset.prod_congr rfl fun i _ => h v (r i)

/-! ### Theorem A(i) and (ii) -/

section Weak
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
  {ι : Type*} [Countable ι] {u : ι → ℕ} {θ : ι → ℕ → ℝ} {α : ℝ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} {ρ : ι → ℝ → ℝ}

/-- The coordinates (Im x mod 2π, Re x) of a point of ℂ/2πiℤ. -/
def coP (x : ℂ) : Cyl := .inl (((x.im : ℝ) : Circ), x.re)

theorem coP_meas : Measurable coP := measurable_inl.comp ((AddCircle.measurable_mk'.comp Complex.measurable_im).prodMk
  Complex.measurable_re)

theorem target_univ (α : ℝ) (u : ι → ℕ) (θ : ι → ℕ → ℝ) (ρ : ι → ℝ → ℝ) : (hyperbolic α).target u θ ρ =
    strT volume u (fun i k (x : ℝ) => (x:ℂ) + (θ i k : ℂ) * Complex.I) ρ := by
  rw [target_eq]; congr 1; exact Measure.restrict_univ

theorem target_coP (α : ℝ) (u : ι → ℕ) (θ : ι → ℕ → ℝ) (ρ : ι → ℝ → ℝ) : ((hyperbolic α).target u θ ρ).map coP =
    strT volume u (fun i k x => (Sum.inl (((θ i k : ℝ) : Circ), x) : Cyl)) ρ := by
  rw [target_univ, strT_map _ u _ (pt_meas θ) coP_meas]
  congr 1
  funext i k x
  change (Sum.inl ((((x + (θ i k : ℂ) * Complex.I).im : ℝ) : Circ), (x + (θ i k : ℂ) * Complex.I).re) : Cyl) = _
  simp

/-- (i) for 0 ≤ Δ < 1 from the weak convergence on the sphere. -/
theorem roots_plane (hD : Dn volume u ρ)
    (h : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P (L-2) {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ w (L-2) ω)) -
        ∫ q, f (zeta q) ∂(strT volume u (fun i k x => (Sum.inl (((θ i k : ℝ) : Circ), x) : Cyl)) ρ)|}) atTop (𝓝 0)) :
    (hyperbolic α).RootsConverge P e w ((hyperbolic α).target u θ ρ) := by
  haveI : IsFiniteMeasure ((hyperbolic α).target u θ ρ) := by rw [target_univ]; exact strT_finite hD (pt_meas θ)
  refine rootsConverge_of (R := hyperbolic α) sphP_cont sphP_open sphP_fib (ξ := fun i => zeta (cylP i)) (fun _ => rfl)
    (fun a x hx => ?_) fun f ε hε => ?_
  · cases zeta_inl (c := .inr a) hx
  · refine ((tendsto_add_atTop_iff_nat 2).2 (h f hε)).congr fun n => ?_
    have hm : Measurable fun q : Cyl => f (zeta q) := f.continuous.measurable.comp zeta_meas
    simp only [integral_rootM _ _ hm, e.toEnds_r, ← target_coP α, integral_map coP_meas.aemeasurable hm.aestronglyMeasurable]
    rfl

/-- (i) implies (ii) for 0 ≤ Δ < 1. -/
theorem strings_plane (hD : Dn volume u ρ) (h : (hyperbolic α).RootsConverge P e w ((hyperbolic α).target u θ ρ)) :
    ∃ S : ∀ n ω, Choice u (m n ω), (hyperbolic α).StringsCover P e w u θ ρ S := by
  haveI : IsFiniteMeasure (strP volume u (fun i k => ((θ i k : ℝ) : Circ)) ρ) :=
    strT_finite hD fun _ _ => measurable_id.prodMk measurable_const
  suffices h1 : _ by
    obtain ⟨S, hS⟩ := (assigned (P := fun L => P (L-2)) (n := fun L => m (L-2)) (e.toEnds 0).r_pos
      (rootsTo_P (strP volume u (fun i k => ((θ i k : ℝ) : Circ)) ρ) (r := fun L => w (L-2)) h1) hD
      (halfR_open (e.toEnds 0)) (halfR_null (e.toEnds 0))).strings
    exact cover_hyperbolic hS
  intro f ε hε
  refine (tendsto_add_atTop_iff_nat 2).1 ((sphere_of (R := hyperbolic α) sphP_cont (sphP_per α)
    (ξ := fun i => zeta (cylP i)) (fun _ => rfl) h f hε).congr fun n => ?_)
  have hm : Measurable fun q : Cyl => f (zeta q) := f.continuous.measurable.comp zeta_meas
  have hs : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  have e1 : (strP volume u (fun i k => ((θ i k : ℝ) : Circ)) ρ).map (fun p => (Sum.inl (p.2, p.1) : Cyl)) =
      ((hyperbolic α).target u θ ρ).map coP := by
    rw [target_coP]
    exact strT_map volume u ρ (pt := fun i k (x : ℝ) => (x, ((θ i k : ℝ) : Circ)))
      (fun i k => measurable_id.prodMk measurable_const) hs
  simp only [integral_rootM _ _ hm, e.toEnds_r, e1, integral_map coP_meas.aemeasurable hm.aestronglyMeasurable]
  rfl

theorem target_shift {α' : ℝ} {θ' : ι → ℕ → ℝ} (hθ : ∀ i k, θ i k = θ' i (u i + 1 - k) + π) :
    ((hyperbolic α').target u θ' ρ).map (fun x => x + π * Complex.I) = (hyperbolic α).target u θ ρ := by
  have hg : Measurable fun x : ℂ => x + π * Complex.I := by fun_prop
  rw [target_univ, target_univ, strT_map _ u _ (pt_meas θ') hg]
  unfold strT
  congr 1
  funext i
  rw [← Ang.sum_Icc_rev _ (u i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine congrArg (fun g : ℝ → ℂ => Measure.map g _) (funext fun x => ?_)
  beta_reduce
  rw [hθ i k]; push_cast; ring

/-- The translation of the finite roots by iπ. -/
def shiftPi : ℂ ⊕ Bool → ℂ ⊕ Bool := Sum.map (fun x => x + π * Complex.I) id

theorem per_two {F : ℂ → ℝ} (hp : ∀ x, F (x + (hyperbolic α).p) = F x) (x : ℂ) :
    F (x + π * Complex.I + π * Complex.I) = F x := by
  have e1 : x + π * Complex.I + π * Complex.I = x + (hyperbolic α).p := by rw [hyp_p]; push_cast; ring
  rw [e1, hp]

theorem sum_shift {F : ℂ → ℝ} (hp : ∀ x, F (x + (hyperbolic α).p) = F x) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) :
    ∑ i, Sum.elim (fun x => F (x + π * Complex.I)) (fun _ : Bool => 0) (shiftPi (r i)) = ∑ i, Sum.elim F (fun _ => 0) (r i) := by
  have e2 : ∀ y : ℂ ⊕ Bool, Sum.elim (fun x => F (x + π * Complex.I)) (fun _ => 0) (shiftPi y) = Sum.elim F (fun _ => 0) y := by
    rintro (x | a)
    · exact per_two hp x
    · rfl
  exact Finset.sum_congr rfl fun i _ => e2 (r i)

theorem integral_shift {F : ℂ → ℝ} (hp : ∀ x, F (x + (hyperbolic α).p) = F x) (α' : ℝ) (N : ℕ) {m : ℕ}
    (r : Fin m → ℂ ⊕ Bool) : ∫ x, F (x + π * Complex.I) ∂((hyperbolic α').rootMeasure N fun i => shiftPi (r i)) =
      ∫ x, F x ∂((hyperbolic α).rootMeasure N r) :=
  (integral_rootMeasure (R := hyperbolic α') N (fun i => shiftPi (r i)) fun x => F (x + π * Complex.I)).trans
    ((congrArg (fun s : ℝ => (N:ℝ)⁻¹ * s) (sum_shift hp r)).trans (integral_rootMeasure (R := hyperbolic α) N r F).symm)

theorem ends_shift {m : ℕ} (r : Fin m → ℂ ⊕ Bool) : {i | ∃ a, shiftPi (r i) = .inr a} = {i | ∃ a, r i = .inr a} := by
  have e2 : ∀ y : ℂ ⊕ Bool, (∃ a, shiftPi y = .inr a) ↔ ∃ a, y = .inr a := by
    rintro (x | a)
    · constructor <;> rintro ⟨a, h⟩ <;> cases h
    · exact Iff.rfl
  exact Set.ext fun i => e2 (r i)

/-- If the points w_i + iπ satisfy (i), so do the points w_i, with the angles translated by π and in reversed order. -/
theorem roots_shift {α' : ℝ} {θ' : ι → ℕ → ℝ} (hθ : ∀ i k, θ i k = θ' i (u i + 1 - k) + π)
    (h : (hyperbolic α').RootsConverge P e (fun n ω i => shiftPi (w n ω i)) ((hyperbolic α').target u θ' ρ)) :
    (hyperbolic α).RootsConverge P e w ((hyperbolic α).target u θ ρ) := by
  have hg : Continuous fun x : ℂ => x + π * Complex.I := by fun_prop
  have e1 := target_shift (α := α) (α' := α') (ρ := ρ) hθ
  constructor
  · intro F hF ⟨C, hC⟩ hp ε hε
    have hp' : ∀ x : ℂ, F (x + (hyperbolic α').p + π * Complex.I) = F (x + π * Complex.I) := fun x => by
      rw [add_right_comm]; exact hp _
    refine (h.weak (fun x => F (x + π * Complex.I)) (hF.comp hg) ⟨C, fun x => hC _⟩ hp' ε hε).congr fun n => ?_
    refine congrArg (P n) (Set.ext fun ω => ?_)
    have e2 : ∫ x, F x ∂((hyperbolic α).target u θ ρ) = ∫ x, F (x + π * Complex.I) ∂((hyperbolic α').target u θ' ρ) := by
      rw [← e1, integral_map hg.measurable.aemeasurable hF.aestronglyMeasurable]
    exact iff_of_eq (congrArg₂ (fun s s' : ℝ => ε ≤ |s - s'|) (integral_shift hp α' (e.r * (n+2)) (w n ω)) e2.symm)
  · intro ε hε
    refine (h.ends ε hε).congr fun n => ?_
    refine congrArg (P n) (Set.ext fun ω => ?_)
    exact iff_of_eq (congrArg (fun s : Set (Fin (m n ω)) => ε ≤ (s.ncard : ℝ) / (e.r * (n+2) : ℕ)) (ends_shift (w n ω)))

end Weak
end Regime

#print axioms Regime.Qplane_eq
#print axioms Regime.roots_plane
#print axioms Regime.strings_plane
#print axioms Regime.roots_shift
end XXZ.AnnalsGibbs.TBA.Main
end
