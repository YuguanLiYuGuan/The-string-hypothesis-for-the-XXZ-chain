import Bridge.StepsNormPass
import AnnalsGibbs.NormEdgeFinal
import AnnalsGibbs.EndpointCompact

/-!
**The estimate (3.13)**, 04_inversion.tex:300-305, for the double passes of Section 3.2: `pass_plane` (Δ = cos πα,
0 < α ≤ 1/2, every row of the table of Section 4.3), `pass_isotropic` (Δ = 1) and `pass_easyAxis` (Δ > 1), for all D ≥ 2 in the
last two cases.

M_L(λ) = `passR H L r λ` is the product along L sites, in the order r, of the local matrices (3.7) with the shifts v + η + λ/4 and
v - λ/4, H = `AxPass.localF φ (D-1) η v` with the weight φ = sinh, id, sin, and v = (ζ + iφ_D - Dη)/2.  Its derivative at λ = 0 is
`derR H L r`.  d_D is the thermal mean (3.12): `dMean`, `dRat`, `dSin`.  The norm ‖·‖_{2,0} is that of the Gibbs state of the
free chain at b and the field w, and d_D is taken at the same (b,w).  One constant C holds for ζ in a compact subset of the
strip without the excluded lines, for all fields w near z, all L ≥ 2, both orders and all entries.

* `pass_strip`: the case |Δ| < 1 for every dimension that satisfies (3.8).
* `res_decay_rat`: the exponential decay of Lemma 3.1 at Δ = 1 on compact sets.
There is no premise on the chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin (wt)
open Gibbs Gibbs.Centered Gibbs.Bond Gibbs.Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (Both Aux)
open AxPass

/-! ### Δ = cos t, |Δ| < 1 -/

section Plane
open Step61.Site.Fusion.Spin.MetricForm (Line.phase Line.anisotropy Line.point)
open Inversion.Reorder.Fusion
variable {M : ℕ} {ph : Bool} {t δ : ℝ}

/-- (3.13) for Δ = cos t and a dimension D = M + 2 that satisfies (3.8), at v = (ζ + iφ - Dη)/2, φ ∈ {0,π}. -/
theorem pass_strip (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 → 0 < Real.cos (Line.phase ph) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|) (b z : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ Inv.offLines δ {0}) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ∀ ζ ∈ K, ∀ L : ℕ, 2 ≤ L → ∀ (r : Bool) (i j : Aux (M+1)), Both (rootAt b w (Real.cos t))
      ((L:ℂ)⁻¹ •
          derR (localF Complex.sinh (M+1) (Line.anisotropy t) (Twisted.start M t (ζ + Line.phase ph * Complex.I))) L r i j -
        dMean M t ph b w ζ •
          passR (localF Complex.sinh (M+1) (Line.anisotropy t) (Twisted.start M t (ζ + Line.phase ph * Complex.I))) L r 0 i j)
      (C * Real.sqrt (Real.log L / L)) := by
  have hi : ScalarQuotient.Interior (M+1) (Line.anisotropy t) := SplitIX.interior_of_strip hp
  have hX : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hx : Continuous fun s : K => (s:ℂ).re := Complex.continuous_re.comp continuous_subtype_val
  have hy : Continuous fun s : K => (s:ℂ).im := Complex.continuous_im.comp continuous_subtype_val
  have ha : ∀ s : K, PassNorm.Admissible (M+1) ph t (s:ℂ).im := fun s =>
    Gibbs.Bond.admissible_width (Nat.succ_pos M) hp hd (hKU s.2).1
  have hx0 : ∀ s : K, (s:ℂ).re ≠ 0 := fun s => (hKU s.2).2
  have hv : ∀ ζ : ℂ, Twisted.start M t (ζ + Line.phase ph * Complex.I) = Line.point (M+1) ph t ζ.re ζ.im := fun ζ => by
    rw [Opp.General.start_eq M ph t]
    congr 1 <;> simp
  obtain ⟨H, hH, hh⟩ := Inversion.Reorder.interior_compact (M := M) (b := ph) (a := fun _ : K => t) continuous_const hx hy ha hx0
  obtain ⟨R, hR⟩ := (Set.finite_range (fun p : Fin (M+2) × Fin (M+2) =>
    ‖wt (M+1) (Line.anisotropy t) p.1.val / wt (M+1) (Line.anisotropy t) p.2.val‖)).bddAbove
  have hr (i j : Fin (M+2)) : ‖wt (M+1) (Line.anisotropy t) i.val /
      wt (M+1) (Line.anisotropy t) j.val‖ ≤ |R| :=
    (hR (Set.mem_range_self (i, j))).trans (le_abs_self R)
  have o : ScalarQuotient.Coord (M+1) := ⟨(1, 0), fun h => one_ne_zero (congrArg Prod.fst h)⟩
  let Z := Set.Icc (z-1) (z+1)
  have hc : CompactSpace Z := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨C, hρ⟩ := Gibbs.Bond.free_actual (continuous_const (y := b))
    (show Continuous (fun e : Z => (e:ℝ)) from continuous_subtype_val) (continuous_const (y := Real.cos t))
  obtain ⟨W, g, hW, hg, hw⟩ := ScalarQuotient.compact_free_decay (M := M) (b := ph) (a := fun _ : K => t) continuous_const hx hy
    ha hx0 hρ
  obtain ⟨S, hS⟩ := der_compact (φ := Complex.sinh) (M := M+1) (η := Line.anisotropy t) (W := {u : ℂ | u.re ≠ 0})
    (v := fun ζ => Twisted.start M t (ζ + Line.phase ph * Complex.I)) (fun _ => by fun_prop)
    (fun u hu => by
      have h := ScalarQuotient.scalar_ne_point (M+1) ph t (2*u.im + (M+2)*t - Line.phase ph) (x := 2*u.re) (by simpa using hu)
      have h1 : Line.point (M+1) ph t (2*u.re) (2*u.im + (M+2)*t - Line.phase ph) = u := by
        unfold Line.point Line.anisotropy
        conv_rhs => rw [← Complex.re_add_im u]
        push_cast; ring
      rwa [h1] at h)
    (isOpen_ne_fun Complex.continuous_re continuous_const) ((Twisted.start_continuous M t).comp (by fun_prop)) hK
    (fun ζ hζ => Opp.General.strip_off (by simpa using (hKU hζ).2) M t)
  obtain ⟨C', hC'⟩ := rate_sinh hi (b := b) (z := z) (Δ := Real.cos t) (R := |R| * H + 1)
    (fun s : K => Twisted.start M t (s + Line.phase ph * Complex.I))
    (fun s => by rw [hv]; exact ScalarQuotient.scalar_ne_point (M+1) ph t _ (hx0 s)) (by positivity)
    (fun s n i j => by
      rw [hv]
      refine (Inversion.Reorder.Interior.norm_pair_of_U
        (d := Opp.bare (M+1) (Line.anisotropy t) (Line.point (M+1) ph t (s:ℂ).re (s:ℂ).im)) hi rfl (order false n)
        (fun i j a c => ?_) (abs_nonneg R) hr i j).trans (le_add_of_nonneg_right zero_le_one)
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh s n (order false n) i j a c o o))
    (fun s => hS s s.2) hW hg (by
      filter_upwards [show Z ∈ 𝓝 z from Icc_mem_nhds (by linarith) (by linarith)] with w hw' s n i j
      dsimp only
      rw [hv]
      exact hw s ⟨w, hw'⟩ n false i j)
  refine ⟨C', hC'.mono fun w h ζ hζ L hL r i j => ?_⟩
  have h1 : dMean M t ph b w ζ = Opp.centre hi (Twisted.start M t (ζ + Line.phase ph * Complex.I)) b (Real.cos t) w :=
    dite_eq_left hi
  rw [h1]
  exact h ⟨ζ, hζ⟩ L hL r i j

/-- **(3.13) for the double pass**, Δ = cos πα, 0 < α ≤ 1/2, every row j of the table, D = D_j, at v = (ζ + iφ_D - Dη)/2, η = iπα,
φ_D ∈ {0,π} modulo 2π: for ζ in a compact set, all fields w near z, all L ≥ 2, both orders r of the sites and all entries,
‖L⁻¹M'_L - d_D(ζ;b,w)M_L‖ ≤ C√((log L)/L) in the norm ‖·‖_{2,0} at the field w, and the same for the adjoint. -/
theorem pass_plane {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ Plane.len α) (b z : ℝ) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ Inv.offLines (Real.pi * (Plane.row α j).c) {0}) :
    let H : ℂ → Letter → ℂ → Matrix (Aux (Inv.dimR α j - 1)) (Aux (Inv.dimR α j - 1)) ℂ := fun ζ =>
      localF Complex.sinh (Inv.dimR α j - 1) ((Real.pi*α : ℝ) * Complex.I)
        ((ζ + (Line.phase (parityD α j) : ℂ) * Complex.I - (Inv.dimR α j : ℂ) * ((Real.pi*α : ℝ) * Complex.I))/2)
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ∀ ζ ∈ K, ∀ L : ℕ, 2 ≤ L → ∀ r i i', Both (rootAt b w (Real.cos (Real.pi*α)))
      ((L:ℂ)⁻¹ • derR (H ζ) L r i i' - dMean (Inv.dimR α j - 2) (Real.pi*α) (parityD α j) b w ζ • passR (H ζ) L r 0 i i')
      (C * Real.sqrt (Real.log L / L)) := by
  obtain ⟨M, hM, hp, hd⟩ := row_conditions h0 h1 hj hj2
  rw [hM]
  have h2 : ∀ ζ : ℂ, (ζ + (Line.phase (parityD α j) : ℂ) * Complex.I - ((M+2 : ℕ) : ℂ) * ((Real.pi*α : ℝ) * Complex.I))/2 =
      Twisted.start M (Real.pi*α) (ζ + Line.phase (parityD α j) * Complex.I) := fun ζ => by
    unfold Twisted.start Line.anisotropy
    push_cast; ring
  simp only [h2]
  exact pass_strip hp hd b z hK hKU
end Plane

/-! ### Δ > 1 -/

section EasyAxis
open Inversion.Reorder.Fusion

/-- **(3.13) for the double pass** at Δ > 1, D ≥ 2, with the weight sin at v = (ζ - Dη)/2, η = i arcosh Δ: the statement of
`pass_plane`. -/
theorem pass_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {D : ℕ} (hD : 2 ≤ D) (b z : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ Inv.offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    let H : ℂ → Letter → ℂ → Matrix (Aux (D-1)) (Aux (D-1)) ℂ := fun ζ =>
      localF Complex.sin (D-1) (Complex.I * Real.arcosh Δ) ((ζ - (D:ℂ) * (Complex.I * Real.arcosh Δ))/2)
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ∀ ζ ∈ K, ∀ L : ℕ, 2 ≤ L → ∀ r i j, Both (rootAt b w Δ)
      ((L:ℂ)⁻¹ • derR (H ζ) L r i j - dSin hΔ b w D ζ • passR (H ζ) L r 0 i j) (C * Real.sqrt (Real.log L / L)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  let t := Real.arcosh Δ
  have ht : 0 < t := Real.arcosh_pos hΔ
  have hi := sine_interior ht M
  have hX : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hx : Continuous fun s : K => (s:ℂ).re := Complex.continuous_re.comp continuous_subtype_val
  have hy : Continuous fun s : K => (s:ℂ).im := Complex.continuous_im.comp continuous_subtype_val
  have ha : ∀ s : K, |(s:ℂ).im| < t := fun s => (hKU s.2).1
  have hx0 : ∀ s : K, Real.sin ((s:ℂ).re/2) ≠ 0 := fun s => (domain_trig t (hKU s.2)).1
  obtain ⟨H, hH, hh⟩ := Product.Sine.compact_operator (M := M) (a := fun _ : K => t) continuous_const hx hy ha hx0
  obtain ⟨R, hR⟩ := (Set.finite_range (fun p : Fin (M+2) × Fin (M+2) =>
    ‖wt (M+1) (t:ℂ) p.1.val / wt (M+1) (t:ℂ) p.2.val‖)).bddAbove
  have hr (i j : Fin (M+2)) : ‖wt (M+1) (t:ℂ) i.val /
      wt (M+1) (t:ℂ) j.val‖ ≤ |R| := (hR (Set.mem_range_self (i, j))).trans (le_abs_self R)
  have o : ScalarQuotient.Coord (M+1) := ⟨(1, 0), fun h => one_ne_zero (congrArg Prod.fst h)⟩
  let Z := Set.Icc (z-1) (z+1)
  have hc : CompactSpace Z := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨C, hρ⟩ := Gibbs.Bond.free_actual (continuous_const (y := b))
    (show Continuous (fun e : Z => (e:ℝ)) from continuous_subtype_val) (continuous_const (y := Δ))
  obtain ⟨W, g, hW, hg, hw⟩ := Product.Sine.compact_decay (M := M) (a := fun _ : K => t) continuous_const hx hy ha hx0 hρ
  obtain ⟨S, hS⟩ := der_compact (φ := Complex.sinh) (M := M+1) (η := (t:ℂ)) (W := {v : ℂ | Real.sin (2*v.im) ≠ 0})
    (v := (SineEnds.mk t 0 0).start M) (fun _ => by fun_prop) (fun u hu => scalar_sin_ne (M+1) t hu)
    (isOpen_ne_fun (Real.continuous_sin.comp (continuous_const.mul Complex.continuous_im)) continuous_const)
    (sin_differentiable t 0 0 M).continuous hK (fun ζ hζ => sin_ne 0 0 M (hKU hζ))
  obtain ⟨C', hC'⟩ := rate_sinh hi (b := b) (z := z) (Δ := Δ) (R := |R| * H + 1)
    (fun s : K => Product.Sine.pt (M+1) t (s:ℂ).re (s:ℂ).im) (fun s => (Product.Sine.pt_shifts (M+1) t _ (hx0 s)).scalar_ne _)
    (by positivity) (fun s n i j => by
      refine (Inversion.Reorder.Interior.norm_pair_of_U
        (d := Opp.bare (M+1) (t:ℂ) (Product.Sine.pt (M+1) t (s:ℂ).re (s:ℂ).im)) hi rfl (order false n)
        (fun i j a c => ?_) (abs_nonneg R) hr i j).trans (le_add_of_nonneg_right zero_le_one)
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh s n (order false n) i j a c o o))
    (fun s => by have h := hS s s.2; rwa [sin_start] at h) hW hg (by
      filter_upwards [show Z ∈ 𝓝 z from Icc_mem_nhds (by linarith) (by linarith)] with w hw' s n i j
      exact hw s ⟨w, hw'⟩ n false i j)
  refine ⟨C', hC'.mono fun w h ζ hζ L hL r i j => ?_⟩
  have h1 : -Complex.I * ((ζ - ((M+2 : ℕ) : ℂ) * (Complex.I * t))/2) = Product.Sine.pt (M+1) t ζ.re ζ.im := by
    rw [← PairAxis.par_sine]; rfl
  have h2 := (h ⟨ζ, hζ⟩ L hL r i j).scale (v := -Complex.I) (J := 1) (by simp)
  rw [one_mul] at h2
  dsimp only
  rw [PairAxis.derR_sine, PairAxis.passR_sine, h1, mul_zero, dSin_centre, centreR_sinh hi]
  convert h2 using 1
  rw [smul_sub, smul_smul, smul_smul, smul_smul]
  congr 2
  ring
end EasyAxis

/-! ### Δ = 1 -/

section Isotropic

/-- Lemma 3.1 at Δ = 1: the residual part of the pass decays exponentially in the Gibbs state of the free chain, with constants
that hold near z and on a compact set of spectral parameters. -/
theorem res_decay_rat (M : ℕ) {X : Type} [TopologicalSpace X] [CompactSpace X] {x y : X → ℝ} (hx : Continuous x)
    (hy : Continuous y) (h1 : ∀ s, |y s| < 1) (h0 : ∀ s, x s ≠ 0) (b z Δ : ℝ) :
    ∃ W g : ℝ, 0 < W ∧ 0 < g ∧ ∀ᶠ w in 𝓝 z, ∀ s n i j, Both (rootAt b w Δ)
      (resR (localF id (M+1) Complex.I (Product.Rational.pt (M+1) (x s) (y s))) (lineF id (M+1) Complex.I)
        (dualF id (M+1) Complex.I) n i j) (W * Real.exp (-g*n)) := by
  let Z := Set.Icc (z-1) (z+1)
  have hc : CompactSpace Z := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨C, hρ⟩ := Gibbs.Bond.free_actual (continuous_const (y := b))
    (show Continuous (fun e : Z => (e:ℝ)) from continuous_subtype_val) (continuous_const (y := Δ))
  obtain ⟨W, g, hW, hg, hw⟩ := Product.Rational.compact_decay (M := M) hx hy h1 h0 hρ
  have hu : ∀ s, (Product.Rational.pt (M+1) (x s) (y s)).re ≠ 0 := fun s => by
    rw [pt_re]
    exact div_ne_zero (h0 s) two_ne_zero
  have o : Nonempty (ScalarQuotient.Coord (M+1)) := ⟨⟨(1, 0), fun h => one_ne_zero (congrArg Prod.fst h)⟩⟩
  let c (i j : Aux (M+1)) (l k : ScalarQuotient.Coord (M+1)) : ℂ :=
    ampF id (M+1) Complex.I i.2.rev.val / ampF id (M+1) Complex.I j.2.rev.val * ScalarQuotient.unit l i.1 i.2.rev *
      ScalarQuotient.coords (M+1) (Matrix.single j.1 j.2.rev 1) k
  obtain ⟨J, hJ⟩ := (Set.finite_range (fun p : (Aux (M+1) × Aux (M+1)) ×
    ScalarQuotient.Coord (M+1) × ScalarQuotient.Coord (M+1) => ‖c p.1.1 p.1.2 p.2.1 p.2.2‖)).bddAbove
  obtain ⟨E, hE⟩ := (Set.finite_range (fun i : Aux (M+1) =>
    ‖lineF id (M+1) Complex.I i‖ + ‖dualF id (M+1) Complex.I i‖)).bddAbove
  have hc' (i j l k) : ‖c i j l k‖ ≤ |J| := (hJ (Set.mem_range_self ((i, j), l, k))).trans (le_abs_self J)
  have he (i : Aux (M+1)) : ‖lineF id (M+1) Complex.I i‖ ≤ |E| :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hE (Set.mem_range_self i))).trans (le_abs_self E)
  have hf (i : Aux (M+1)) : ‖dualF id (M+1) Complex.I i‖ ≤ |E| :=
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (hE (Set.mem_range_self i))).trans (le_abs_self E)
  let q : ℝ := Fintype.card (ScalarQuotient.Coord (M+1))
  let a : ℝ := Fintype.card (Aux (M+1))
  let V := q * (q * (|J| * W))
  refine ⟨V + |E| * (a * (|E| * V)) + 1, g, by positivity, hg, ?_⟩
  filter_upwards [show Z ∈ 𝓝 z from Icc_mem_nhds (by linarith) (by linarith)] with w hw' s n i j
  have h2 (i j : Aux (M+1)) : Both (rootAt b w Δ)
      (offR M (Product.Rational.pt (M+1) (x s) (y s)) n false i j) (V * Real.exp (-g*n)) := by
    refine (Both.sum fun l => Both.sum fun k => (Both.of_add (hw s ⟨w, hw'⟩ n false l k)).scale (hc' i j l k)).le (le_of_eq ?_)
    simp only [V]
    ring
  rw [resR_split (hu s)]
  refine ((h2 i j).minus ((Both.sum fun k => (h2 k j).scale (hf k)).scale (he i))).le ?_
  have h3 : V * Real.exp (-g*n) + |E| * ((Fintype.card (Aux (M+1)):ℝ) * (|E| * (V * Real.exp (-g*n)))) =
      (V + |E| * (a * (|E| * V))) * Real.exp (-g*n) := by
    simp only [a]
    ring
  rw [h3]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

/-- **(3.13) for the double pass** at Δ = 1, D ≥ 2, with the linear weight at v = (ζ - Di)/2: the statement of `pass_plane`. -/
theorem pass_isotropic {D : ℕ} (hD : 2 ≤ D) (b z : ℝ) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ Inv.offLines 1 {0}) :
    let H : ℂ → Letter → ℂ → Matrix (Aux (D-1)) (Aux (D-1)) ℂ := fun ζ => localF id (D-1) Complex.I ((ζ - (D:ℂ)*Complex.I)/2)
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ∀ ζ ∈ K, ∀ L : ℕ, 2 ≤ L → ∀ r i j, Both (rootAt b w 1)
      ((L:ℂ)⁻¹ • derR (H ζ) L r i j - dRat b w D ζ • passR (H ζ) L r 0 i j) (C * Real.sqrt (Real.log L / L)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hX : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hx : Continuous fun s : K => (s:ℂ).re := Complex.continuous_re.comp continuous_subtype_val
  have hy : Continuous fun s : K => (s:ℂ).im := Complex.continuous_im.comp continuous_subtype_val
  have ha : ∀ s : K, |(s:ℂ).im| < 1 := fun s => (hKU s.2).1
  have hx0 : ∀ s : K, (s:ℂ).re ≠ 0 := fun s => (hKU s.2).2
  have hu : ∀ s : K, (Product.Rational.pt (M+1) (s:ℂ).re (s:ℂ).im).re ≠ 0 := fun s => by
    rw [pt_re]
    exact div_ne_zero (hx0 s) two_ne_zero
  obtain ⟨R, hR, hr⟩ := pass_bound M hx hy ha hx0
  obtain ⟨W, g, hW, hg, hw⟩ := res_decay_rat M hx hy ha hx0 b z 1
  obtain ⟨S, hS⟩ := der_compact (φ := id) (M := M+1) (η := Complex.I) (W := {v : ℂ | v.re ≠ 0})
    (v := fun ζ => (ζ - ((M+2:ℕ):ℂ)*Complex.I)/2) (fun _ => analyticAt_id) (fun u hu => scalar_rat_ne (M+1) hu)
    (isOpen_ne_fun Complex.continuous_re continuous_const) (by fun_prop) hK
    (fun ζ hζ => by rw [pt_strip]; exact hu ⟨ζ, hζ⟩)
  have hl := fun s : K => laws_rat (hu s) M
  obtain ⟨B, K', δ, hB, hδ, hc⟩ := caps_family (Δ := 1) (b := b) (z := z) hl hR (fun s n i j => hr s n false i j)
    (fun s => by have h := hS s s.2; rwa [pt_strip] at h) hW hg hw
  obtain ⟨C, hC⟩ := family_rate hl (fun s => respR_preserves (graded_localF rfl _)) hB hδ hc
  refine ⟨C, hC.mono fun w h ζ hζ L hL r i j => ?_⟩
  dsimp only
  rw [dRat_centre, pt_strip]
  exact h ⟨ζ, hζ⟩ L hL r i j
end Isotropic

#print axioms pass_plane
#print axioms pass_easyAxis
#print axioms pass_isotropic
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
