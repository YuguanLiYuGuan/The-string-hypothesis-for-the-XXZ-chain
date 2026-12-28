import AFOInsFamily
import AFUChain

/-! The three XXZ regimes. Adapted from AFUFamily and AFUChain with fixed_rate
as the sole localization argument. The rational quotient bound is unchanged. -/
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
open XXZ.AnnalsGibbs.TBA.Bridge.Steps
variable {Ξ : Type} [TopologicalSpace Ξ] [CompactSpace Ξ] {b z : Ξ → ℝ}
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin (wt)
open Gibbs Gibbs.Centered Gibbs.Bond Gibbs.Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (Both Aux)
open AxPass


section Weights
variable {φ : ℂ → ℂ} {M : ℕ} {η : ℂ} {Δ : ℝ}

theorem rate_sinh_fixed (hb : Continuous b) (hz : Continuous z) (hp : ScalarQuotient.Interior M η) {X : Type} (u : X → ℂ)
    (hg : ∀ s, Step61.Site.Fusion.Spin.scalar M η (u s) ≠ 0) {R S W g : ℝ} (hR : 0 < R)
    (hn : ∀ s n i j, ‖Opp.normal M η (u s) n i j‖ ≤ R)
    (hS : ∀ s, ∑ i, ∑ j, ‖derC (localF Complex.sinh M η (u s)) 0 1 false i j‖ ≤ S) (hW : 0 < W) (hg' : 0 < g)
    (hw : ∀ w : Ξ, ∀ s n (i j : ScalarQuotient.Coord M), let A := ScalarQuotient.entry M η (u s) (order false n) i j
      freeNorm (rootAt (b w) (z w) Δ) A + freeNorm (rootAt (b w) (z w) Δ) Aᴴ ≤ W * Real.exp (-g*n)) :
    ∃ C : ℝ, ∀ w : Ξ, ∀ (s : X) (L : ℕ), 2 ≤ L → ∀ (r : Bool) (i j : Aux M), Both (rootAt (b w) (z w) Δ)
      ((L:ℂ)⁻¹ • derR (localF Complex.sinh M η (u s)) L r i j -
        Opp.centre hp (u s) (b w) Δ (z w) • passR (localF Complex.sinh M η (u s)) L r 0 i j) (C * Real.sqrt (Real.log L / L)) := by
  obtain ⟨F, hF, hf⟩ := resid_unif hp
  have hl := fun s => laws_sinh hp (hg s)
  obtain ⟨B, K, δ, _, _, hc⟩ := CompactPass.caps_family_uniform (Δ := Δ) hb hz hl hR
    (fun s n i j => by rw [PairAxis.passR_sinh, ← Opp.normal_P]; exact hn s n i j) hS (mul_pos hF hW) hg'
    (fun w s n i j => by
      have h := hw w
      rw [PairAxis.resR_sinh hp, mul_assoc]
      exact hf (u s) n _ _ (by positivity) (h s n) i j)
  obtain ⟨C, hC⟩ := fixed_rate hb hz hl (fun s => respR_preserves (graded_localF Complex.sinh_zero _)) hc
  refine ⟨C, fun w s L hL r i j => ?_⟩
  have h := hC w
  rw [← centreR_sinh hp]
  exact h s L hL r i j
end Weights


section Plane
open Step61.Site.Fusion.Spin.MetricForm (Line.phase Line.anisotropy Line.point)
open Inversion.Reorder.Fusion
variable {M : ℕ} {ph : Bool} {t δ : ℝ}

theorem pass_strip_fixed (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 → 0 < Real.cos (Line.phase ph) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|) (hb : Continuous b) (hz : Continuous z) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ Inv.offLines δ {0}) :
    ∃ C : ℝ, ∀ w : Ξ, ∀ ζ ∈ K, ∀ L : ℕ, 2 ≤ L → ∀ (r : Bool) (i j : Aux (M+1)), Both (rootAt (b w) (z w) (Real.cos t))
      ((L:ℂ)⁻¹ •
          derR (localF Complex.sinh (M+1) (Line.anisotropy t) (Twisted.start M t (ζ + Line.phase ph * Complex.I))) L r i j -
        dMean M t ph (b w) (z w) ζ •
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
  obtain ⟨C, hρ⟩ := Gibbs.Bond.free_actual hb hz (continuous_const (y := Real.cos t))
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
  obtain ⟨C', hC'⟩ := rate_sinh_fixed hb hz hi (b := b) (z := z) (Δ := Real.cos t) (R := |R| * H + 1)
    (fun s : K => Twisted.start M t (s + Line.phase ph * Complex.I))
    (fun s => by rw [hv]; exact ScalarQuotient.scalar_ne_point (M+1) ph t _ (hx0 s)) (by positivity)
    (fun s n i j => by
      rw [hv]
      refine (Inversion.Reorder.Interior.norm_pair_of_U
        (d := Opp.bare (M+1) (Line.anisotropy t) (Line.point (M+1) ph t (s:ℂ).re (s:ℂ).im)) hi rfl (order false n)
        (fun i j a c => ?_) (abs_nonneg R) hr i j).trans (le_add_of_nonneg_right zero_le_one)
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh s n (order false n) i j a c o o))
    (fun s => hS s s.2) hW hg (by
      intro w s n i j
      dsimp only
      rw [hv]
      exact hw s w n false i j)
  refine ⟨C', fun w ζ hζ L hL r i j => ?_⟩
  have h := hC' w
  have h1 : dMean M t ph (b w) (z w) ζ = Opp.centre hi (Twisted.start M t (ζ + Line.phase ph * Complex.I)) (b w) (Real.cos t) (z w) :=
    dite_eq_left hi
  rw [h1]
  exact h ⟨ζ, hζ⟩ L hL r i j

theorem pass_plane_fixed {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ Plane.len α) (hb : Continuous b) (hz : Continuous z) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ Inv.offLines (Real.pi * (Plane.row α j).c) {0}) :
    let H : ℂ → Letter → ℂ → Matrix (Aux (Inv.dimR α j - 1)) (Aux (Inv.dimR α j - 1)) ℂ := fun ζ =>
      localF Complex.sinh (Inv.dimR α j - 1) ((Real.pi*α : ℝ) * Complex.I)
        ((ζ + (Line.phase (parityD α j) : ℂ) * Complex.I - (Inv.dimR α j : ℂ) * ((Real.pi*α : ℝ) * Complex.I))/2)
    ∃ C : ℝ, ∀ w : Ξ, ∀ ζ ∈ K, ∀ L : ℕ, 2 ≤ L → ∀ r i i', Both (rootAt (b w) (z w) (Real.cos (Real.pi*α)))
      ((L:ℂ)⁻¹ • derR (H ζ) L r i i' - dMean (Inv.dimR α j - 2) (Real.pi*α) (parityD α j) (b w) (z w) ζ • passR (H ζ) L r 0 i i')
      (C * Real.sqrt (Real.log L / L)) := by
  obtain ⟨M, hM, hp, hd⟩ := row_conditions h0 h1 hj hj2
  rw [hM]
  have h2 : ∀ ζ : ℂ, (ζ + (Line.phase (parityD α j) : ℂ) * Complex.I - ((M+2 : ℕ) : ℂ) * ((Real.pi*α : ℝ) * Complex.I))/2 =
      Twisted.start M (Real.pi*α) (ζ + Line.phase (parityD α j) * Complex.I) := fun ζ => by
    unfold Twisted.start Line.anisotropy
    push_cast; ring
  simp only [h2]
  exact pass_strip_fixed hp hd hb hz hK hKU
end Plane


section EasyAxis
open Inversion.Reorder.Fusion

theorem pass_easyAxis_fixed {Δ : ℝ} (hΔ : 1 < Δ) {D : ℕ} (hD : 2 ≤ D) (hb : Continuous b) (hz : Continuous z) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ Inv.offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    let H : ℂ → Letter → ℂ → Matrix (Aux (D-1)) (Aux (D-1)) ℂ := fun ζ =>
      localF Complex.sin (D-1) (Complex.I * Real.arcosh Δ) ((ζ - (D:ℂ) * (Complex.I * Real.arcosh Δ))/2)
    ∃ C : ℝ, ∀ w : Ξ, ∀ ζ ∈ K, ∀ L : ℕ, 2 ≤ L → ∀ r i j, Both (rootAt (b w) (z w) Δ)
      ((L:ℂ)⁻¹ • derR (H ζ) L r i j - dSin hΔ (b w) (z w) D ζ • passR (H ζ) L r 0 i j) (C * Real.sqrt (Real.log L / L)) := by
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
  obtain ⟨C, hρ⟩ := Gibbs.Bond.free_actual hb hz (continuous_const (y := Δ))
  obtain ⟨W, g, hW, hg, hw⟩ := Product.Sine.compact_decay (M := M) (a := fun _ : K => t) continuous_const hx hy ha hx0 hρ
  obtain ⟨S, hS⟩ := der_compact (φ := Complex.sinh) (M := M+1) (η := (t:ℂ)) (W := {v : ℂ | Real.sin (2*v.im) ≠ 0})
    (v := (SineEnds.mk t 0 0).start M) (fun _ => by fun_prop) (fun u hu => scalar_sin_ne (M+1) t hu)
    (isOpen_ne_fun (Real.continuous_sin.comp (continuous_const.mul Complex.continuous_im)) continuous_const)
    (sin_differentiable t 0 0 M).continuous hK (fun ζ hζ => sin_ne 0 0 M (hKU hζ))
  obtain ⟨C', hC'⟩ := rate_sinh_fixed hb hz hi (b := b) (z := z) (Δ := Δ) (R := |R| * H + 1)
    (fun s : K => Product.Sine.pt (M+1) t (s:ℂ).re (s:ℂ).im) (fun s => (Product.Sine.pt_shifts (M+1) t _ (hx0 s)).scalar_ne _)
    (by positivity) (fun s n i j => by
      refine (Inversion.Reorder.Interior.norm_pair_of_U
        (d := Opp.bare (M+1) (t:ℂ) (Product.Sine.pt (M+1) t (s:ℂ).re (s:ℂ).im)) hi rfl (order false n)
        (fun i j a c => ?_) (abs_nonneg R) hr i j).trans (le_add_of_nonneg_right zero_le_one)
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh s n (order false n) i j a c o o))
    (fun s => by have h := hS s s.2; rwa [sin_start] at h) hW hg (by
      intro w s n i j
      exact hw s w n false i j)
  refine ⟨C', fun w ζ hζ L hL r i j => ?_⟩
  have h := hC' w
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


section Isotropic

theorem pass_isotropic_fixed {D : ℕ} (hD : 2 ≤ D) (hb : Continuous b) (hz : Continuous z) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ Inv.offLines 1 {0}) :
    let H : ℂ → Letter → ℂ → Matrix (Aux (D-1)) (Aux (D-1)) ℂ := fun ζ => localF id (D-1) Complex.I ((ζ - (D:ℂ)*Complex.I)/2)
    ∃ C : ℝ, ∀ w : Ξ, ∀ ζ ∈ K, ∀ L : ℕ, 2 ≤ L → ∀ r i j, Both (rootAt (b w) (z w) 1)
      ((L:ℂ)⁻¹ • derR (H ζ) L r i j - dRat (b w) (z w) D ζ • passR (H ζ) L r 0 i j) (C * Real.sqrt (Real.log L / L)) := by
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
  obtain ⟨W, g, hW, hg, hw⟩ := CompactPass.res_decay_rat_uniform M hx hy ha hx0 hb hz 1
  obtain ⟨S, hS⟩ := der_compact (φ := id) (M := M+1) (η := Complex.I) (W := {v : ℂ | v.re ≠ 0})
    (v := fun ζ => (ζ - ((M+2:ℕ):ℂ)*Complex.I)/2) (fun _ => analyticAt_id) (fun u hu => scalar_rat_ne (M+1) hu)
    (isOpen_ne_fun Complex.continuous_re continuous_const) (by fun_prop) hK
    (fun ζ hζ => by rw [pt_strip]; exact hu ⟨ζ, hζ⟩)
  have hl := fun s : K => laws_rat (hu s) M
  obtain ⟨B, K', δ, _, _, hc⟩ := CompactPass.caps_family_uniform (Δ := 1) hb hz hl hR (fun s n i j => hr s n false i j)
    (fun s => by have h := hS s s.2; rwa [pt_strip] at h) hW hg hw
  obtain ⟨C, hC⟩ := fixed_rate hb hz hl (fun s => respR_preserves (graded_localF rfl _)) hc
  refine ⟨C, fun w ζ hζ L hL r i j => ?_⟩
  have h := hC w
  dsimp only
  rw [dRat_centre, pt_strip]
  exact h ⟨ζ, hζ⟩ L hL r i j
end Isotropic

#print axioms rate_sinh_fixed
#print axioms pass_strip_fixed
#print axioms pass_plane_fixed
#print axioms pass_easyAxis_fixed
#print axioms pass_isotropic_fixed
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
end


