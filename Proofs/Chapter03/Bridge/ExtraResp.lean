import Bridge.ExtraReduced
import Bridge.Analytic

/-!
`Plane.RespPlane` for the thermal mean d_{D_k} at a rational angle, and the boundary values (P3).

`fusionP_extra` gives all fields of `Plane.FusionP` for the column with n temperature pairs and one extra pair of dimension D_k
at x₀ + iφ_{D_k}, x₀ ≠ 0: (3.20)-(3.23), (4.29), the period 2πi and the degree in e^{y/2}.  `LamP_extra` and `mixed_LamP`
identify the function Λ and its mixed derivative at zero with those of `ExtraResponse`.  The results are `Bridge.respPlane_extra`,
`Bridge.respPlane_clustering` and `Bridge.imag_extra`, for every row k of the table of α ∈ (0, 1/2] ∩ ℚ, all real z and x₀ ≠ 0.

Premises: `ExtraSimple` (05_column.tex:37-46), `ExtraResponse` (the second line of (3.19)), and analyticity of b ↦ d_{D_k}, which
follows from the estimates `BergamaschiChen` at all temperatures (`dMean_analytic`).
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology ContDiff Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.ExtraPair
open StringsIX
open Distinct.ColumnTrace
open XXZ.Bethe
open StringsIX.QtmClose (Angle)
open StringsIX.QtmClose.Expansion

section Fusion
variable {a : Angle} {α : ℝ} {J k m n : ℕ} {z x₀ : ℝ} {u : ℂ}

theorem etaP_angle (ht : a.t = π * α) : Plane.etaP α = a.η := by
  change ((π*α:ℝ):ℂ) * Complex.I = Complex.I * (a.t:ℂ)
  rw [ht]; ring

theorem downS_extra (hd : Plane.Src.dimD α k = m+1) :
    Plane.downS α (Fin.cons k fun _ => 1 : Fin (n+1) → ℕ) = n + m := by
  unfold Plane.downS
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [hd, dimD_two, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

theorem thermal_rem (η : ℂ) {D : ℕ} (hD : 2 ≤ D) (lam : Fin (n+1) → ℂ) (y : ℂ) :
    ∏ i : Fin n, Column.rem Raw.phiH η 2 D (0 - y) (lam i.succ) = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  unfold Column.rem Column.two
  rw [show 2 - D = 0 by omega, Column.Qs_zero, Column.Qs_zero, one_mul]

variable (A : Extra.Line n m a z u)

/-- The displacements for which the eigenline is simple, (4.29) holds, and the zeros of the factors of the extra pair are away
from those of the temperature pairs. -/
def extU : Set (Fin (n+1) → ℂ) := {lam | ‖lam‖ < |u.re| ∧ (A.siteFrame (lastFirst n lam)).Line (Q.hyperbolic a.t) z ∧
  ∀ y, extT A (a.s+1) lam y = extT A (a.s-1) lam y +
    2*(-1:ℂ)^(a.p*(n+m))*Complex.cosh ((a.s:ℂ)*z/2) * extT A 1 lam (y+a.s*a.η)}

theorem extU_nhds (hm : 0 < m) (hu : u.re ≠ 0) : extU A ∈ 𝓝 0 := by
  have h0 : Tendsto (lastFirst n) (𝓝 0) (𝓝 0) := (lastFirst n).continuous.tendsto' 0 0 (map_zero _)
  have h1 : ∀ᶠ lam : Fin (n+1) → ℂ in 𝓝 0, ‖lam‖ < |u.re| :=
    (continuous_norm.tendsto' (0 : Fin (n+1) → ℂ) 0 norm_zero).eventually_lt_const (abs_pos.2 hu)
  have h2 := h0.eventually (A.joint (Extra.positive n hm))
  have h3 := h0.eventually (A.closure (Extra.positive n hm))
  filter_upwards [h1, h2, h3] with lam l1 l2 l3
  refine ⟨l1, l2, fun y => ?_⟩
  have := l3 1 le_rfl a.denom y
  rw [Extra.mass_eq] at this
  exact this

/-- (3.22): 𝒯_D is the product of the reduced eigenvalue, an entire function, and the factors of all pairs. -/
theorem extR_spec (hη : Plane.etaP α = a.η) (hd : Plane.Src.dimD α k = m+1) {j : ℤ}
    (hj : (x₀:ℂ) + Plane.phD α k * Complex.I = u + j * (2 * π * Complex.I)) (hm : 0 < m) {lam : Fin (n+1) → ℂ}
    (hl : lam ∈ extU A) {D : ℕ} (hD : 1 ≤ D) : Differentiable ℂ (extR A α k x₀ D lam) ∧ ∀ y, extT A D lam y =
      extR A α k x₀ D lam y * Plane.remS α (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) D lam y := by
  have hr := remS_extra (n := n) hη hd hj
  unfold extR
  by_cases h2 : D = 2
  · subst h2
    rw [ite_eq_left rfl]
    refine ⟨raw2_diff A _, fun y => ?_⟩
    rw [hr, thermal_rem _ le_rfl, one_mul]
    exact extT_rem A hm lam y
  · have h : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ y, extT A D lam y =
        g y * Plane.remS α (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) D lam y := by
      rcases Nat.lt_or_ge D 2 with h3 | h3
      · obtain rfl : D = 1 := by omega
        refine ⟨fun _ => 1, differentiable_const _, fun y => ?_⟩
        rw [hr, one_mul, extT_one' A hl.2.1]
        rfl
      · obtain ⟨g, g1, g2⟩ := ext_quotient A hm hl.1 hl.2.1 (D-1)
        rw [show D-1+1 = D by omega] at g2
        refine ⟨g, g1, fun y => ?_⟩
        rw [hr, thermal_rem _ h3, one_mul]
        exact g2 y
    rw [ite_eq_right h2, dite_eq_left h]
    exact h.choose_spec

/-- **(3.20)-(3.23), (4.29) at a rational angle** α = p/s for the column with n temperature pairs and one extra pair of dimension
D_k at x₀ + iφ_{D_k}, x₀ ≠ 0, and all real z: all fields of `Plane.FusionP`. -/
theorem fusionP_extra (hs : Plane.Src.dimD α J = a.s) (ht : a.t = π * α) (hd : Plane.Src.dimD α k = m+1) (hm : 0 < m)
    (hms : m < a.s) (hu : u.re ≠ 0) {j : ℤ} (hj : (x₀:ℂ) + Plane.phD α k * Complex.I = u + j * (2 * π * Complex.I)) :
    Plane.FusionP α J a.p z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) (extU A) (extT A) (extR A α k x₀) := by
  have hη := etaP_angle ht
  have hN := extU_nhds A hm hu
  have h0 : (0 : Fin (n+1) → ℂ) ∈ extU A := mem_of_mem_nhds hN
  have hb : lastFirst n (0 : Fin (n+1) → ℂ) = 0 := map_zero _
  have hr := remS_extra (n := n) hη hd hj
  refine ⟨hN, fun lam hl y => ?_, fun lam hl D hD y => ?_, fun lam hl y => ?_, fun lam hl y => line_period A 2 _ y,
    fun lam hl D hD => (extR_spec A hη hd hj hm hl hD).2, fun lam hl D hD => (extR_spec A hη hd hj hm hl hD).1,
    fun D hD y => ?_, fun D hD => ?_⟩
  · rw [hr, extT_one' A hl.2.1]
    rfl
  · rw [hη]
    exact fusion_one hl.2.1 (Physical.sinh a.t) a.nonzero D (by omega) y
  · have h1 := hl.2.2 y
    have e1 : ((Real.cosh ((a.s:ℝ) * z / 2) : ℝ) : ℂ) = Complex.cosh ((a.s:ℂ)*z/2) := by rw [Complex.ofReal_cosh]; push_cast; rfl
    unfold Plane.epsS
    rw [downS_extra hd, hs, e1, hη]
    exact h1
  · have h1 := h0.2.1
    rw [hb] at h1
    have h2 := line_vacuum A (Extra.positive n hm) (fun i _ hj => Pair.weights_ne a (Extra.bounded n hms i) hj) h1 hD y
    have h3 : extT A D 0 y = A.q D y 0 := congrArg (A.q D y) hb
    rw [h3, h2]
    refine congrArg _ (Eq.symm ?_)
    refine extra_prod (n := n) (m := m) (k := k) (u := u) (x₀ := x₀)
      (fun d ζ _ => Column.Qs Raw.phiH a.η d (ζ - y + D * a.η) * Column.Qs Raw.phiH a.η d (ζ - y - D * a.η))
      (fun k x _ => Column.Qs Raw.phiH (Plane.etaP α) (Plane.Src.dimD α k - 1)
          (x + Plane.phD α k * Complex.I - y + D * Plane.etaP α) *
        Column.Qs Raw.phiH (Plane.etaP α) (Plane.Src.dimD α k - 1) (x + Plane.phD α k * Complex.I - y - D * Plane.etaP α))
      0 ?_ ?_
    · rw [hη, hd, hj, Nat.add_sub_cancel,
        show u + j * (2 * π * Complex.I) - y + D * a.η = u - y + D * a.η + j * (2 * π * Complex.I) by ring,
        show u + j * (2 * π * Complex.I) - y - D * a.η = u - y - D * a.η + j * (2 * π * Complex.I) by ring, Qs_pair]
    · intro c
      rw [hη, dimD_two, (Plane.Src.thermal_row α).2]
      push_cast
      rw [zero_mul, add_zero]
  · have h1 := h0.2.1
    rw [hb] at h1
    obtain ⟨C, c1, c2⟩ := line_degree A (U := {b | (A.siteFrame b).Line (Q.hyperbolic a.t) z}) h1 (fun b hb => hb) hD
    rw [downS_extra hd]
    rw [Extra.mass_eq] at c2
    refine ⟨fun m lam => C m (lastFirst n lam), fun m => ?_, fun lam hl => ?_⟩
    · have := c1 m
      rw [← hb] at this
      exact this.comp (lastFirst n).continuous.continuousAt
    · beta_reduce
      rw [hb]
      exact c2 _ hl.2.1

/-- The function Λ of (3.18) for the column with one extra pair, as defined in `Plane.LamP`, is the normalized eigenvalue of the
eigenline. -/
theorem LamP_extra (ht : a.t = π * α) (hd : Plane.Src.dimD α k = m+1) {j : ℤ}
    (hj : (x₀:ℂ) + Plane.phD α k * Complex.I = u + j * (2 * π * Complex.I)) (lam : Fin (n+1) → ℂ) :
    Plane.LamP α (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) (extR A α k x₀) lam = A.value (lastFirst n lam) := by
  have hη := etaP_angle ht
  have h2 : extR A α k x₀ 2 lam = raw2 A (lastFirst n lam) := ite_eq_left rfl
  unfold Plane.LamP
  rw [h2, value_raw2, denominator_prod]
  refine congrArg _ ?_
  refine extra_prod (n := n) (m := m) (k := k) (u := u) (x₀ := x₀)
    (fun d ζ _ => Raw.phiH (ζ + (d + 1 : ℕ) * a.η) * Raw.phiH (ζ - (d + 1 : ℕ) * a.η))
    (fun k x _ => Raw.phiH (x + Plane.phD α k * Complex.I + Plane.Src.dimD α k * Plane.etaP α) *
      Raw.phiH (x + Plane.phD α k * Complex.I - Plane.Src.dimD α k * Plane.etaP α)) 0 ?_ ?_
  · have h := Qs_pair (η := a.η) j 1 (u + (m + 1 : ℕ) * a.η) (u - (m + 1 : ℕ) * a.η)
    rw [Column.Qs_one, Column.Qs_one, Column.Qs_one, Column.Qs_one] at h
    rw [hη, hd, hj, ← h]
    congr 2 <;> ring
  · intro c
    rw [hη, dimD_two, (Plane.Src.thermal_row α).2]
    push_cast
    rw [zero_mul, add_zero]

end Fusion

/-! ### The mixed derivative in (3.19) -/

section Mixed
variable {a : Angle} {α : ℝ} {J k m n : ℕ} {z x₀ : ℝ} {u : ℂ}

/-- λ_1 = w_1 and λ_{i+1} = c w_{i+1}. -/
def scaleL (c : ℂ) (n : ℕ) : (Fin (n+1) → ℂ) →L[ℂ] (Fin (n+1) → ℂ) :=
  ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.proj 0) fun i => c • ContinuousLinearMap.proj i.succ :
    Fin (n+1) → (Fin (n+1) → ℂ) →L[ℂ] ℂ)

theorem scaleL_apply (c : ℂ) (w : Fin (n+1) → ℂ) :
    scaleL c n w = Fin.cons (w 0) fun i => c * w i.succ := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem scale_first (c : ℂ) : lastFirst n (scaleL c n (direction 0)) = direction (Fin.last n) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [lastFirst_last, scaleL_apply, Fin.cons_zero]
    unfold direction; rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [lastFirst_castSucc, scaleL_apply, Fin.cons_succ]
    unfold direction
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), Pi.single_eq_of_ne (Fin.castSucc_ne_last i), mul_zero]

theorem scale_succ (c : ℂ) (j : Fin n) : lastFirst n (scaleL c n (direction j.succ)) = c • direction j.castSucc := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [lastFirst_last, scaleL_apply, Fin.cons_zero, Pi.smul_apply]
    unfold direction
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm, smul_zero]
  · rw [lastFirst_castSucc, scaleL_apply, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
    unfold direction
    by_cases h : i = j
    · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (fun e => h (Fin.succ_injective _ e)), Pi.single_eq_of_ne (fun e => h (Fin.castSucc_injective _ e))]

theorem value_analytic {N : ℕ} {d : Fin N → ℕ} {ζ : Variables N} (A : Eigenline d a z ζ) : AnalyticAt ℂ A.value 0 := by
  have h1 : AnalyticAt ℂ (fun b : Variables N => (b, A.w b)) 0 := analyticAt_id.prod A.analytic
  have h2 := W_analytic d a.η z ζ (A.w 0)
  exact (analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun b : Variables N => (b, A.w b)) (x := 0) h2 h1)) (distinguished d)

/-- Mixed derivatives of a function of the displacements in the order of `Extra.size` and in the order of `Plane.LamP`. -/
theorem mixed_extra (η : ℂ) {G : Variables (n+1) → ℂ} (hG : AnalyticAt ℂ G 0) :
    Taylor.mixed (n+1) (fun w : Fin (n+1) → ℂ => G (lastFirst n (scaleL (2 * Complex.sinh η) n w))) =
      Jets.mixed (Extra.displacement η n) Finset.univ G 0 := by
  set L : (Fin (n+1) → ℂ) →L[ℂ] Variables (n+1) := (lastFirst n).comp (scaleL (2 * Complex.sinh η) n) with hL
  have h0 : L 0 = 0 := map_zero _
  have h1 : AnalyticAt ℂ G (L 0) := by rw [h0]; exact hG
  have h2 : AnalyticAt ℂ (fun w => G (L w)) 0 := h1.comp (L.analyticAt 0)
  change Taylor.mixed (n+1) (fun w => G (L w)) = _
  rw [mixed_fold h2, (dirFold_comp L _ h1).self_of_nhds]
  beta_reduce
  rw [h0, Jets.mixed, Fin.sort_univ, ← List.foldr_map (f := Extra.displacement η n) (g := fun v g => Jets.partialAt v g)]
  change _ = dirFold _ G 0
  refine (dirFold_perm ?_ hG).self_of_nhds
  have e1 : (L ∘ direction) 0 = Extra.displacement η n (Fin.last n) := by
    rw [Extra.extra_direction]; exact scale_first _
  have e2 : (L ∘ direction) ∘ Fin.succ = Extra.displacement η n ∘ Fin.castSucc := by
    funext i
    exact (scale_succ _ i).trans (Extra.thermal_direction η i).symm
  have e3 : ((List.finRange (n+1)).map direction).map L =
      (L ∘ direction) 0 :: (List.finRange n).map ((L ∘ direction) ∘ Fin.succ) := by
    rw [List.map_map, List.finRange_succ, List.map_cons, List.map_map]
  have e4 : (List.finRange (n+1)).map (Extra.displacement η n) =
      (List.finRange n).map (Extra.displacement η n ∘ Fin.castSucc) ++ [Extra.displacement η n (Fin.last n)] := by
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
  rw [e3, e4, e1, e2]
  exact (List.perm_append_singleton _ _).symm

/-- **∂_{β_1}⋯∂_{β_n}∂_λ log Λ at zero**: the mixed derivative of `Plane.RespPlane.coeff` is the one of `ExtraResponse`. -/
theorem mixed_LamP (A : Extra.Line n m a z u) (hA : A.value 0 = 2 * Complex.cosh ((z:ℂ)/2)) (ht : a.t = π * α)
    (hd : Plane.Src.dimD α k = m+1) {j : ℤ} (hj : (x₀:ℂ) + Plane.phD α k * Complex.I = u + j * (2 * π * Complex.I)) :
    Taylor.mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (Plane.LamP α (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0)
      (extR A α k x₀) (Fin.cons (w 0) fun i => 2 * Complex.I * Real.sin (π * α) * w i.succ))) =
        Jets.mixed (Extra.displacement a.η n) Finset.univ (fun l => Complex.log (A.value l)) 0 := by
  have hs : 2 * Complex.sinh a.η = 2 * Complex.I * Real.sin (π * α) := by
    rw [← ht]
    change 2 * Complex.sinh (Complex.I * a.t) = _
    rw [mul_comm Complex.I, Complex.sinh_mul_I, ← Complex.ofReal_sin]; ring
  have h1 : A.value 0 ∈ Complex.slitPlane := by
    have e : A.value 0 = ((2 * Real.cosh (z/2) : ℝ) : ℂ) := by rw [hA]; push_cast; rfl
    rw [e]
    exact Complex.ofReal_mem_slitPlane.2 (by have := Real.cosh_pos (z/2); positivity)
  rw [← mixed_extra a.η ((value_analytic A).clog h1)]
  refine congrArg (Taylor.mixed (n+1)) (funext fun w => congrArg Complex.log ?_)
  rw [LamP_extra A ht hd hj, scaleL_apply, hs]

end Mixed

/-! ### `Plane.RespPlane` at a rational angle -/

section Resp
open StringsIX.Resonance.Opp.General (dLimit)
open Product.ScalarQuotient (Interior)
open Step61.Site.Fusion.Spin.MetricForm
open StringsIX.SplitIX (interior_of_strip)
open Plane (len isLen_len)
open StringsIX.Resonance.Model (BergamaschiChen linkTemperature)
open Inv (centre_eq)

/-- The coprime integers p, s are determined by the angle πp/s. -/
theorem angle_unique {a a' : Angle} (h : a.t = a'.t) : a = a' := by
  obtain ⟨p, s, hs, hc⟩ := a
  obtain ⟨p', s', hs', hc'⟩ := a'
  have h1 : (s:ℝ) ≠ 0 := by positivity
  have h2 : (s':ℝ) ≠ 0 := by positivity
  have h3 : p * s' = p' * s := by
    have h4 : (p:ℝ) * π / s = p' * π / s' := h
    rw [div_eq_div_iff h1 h2] at h4
    have h5 : (p:ℝ) * s' = p' * s := by
      refine mul_right_cancel₀ Real.pi_ne_zero ?_
      linear_combination h4
    exact_mod_cast h5
  have h4 : s ∣ s' := hc.symm.dvd_of_dvd_mul_left (h3 ▸ Dvd.intro_left p' rfl)
  have h5 : s' ∣ s := hc'.symm.dvd_of_dvd_mul_left (h3 ▸ Dvd.intro_left p rfl)
  obtain rfl := Nat.dvd_antisymm h4 h5
  obtain rfl := Nat.eq_of_mul_eq_mul_right (by omega) h3
  rfl

/-- A rational α in (0, 1/2] is p/s with coprime integers p and s > 1. -/
theorem exists_angle {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hq : ¬ Irrational α) : ∃ a : Angle, a.t = π * α := by
  obtain ⟨q, rfl⟩ := not_not.1 hq
  have hq0 : 0 < q := by exact_mod_cast h0
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have h2 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    have : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by rw [Int.toNat_of_nonneg (Rat.num_pos.2 hq0).le]
    exact_mod_cast this
  have h3 : (q:ℝ) = (q.num.toNat : ℝ) / q.den := by rw [h2]; exact Rat.cast_def q
  have h4 : 1 ≤ q.num.toNat := by have := Rat.num_pos.2 hq0; omega
  refine ⟨⟨q.num.toNat, q.den, ?_, ?_⟩, ?_⟩
  · have h5 := h1
    rw [h3, div_le_iff₀ hd] at h5
    have h6 : 2 * q.num.toNat ≤ q.den := by
      have : (2:ℝ) * q.num.toNat ≤ q.den := by linarith
      exact_mod_cast this
    omega
  · have h5 := q.reduced
    rwa [show q.num.natAbs = q.num.toNat by have := Rat.num_pos.2 hq0; omega] at h5
  · change (q.num.toNat : ℝ) * π / q.den = π * q
    rw [h3]; ring

theorem angle_rational {a : Angle} {α : ℝ} (ha : a.t = π * α) : ¬ Irrational α := by
  have h : α = ((a.p / a.s : ℚ) : ℝ) := by
    refine mul_left_cancel₀ Real.pi_ne_zero (ha.symm.trans ?_)
    change (a.p:ℝ) * π / a.s = _
    push_cast; ring
  rw [h]
  exact Rat.not_irrational _

theorem dMean_eq {M : ℕ} {t t' : ℝ} (h : t' = t) (hi : Interior (M+1) (Line.anisotropy t')) (ph : Bool) (b z : ℝ) (ζ : ℂ) :
    dMean M t ph b z ζ = dLimit M hi b z (ζ + (Line.phase ph : ℂ) * Complex.I) := by
  subst h
  exact dite_eq_left hi

/-- Analyticity in b of d_{D_k}(x₀ + iφ_{D_k}; b, z) from the two estimates of Bergamaschi and Chen at all temperatures. -/
theorem dMean_analytic {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α) {x₀ : ℝ} (hx : x₀ ≠ 0)
    (z : ℝ) (hc : ∀ b, BergamaschiChen (linkTemperature b z (Real.cos (π*α)))) :
    AnalyticOnNhd ℝ (fun b : ℝ => dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀) Set.univ := by
  obtain ⟨M, hM, hpos, -⟩ := row_conditions h0 h1 hk hk2
  have hi : Interior (M+1) (Line.anisotropy (π*α)) := interior_of_strip hpos
  have hA := (isLen_len h0 h1).adm hk hk2
  obtain ⟨j, hj⟩ := phase_parity α k
  have hb : Plane.phD α k = Line.phase (parityD α k) + 2 * π * j := by rw [(centre_eq α k).1, hj]; ring
  have h2 := admissible_row hA hk le_rfl (M := M) hM.symm hb (y := 0)
    (by rw [abs_zero]; have := (hA.inv k le_rfl).c_pos; positivity)
  have h3 := dLimit_analytic (phaseBit := parityD α k) (v := x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I) hi
    (by simpa using hx) (by simpa using h2) z hc
  rw [hM]
  have e : (fun b : ℝ => dMean (M + 2 - 2) (π*α) (parityD α k) b z x₀) =
      fun b => dLimit M hi b z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I) := funext fun b => dMean_eq rfl hi _ b z x₀
  rw [e]
  exact h3

end Resp
end ExtraPair

section Results
open ExtraPair
open StringsIX.QtmClose (Angle)
open StringsIX.QtmClose.Expansion
open Step61.Site.Fusion.Spin.MetricForm
open Product.ScalarQuotient (Interior)
open StringsIX.SplitIX (interior_of_strip)
open StringsIX.Resonance.Model (BergamaschiChen linkTemperature)
open Plane (len)
open Inv (centre_eq)

/-- **`Plane.RespPlane` for d_{D_k}** at a rational angle α = p/s ∈ (0, 1/2] and x₀ ≠ 0, for every row k of the table and all real
z: the Taylor coefficients of b ↦ d_{D_k}(x₀ + iφ_{D_k}; b, z) at b = 0 are those of the column with n temperature pairs and one
extra pair, whose fused eigenvalues satisfy (3.20)-(3.23) and (4.29).  The premises are the simplicity of the leading eigenvalue
at zero displacement, the second line of (3.19) and the analyticity in b. -/
theorem respPlane_extra {α z x₀ : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α) (hx : x₀ ≠ 0)
    {a : Angle} (ha : a.t = π * α)
    (hS : ExtraSimple (Inv.dimR α k - 1) a z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I))
    (hR : ExtraResponse (Inv.dimR α k - 2) a z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I))
    (hA : AnalyticOnNhd ℝ (fun b : ℝ => dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀) Set.univ) :
    Plane.RespPlane α z k x₀ fun b => dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀ := by
  refine ⟨hA, fun J p hC hp n => ?_⟩
  obtain ⟨a', hp', hs', ht'⟩ := angle_of hC hp
  obtain rfl := angle_unique (ha.trans ht'.symm)
  have hkJ : k ≤ J := by
    have h2 := hC.isLen.eq_len
    rw [← h2] at hk2
    exact_mod_cast hk2
  obtain ⟨M, hM, hpos, -⟩ := row_conditions h0 h1 hk hk2
  have hd : Plane.Src.dimD α k = (M+1)+1 := hM
  have hms : M+1 < a.s := by
    have := Plane.Src.dimD_mono (α := α) hk hkJ
    omega
  rw [hM] at hS hR ⊢
  have hu : ((x₀:ℂ) + (Line.phase (parityD α k) : ℂ) * Complex.I).re ≠ 0 := by simpa using hx
  obtain ⟨j, hj⟩ := phase_parity α k
  have hj' : (x₀:ℂ) + Plane.phD α k * Complex.I =
      ((x₀:ℂ) + (Line.phase (parityD α k) : ℂ) * Complex.I) + j * (2 * π * Complex.I) := by
    rw [(centre_eq α k).1, hj]; push_cast; ring
  obtain ⟨A, hA0, -⟩ := Extra.closure (Nat.succ_pos M) hms hu (hS n)
  have hi : Interior (M+1) (Line.anisotropy a.t) := by rw [ha]; exact interior_of_strip hpos
  refine ⟨extU A, extT A, extR A α k x₀, hp' ▸ fusionP_extra A hs'.symm ha hd (Nat.succ_pos M) hms hu hj', ?_⟩
  rw [mixed_LamP A hA0 ha hd hj']
  refine (hR hi n A).trans ?_
  refine congrArg (fun f => iteratedDeriv n f 0) (funext fun b => ?_)
  exact (dMean_eq ha hi _ b z x₀).symm

/-- `Plane.RespPlane` for d_{D_k} with the analyticity in b from the estimates of Bergamaschi and Chen at all temperatures. -/
theorem respPlane_clustering {α z x₀ : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α) (hx : x₀ ≠ 0)
    {a : Angle} (ha : a.t = π * α)
    (hS : ExtraSimple (Inv.dimR α k - 1) a z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I))
    (hR : ExtraResponse (Inv.dimR α k - 2) a z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I))
    (hc : ∀ b, BergamaschiChen (linkTemperature b z (Real.cos (π*α)))) :
    Plane.RespPlane α z k x₀ fun b => dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀ :=
  respPlane_extra h0 h1 hk hk2 hx ha hS hR (dMean_analytic h0 h1 hk hk2 hx z hc)

/-- **(P3) at a rational angle**: Im d_{D_k}(x₀ + iφ_{D_k}; b, z) = π f_{D_k}(x₀) for every row k of the table, x₀ ≠ 0 and all
real b, z, from `ExtraSimple`, `ExtraResponse` and the analyticity in b. -/
theorem imag_extra {α z x₀ : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α) (hx : x₀ ≠ 0)
    {a : Angle} (ha : a.t = π * α)
    (hS : ExtraSimple (Inv.dimR α k - 1) a z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I))
    (hR : ExtraResponse (Inv.dimR α k - 2) a z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I))
    (hA : AnalyticOnNhd ℝ (fun b : ℝ => dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀) Set.univ) (b : ℝ) :
    (dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀).im = π * Plane.fDf α (fun i => (Plane.hole α b z i).fn) k x₀ :=
  imag_rational h0 h1 (angle_rational ha) hk hk2 (respPlane_extra h0 h1 hk hk2 hx ha hS hR hA) b

end Results

#print axioms ExtraPair.fusionP_extra
#print axioms ExtraPair.mixed_LamP
#print axioms respPlane_extra
#print axioms respPlane_clustering
#print axioms imag_extra
end XXZ.AnnalsGibbs.TBA.Bridge
end
