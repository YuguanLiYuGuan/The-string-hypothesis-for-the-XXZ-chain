import AnnalsGibbs.ClaudeTBAPeriod
import AnnalsGibbs.ClaudeTBAPsi
import AnnalsGibbs.ClaudeTBAStrJ
import AnnalsGibbs.ClaudeTBAPlaneX
import AnnalsGibbs.ClaudeTBAPlaneTail
import AnnalsGibbs.ClaudeTBAKi
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
The potential of the string measure (1.6) for 0 < α ≤ 1/2, and (5.3) for this measure (09_segments.tex:72-74,
13_matching.tex:1-31).

Let V be the potential of the measure (1.6) on ℝ × ℝ/2πℤ, a = πα.  Heights are written as π + s.

1. For every table, finite or infinite, the function S of the measure satisfies the relation (5.28) of every row at every
frequency q ≠ 0 (`sF_strings`).  The recursion of the rows gives (5.3) at the lengths u_r, v_r and D_r in Fourier space
(`SF.uv`, `SF.d`), and Fourier inversion gives (5.3) for every |y| ≤ πc_r and almost every x (`rowD`, `rowU`, `rowV`).  In
particular the measure (1.6) satisfies `DRow` at every row (`dRow_strings`).

2. If the densities are continuous and Σ_i u_i sup ρ_i < ∞, then V is continuous on ℝ × ℝ/2πℤ (`VC_strings_cont`).  At the
solution of (4.22) this holds for every rational angle, and for every irrational angle if z ≠ 0 (`potE_cont`).  Then (5.3)
holds at every point (`rowD_all`, `rowU_all`, `rowV_all`, `string_potential`).

3. For an irrational angle and every z the difference 𝒟(x,ϑ) = V(x+i(ϑ-a)) - V(x+i(ϑ+a)) has a continuous version away from
the height ϑ = π (`Dc_ae`, `Dc_cont`): a string of length u_j enters only with its two ends, so that the sum over the rows
needs only Σ_j ∫ρ_j < ∞.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg Species Raw

variable {α : ℝ} {Λ : ℕ∞} {J : ℕ} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {μ : Measure Cyl} {q : ℝ} {F : ℕ → ℂ} {S : ℝ → ℂ}

/-! ### Integrable functions with the same transform -/

/-- An integrable function is determined almost everywhere by its transform at the frequencies q ≠ 0. -/
theorem ae_of_ft {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (h : ∀ q : ℝ, q ≠ 0 → Plane.ft f q = Plane.ft g q) :
    f =ᵐ[volume] g := by
  set p : ℝ → ℝ := fun x => max (f x - g x) 0 with hp
  set n : ℝ → ℝ := fun x => max (g x - f x) 0 with hn
  have ip : Integrable p := (hf.sub hg).pos_part
  have i_n : Integrable n := (hg.sub hf).pos_part
  have e : ∀ x, f x + n x = g x + p x := fun x => by
    simp only [hp, hn]
    rcases le_total (f x) (g x) with h1 | h1
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have h1 : ∀ q : ℝ, q ≠ 0 → Plane.ft p q = Plane.ft n q := fun q hq => by
    have a1 := Plane.ft_add hf i_n q
    have a2 := Plane.ft_add hg ip q
    simp only [e] at a1
    rw [a2, h q hq] at a1
    exact add_left_cancel a1
  haveI : IsFiniteMeasure (dens p) := isFiniteMeasure_withDensity_ofReal ip.2
  haveI : IsFiniteMeasure (dens n) := isFiniteMeasure_withDensity_ofReal i_n.2
  have h2 : dens p = dens n := by
    refine Measure.ext_of_charFun
      (Continuous.ext_on (dense_compl_singleton (0:ℝ)) continuous_charFun continuous_charFun fun q hq => ?_)
    rw [charFun_densF ip (Eventually.of_forall fun x => le_max_right _ _),
      charFun_densF i_n (Eventually.of_forall fun x => le_max_right _ _), h1 q hq]
  have h3 := (withDensity_eq_iff ip.aemeasurable.ennreal_ofReal i_n.aemeasurable.ennreal_ofReal
    (by exact ip.lintegral_lt_top.ne)).1 h2
  filter_upwards [h3] with x hx
  have h4 := (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).1 hx
  have h5 := e x
  simp only [hp, hn] at h4 h5
  linarith

/-! ### Fourier inversion almost everywhere -/

/-- ∫ g(x) (2π)⁻¹ ∫ Φ(κ) e^{-iκx} dκ dx = (2π)⁻¹ ∫ Φ(κ) ĝ(-κ) dκ for integrable Φ and g. -/
theorem fext_pairing {Φ : ℝ → ℂ} (hΦ : Integrable Φ) {g : ℝ → ℝ} (hg : Integrable g) :
    ∫ x : ℝ, fext Φ x * (g x : ℂ) = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ κ : ℝ, Φ κ * Plane.ft g (-κ) := by
  have h1 : Integrable (Function.uncurry fun (x κ : ℝ) => Φ κ * (g x : ℂ) * Complex.exp (-(κ * x * Complex.I)))
      ((volume : Measure ℝ).prod volume) := by
    have h2 : Integrable (fun p : ℝ × ℝ => Φ p.2 * (g p.1 : ℂ)) ((volume : Measure ℝ).prod volume) := by
      refine ((hg.ofReal (𝕜 := ℂ)).mul_prod hΦ).congr (Eventually.of_forall fun p => ?_)
      exact mul_comm _ _
    have hc : Continuous fun p : ℝ × ℝ => Complex.exp (-(p.2 * p.1 * Complex.I)) := by fun_prop
    refine h2.mul_bdd (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have := norm_wave p.2 p.1
    rw [Complex.ofReal_im, mul_zero, Real.exp_zero] at this
    exact this.le
  have h3 := integral_integral_swap h1
  have e1 : ∀ x : ℝ, fext Φ x * (g x : ℂ) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ κ : ℝ, Φ κ * (g x : ℂ) * Complex.exp (-(κ * x * Complex.I)) := fun x => by
    unfold fext
    rw [mul_assoc, ← integral_mul_const]
    refine congrArg _ (integral_congr_ae (Eventually.of_forall fun κ => ?_))
    beta_reduce; ring
  simp only [e1]
  rw [integral_const_mul, h3]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun κ => ?_))
  beta_reduce
  unfold Plane.ft
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [show (((-κ : ℝ) : ℂ) * x * Complex.I) = -(κ * x * Complex.I) by push_cast; ring]
  ring

/-- The transform of a smooth function with compact support is integrable. -/
theorem ft_smooth {φ : ℝ → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) : CI φ ∧ Integrable (Plane.ft φ) := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous h.continuous
  refine ⟨⟨h.continuous, h.continuous.integrable_of_hasCompactSupport hc, ⟨B, fun x => by simpa using hB x⟩⟩, ?_⟩
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x => (φ x : ℂ) := Complex.ofRealCLM.contDiff.comp h
  have h2 : HasCompactSupport fun x => (φ x : ℂ) := hc.comp_left (g := fun y : ℝ => (y : ℂ)) Complex.ofReal_zero
  have h3 : Integrable (FourierTransform.fourier fun x => (φ x : ℂ)) := by
    have := (FourierTransform.fourier (h2.toSchwartzMap h1)).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe] at this
  have h4 := h3.comp_mul_left' (R := -(2 * π)⁻¹) (by simp [Real.pi_ne_zero])
  refine h4.congr (Eventually.of_forall fun κ => ?_)
  beta_reduce
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold Plane.ft
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [smul_eq_mul]
  congr 2
  push_cast
  have : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- Fourier inversion: an integrable function with an integrable transform is its inverse transform almost everywhere. -/
theorem fext_ae {g : ℝ → ℝ} (hg : Integrable g) (hG : Integrable (Plane.ft g)) : ∀ᵐ x : ℝ, fext (Plane.ft g) x = (g x : ℂ) := by
  have hc : Continuous fun x : ℝ => fext (Plane.ft g) x := by
    unfold fext
    refine continuous_const.mul ?_
    refine continuous_of_dominated (bound := fun κ => ‖Plane.ft g κ‖) (fun x => (osc_bdd hG x).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun κ => ?_) hG.norm (Eventually.of_forall fun κ => by fun_prop)
    have := norm_wave κ x
    rw [Complex.ofReal_im, mul_zero, Real.exp_zero] at this
    rw [norm_mul, this, mul_one]
  refine ae_eq_of_integral_contDiff_smul_eq (f := fun x : ℝ => fext (Plane.ft g) x) (f' := fun x => (g x : ℂ))
    hc.locallyIntegrable (hg.ofReal (𝕜 := ℂ)).locallyIntegrable fun φ hφ hs => ?_
  obtain ⟨h1, h2⟩ := ft_smooth hφ hs
  have h3 := fext_pairing hG h1.int
  have h4 := fext_pairing h2 hg
  simp only [fext_ft h1 h2] at h4
  have h5 := integral_neg_eq_self (fun κ : ℝ => Plane.ft φ κ * Plane.ft g (-κ)) (volume : Measure ℝ)
  simp only [neg_neg] at h5
  rw [← h5] at h4
  calc ∫ x, φ x • fext (Plane.ft g) x = ∫ x : ℝ, fext (Plane.ft g) x * (φ x : ℂ) :=
        integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; rw [Complex.real_smul, mul_comm])
    _ = ∫ x : ℝ, (φ x : ℂ) * (g x : ℂ) := by
        rw [h3, h4]
        refine congrArg _ (integral_congr_ae (Eventually.of_forall fun κ => ?_))
        beta_reduce; ring
    _ = ∫ x, φ x • (g x : ℂ) := integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; rw [Complex.real_smul])

/-! ### The strings in the coordinates (θ,x) -/

/-- The string measure of (1.6) on the cylinder with its two ends. -/
def cylT (α : ℝ) (Λ : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : Measure Cyl :=
  (Plane.target α Λ ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl)

theorem targetN_fin (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) : IsFiniteMeasure (Plane.target α Λ ρ τ) :=
  strT_finite (Dn_of_competitor hL C) fun i r => by fun_prop

theorem cylT_fin (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) : IsFiniteMeasure (cylT α Λ ρ τ) := by
  haveI := targetN_fin hL C
  unfold cylT
  infer_instance

theorem mC_cylT (α : ℝ) (Λ : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) :
    mC (cylT α Λ ρ τ) = (Plane.target α Λ ρ τ).map Prod.swap := by
  unfold mC cylT
  rw [show (fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl)) = Sum.inl ∘ Prod.swap from rfl,
    ← Measure.map_map measurable_inl measurable_swap, inl_emb.comap_map]

/-- The angles of a string are symmetric: θ_{len+1-r} = -θ_r modulo 2π. -/
theorem angle_flip (α : ℝ) (i : Species) {r : ℕ} (hr : r ≤ i.len α + 1) :
    ((angle α i (i.len α + 1 - r) : ℝ) : Circ) = -((angle α i r : ℝ) : Circ) := by
  obtain ⟨m, hm⟩ := i.phase_int (α := α)
  rw [← AddCircle.coe_neg]
  refine coe_eq (-m) ?_
  unfold angle
  unfold Species.phase at hm
  rw [Nat.cast_sub hr]
  push_cast
  linear_combination (-2:ℝ) * hm

/-- The string measure is invariant under θ ↦ -θ. -/
theorem target_flip (α : ℝ) (Λ : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) :
    (Plane.target α Λ ρ τ).map (fun p => (p.1, -p.2)) = Plane.target α Λ ρ τ := by
  unfold Plane.target
  rw [Asg.strT_map volume _ _ (fun i r => by fun_prop) (by fun_prop)]
  unfold strT
  congr 1
  funext i
  have e : ∀ r ∈ Finset.Icc 1 (i.1.len α), i.1.len α + 1 - r ∈ Finset.Icc 1 (i.1.len α) := fun r hr => by
    rw [Finset.mem_Icc] at hr ⊢; omega
  have e' : ∀ r ∈ Finset.Icc 1 (i.1.len α), i.1.len α + 1 - (i.1.len α + 1 - r) = r := fun r hr => by
    rw [Finset.mem_Icc] at hr; omega
  refine Finset.sum_bij' (fun r _ => i.1.len α + 1 - r) (fun r _ => i.1.len α + 1 - r) e e e' e' fun r hr => ?_
  have hr' := (Finset.mem_Icc.1 hr).2
  beta_reduce at hr' ⊢
  rw [angle_flip α i.1 (by omega)]

theorem cylT_refl (α : ℝ) (Λ : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : (cylT α Λ ρ τ).map reflCyl = cylT α Λ ρ τ := by
  unfold cylT
  rw [Measure.map_map meas_reflCyl (by fun_prop)]
  conv_rhs => rw [← target_flip, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-! ### The function S of an infinite table -/

/-- Integrals of f(θ) e^{iqx} with respect to the string measure of an infinite table. -/
theorem strS_int (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ) (q : ℝ) {f : Circ → ℂ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ θ, ‖f θ‖ ≤ B) :
    HasSum (fun j : ℕ =>
        (∑ r ∈ Finset.Icc 1 ((Species.U (j+1)).len α), f ((angle α (.U (j+1)) r : ℝ) : Circ)) * Plane.ft (ρ (j+1)) q)
      (∫ p, f p.1 * Complex.exp (q * p.2 * Complex.I) ∂(strS α ρ τ)) := by
  have hm : Measurable fun p : Circ × ℝ => f p.1 * Complex.exp (q * p.2 * Complex.I) :=
    (hf.comp measurable_fst).mul (by fun_prop)
  obtain ⟨F, hF⟩ : ∃ F : ℝ × Circ → ℂ, F = fun y => f y.2 * Complex.exp (q * y.1 * Complex.I) := ⟨_, rfl⟩
  have hFm : Measurable F := by rw [hF]; exact (hf.comp measurable_snd).mul (by fun_prop)
  have hFB : ∀ y, ‖F y‖ ≤ B := fun y => by
    rw [hF]
    beta_reduce
    rw [norm_mul, show (q * y.1 * Complex.I : ℂ) = ((q * y.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I,
      mul_one]
    exact hB _
  have h1 := strT_hasSum (Dn_of_competitor hL C) (pt := fun i r x => (x, ((angle α i.1 r : ℝ) : Circ))) (fun i r => by fun_prop)
    hFm hFB
  have h3 : ∀ i : Species, ∑ r ∈ Finset.Icc 1 (i.len α), ∫ x, (spd ρ τ i x : ℂ) * F (x, ((angle α i r : ℝ) : Circ)) =
      (∑ r ∈ Finset.Icc 1 (i.len α), f ((angle α i r : ℝ) : Circ)) * Plane.ft (spd ρ τ i) q := fun i => by
    rw [hF]
    beta_reduce
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold Plane.ft
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce; ring
  simp only [h3] at h1
  have h5 : ∫ p, f p.1 * Complex.exp (q * p.2 * Complex.I) ∂(strS α ρ τ) = ∫ y, F y ∂(Plane.target α ⊤ ρ τ) := by
    have h6 := integral_map (μ := Plane.target α ⊤ ρ τ) measurable_swap.aemeasurable hm.aestronglyMeasurable
    unfold strS
    rw [h6]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [hF]
    simp only [Prod.fst_swap, Prod.snd_swap]
  rw [h5]
  exact (spTop.hasSum_iff).2 h1

/-- S(π+s-a) - S(π+s+a) = -gS(s) for the strings of an infinite table. -/
theorem SS_strS (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ) {q : ℝ} (hq : q ≠ 0) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ π) :
    SS q (strS α ρ τ) ((π + (s - π*α) : ℝ) : Circ) - SS q (strS α ρ τ) ((π + (s + π*α) : ℝ) : Circ) =
      -Plane.gS α T ρ τ q s := by
  have hπ := Real.pi_pos
  have hs : Real.sinh (π * q) ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero hπ.ne' hq
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ θ, ‖(EC q θ : ℂ)‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_range (EC_cont q)).isBounded.exists_norm_le
    exact ⟨B, fun θ => by rw [Complex.norm_real]; exact hB _ ⟨θ, rfl⟩⟩
  have hm : ∀ θ, Measurable fun θ' : Circ => (EC q (θ - θ') : ℂ) := fun θ =>
    (Complex.continuous_ofReal.comp ((EC_cont q).comp (continuous_const.sub continuous_id))).measurable
  have h1 := (strS_int hL C q (hm ((π + (s - π*α) : ℝ) : Circ)) (fun θ => hB _)).sub
    (strS_int hL C q (hm ((π + (s + π*α) : ℝ) : Circ)) (fun θ => hB _))
  have t1 : ∀ j : ℕ,
      (∑ r ∈ Finset.Icc 1 ((Species.U (j+1)).len α),
          (EC q (((π + (s - π*α) : ℝ) : Circ) - ((angle α (.U (j+1)) r : ℝ) : Circ)) : ℂ)) *
          Plane.ft (ρ (j+1)) q -
        (∑ r ∈ Finset.Icc 1 ((Species.U (j+1)).len α),
            (EC q (((π + (s + π*α) : ℝ) : Circ) - ((angle α (.U (j+1)) r : ℝ) : Circ)) : ℂ)) *
          Plane.ft (ρ (j+1)) q =
      -(2 * Real.sinh (q * (π - s))) * ((((row α (j+1)).σ * Plane.Sh (row α (j+1)).A q : ℝ) : ℂ) * Plane.ft (ρ (j+1)) q) -
        2 * tailT α ρ q s j := fun j => by
    obtain ⟨b1, b2⟩ := wid_bounds hL ⟨.U (j+1), ⟨by omega, le_top⟩⟩
    have b1 : 0 < (row α (j+1)).A := b1
    have b2 : (row α (j+1)).A ≤ 1 - α := b2
    have h3 := spec_tele α (.U (j+1)) q s
    have h4 := EC_pair hq b1.le (by linarith [hL.pos]) (Plane.sg_cases α (j+1)) s0 s1
    have h5 := congrArg (fun y : ℝ => (y : ℂ)) (h3.trans h4)
    beta_reduce at h5
    rw [Finset.sum_sub_distrib] at h5
    push_cast at h5
    rw [← sub_mul, h5]
    unfold tailT Plane.Sh
    rw [ite_eq_right hq]
    have hs' : (Complex.sinh (π * q) : ℂ) ≠ 0 := by rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]; exact_mod_cast hs
    split_ifs
    · push_cast
      rw [show (π:ℂ) * (row α (j+1)).A * q = q * (π * (row α (j+1)).A) by ring]
      field_simp
      ring
    · push_cast
      rw [show (π:ℂ) * (row α (j+1)).A * q = q * (π * (row α (j+1)).A) by ring]
      field_simp
      ring
  simp only [t1] at h1
  have h2 := (C.first_row hL q).mul_left (-(2 * Real.sinh (q * (π - s))) : ℂ)
  have h6 := h2.sub h1
  simp only [sub_sub_cancel] at h6
  have h7 := h6.tsum_eq
  rw [tsum_mul_left] at h7
  unfold SS Plane.gS
  rw [h7]
  ring

/-! ### The rows at one frequency -/

/-- Data of the potential at one frequency q, at the offset s from the phase π: S is even and 2π-periodic, and
S(s-a) - S(s+a) is minus the combination (5.28) on the interval πA_r ≤ s ≤ π(A_r+c_r) of every row. -/
structure SF (α : ℝ) (Λ : ℕ∞) (q : ℝ) (F : ℕ → ℂ) (S : ℝ → ℂ) : Prop where
  per : ∀ s, S (s + 2*π) = S s
  even : ∀ s, S (-s) = S s
  cmb : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ s, π * (row α r).A ≤ s → s ≤ π * ((row α r).A + (row α r).c) →
    S (s - π*α) - S (s + π*α) = -comb α F q s r

theorem d_step {a A c σ : ℝ} {U V D : ℂ} (hσ : σ = 1 ∨ σ = -1) (hev : ∀ s, S (-s) = S s) (hc : 0 ≤ c) (hcA : c ≤ A)
    (hr : ∀ s, π * A ≤ s → s ≤ π * (A + c) → S (s - a) - S (s + a) = -(Real.sinh (q * (s - π * A)) * U +
      Real.sinh (q * (s - π * c)) * V - Real.sinh (q * (s - π * (A + c))) * D))
    (hU : ∀ y, |y| ≤ π * c → S (y - σ * π * A - a) - S (y + σ * π * A + a) = -(Real.sinh (q * y) * U))
    (hV : ∀ y, |y| ≤ π * A → S (y + σ * π * c - a) - S (y - σ * π * c + a) = -(Real.sinh (q * y) * V)) :
    ∀ y, |y| ≤ π * c → S (y - σ * π * (A - c) - a) - S (y + σ * π * (A - c) + a) = -(Real.sinh (q * y) * D) := by
  have hπ := Real.pi_pos
  have hπc := mul_nonneg hπ.le hc
  have hπA := mul_le_mul_of_nonneg_left hcA hπ.le
  -- one half of the range
  have key : ∀ y, |y| ≤ π * c → σ * y ≤ 0 →
      S (y - σ * π * (A - c) - a) - S (y + σ * π * (A - c) + a) = -(Real.sinh (q * y) * D) := by
    intro y hy h0
    obtain ⟨y1, y2⟩ := abs_le.1 hy
    rcases hσ with rfl | rfl
    · rw [one_mul] at h0
      have e1 := hU (y + π * c) (by rw [abs_le]; constructor <;> linarith)
      have e2 := hV (y + π * A) (by rw [abs_le]; constructor <;> linarith)
      have e3 := hr (y + π * (A + c)) (by linarith [mul_add π A c]) (by linarith)
      rw [show y + π * c - 1 * π * A - a = y - 1 * π * (A - c) - a by ring,
        show y + π * c + 1 * π * A + a = y + π * (A + c) + a by ring] at e1
      rw [show y + π * A + 1 * π * c - a = y + π * (A + c) - a by ring,
        show y + π * A - 1 * π * c + a = y + 1 * π * (A - c) + a by ring] at e2
      rw [show q * (y + π * (A + c) - π * A) = q * (y + π * c) by ring,
        show q * (y + π * (A + c) - π * c) = q * (y + π * A) by ring,
        show q * (y + π * (A + c) - π * (A + c)) = q * y by ring] at e3
      linear_combination e1 + e2 - e3
    · have h0 : 0 ≤ y := by linarith
      have e1 := hU (y - π * c) (by rw [abs_le]; constructor <;> linarith)
      have e2 := hV (y - π * A) (by rw [abs_le]; constructor <;> linarith)
      have e3 := hr (π * (A + c) - y) (by linarith [mul_add π A c]) (by linarith)
      rw [show y - π * c - -1 * π * A - a = y - -1 * π * (A - c) - a by ring,
        show y - π * c + -1 * π * A + a = -(π * (A + c) - y - a) by ring, hev] at e1
      rw [show y - π * A + -1 * π * c - a = -(π * (A + c) - y + a) by ring, hev,
        show y - π * A - -1 * π * c + a = y + -1 * π * (A - c) + a by ring] at e2
      rw [show q * (π * (A + c) - y - π * A) = -(q * (y - π * c)) by ring,
        show q * (π * (A + c) - y - π * c) = -(q * (y - π * A)) by ring,
        show q * (π * (A + c) - y - π * (A + c)) = -(q * y) by ring] at e3
      simp only [Real.sinh_neg, Complex.ofReal_neg] at e3
      linear_combination e1 + e2 + e3
  intro y hy
  rcases le_total (σ * y) 0 with h0 | h0
  · exact key y hy h0
  · have h1 := key (-y) (by rwa [abs_neg]) (by linarith)
    rw [show -y - σ * π * (A - c) - a = -(y + σ * π * (A - c) + a) by ring, hev,
      show -y + σ * π * (A - c) + a = -(y - σ * π * (A - c) - a) by ring, hev, mul_neg, Real.sinh_neg, Complex.ofReal_neg] at h1
    linear_combination -h1

/-- (5.3) at one frequency for the lengths u_r and v_r of every row. -/
theorem SF.uv (hL : IsLen α Λ) (h : SF α Λ q F S) : ∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ Λ →
    (∀ y, |y| ≤ π * (row α (r+1)).c → S (y - (row α (r+1)).σ * π * (row α (r+1)).A - π*α) -
      S (y + (row α (r+1)).σ * π * (row α (r+1)).A + π*α) = -(Real.sinh (q * y) * XU α q F (r+1))) ∧
    (∀ y, |y| ≤ π * (row α (r+1)).A → S (y + (row α (r+1)).σ * π * (row α (r+1)).c - π*α) -
      S (y - (row α (r+1)).σ * π * (row α (r+1)).c + π*α) = -(Real.sinh (q * y) * XV α q F (r+1)))
  | 0 => fun _ => by
    obtain ⟨h1, h2⟩ := X_one (α := α) q F
    rw [zero_add, h1, h2]
    constructor
    · intro y _
      change S (y - 1 * π * (1 - α) - π*α) - S (y + 1 * π * (1 - α) + π*α) = _
      have := h.per (y - 1 * π * (1 - α) - π*α)
      rw [show y - 1 * π * (1 - α) - π*α + 2*π = y + 1 * π * (1 - α) + π*α by ring] at this
      rw [this]; ring
    · intro y _
      change S (y + 1 * π * α - π*α) - S (y - 1 * π * α + π*α) = _
      rw [show y + 1 * π * α - π*α = y - 1 * π * α + π*α by ring]; ring
  | r+1 => fun hr => by
    have hr' : ((r+1:ℕ):ℕ∞) ≤ Λ := le_trans (by exact_mod_cast Nat.le_succ (r+1)) hr
    obtain ⟨iU, iV⟩ := SF.uv hL h r hr'
    have hI := (hL.adm (show 1 ≤ r+1 by omega) hr').inv (r+1) le_rfl
    have hd := hL.d_pos (r+1) (by omega) (lt_of_succ hr)
    have hπ := Real.pi_pos
    have iD := d_step (sg_cases α (r+1)) h.even hI.c_pos.le hI.c_le (h.cmb (r+1) (by omega) hr') iU iV
    have hX := X_next (α := α) q F (show 1 ≤ r+1 by omega)
    have e : row α (r+1+1) = (row α (r+1)).next := rfl
    have hA : (row α (r+1)).A = (row α (r+1)).c + (row α (r+1)).d := by unfold Step.d; ring
    by_cases hs : (row α (r+1)).d < (row α (r+1)).c
    · rw [ite_eq_left hs] at hX
      rw [show XU α q F (r+1+1) = _ from congrArg Prod.fst hX, show XV α q F (r+1+1) = _ from congrArg Prod.snd hX,
        e, Step.next_sw _ hs]
      constructor
      · intro y hy
        have hy : |y| ≤ π * (row α (r+1)).d := hy
        have := iV y (hy.trans (mul_le_mul_of_nonneg_left (by linarith [hI.c_pos]) hπ.le))
        change S (y - -(row α (r+1)).σ * π * (row α (r+1)).c - π*α) - S (y + -(row α (r+1)).σ * π * (row α (r+1)).c + π*α) = _
        rw [← this]; congr 2 <;> ring
      · intro y hy
        have := iD y hy
        change S (y + -(row α (r+1)).σ * π * (row α (r+1)).d - π*α) - S (y - -(row α (r+1)).σ * π * (row α (r+1)).d + π*α) = _
        rw [← this]; unfold Step.d; congr 2 <;> ring
    · rw [ite_eq_right hs] at hX
      rw [show XU α q F (r+1+1) = _ from congrArg Prod.fst hX, show XV α q F (r+1+1) = _ from congrArg Prod.snd hX,
        e, Step.next_not _ hs]
      constructor
      · intro y hy
        exact iD y hy
      · intro y hy
        have hy : |y| ≤ π * (row α (r+1)).d := hy
        exact iV y (hy.trans (mul_le_mul_of_nonneg_left (by linarith [hI.c_pos]) hπ.le))

/-- (5.3) at one frequency for the length D_r = u_r + v_r. -/
theorem SF.d (hL : IsLen α Λ) (h : SF α Λ q F S) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) {y : ℝ} (hy : |y| ≤ π * (row α r).c) :
    S (y - (row α r).σ * π * (row α r).d - π*α) - S (y + (row α r).σ * π * (row α r).d + π*α) =
      -(Real.sinh (q * y) * XD α q F r) := by
  obtain ⟨r, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨iU, iV⟩ := h.uv hL r h2
  have hI := (hL.adm h1 h2).inv (r+1) le_rfl
  exact d_step (sg_cases α (r+1)) h.even hI.c_pos.le hI.c_le (h.cmb (r+1) h1 h2) iU iV y hy

/-- The four values of S at the edges πA_r ± y in terms of X_{u_r}. -/
theorem SF.four (hL : IsLen α Λ) (h : SF α Λ q F S) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) {y : ℝ} (hy : |y| ≤ π * (row α r).c) :
    S (π * (row α r).A - y - π*α) + S (π * (row α r).A - y + π*α) - S (π * (row α r).A + y - π*α) -
        S (π * (row α r).A + y + π*α) =
      -(row α r).σ * (2 * Real.sinh (q * y) * XU α q F r - (S (π * (row α r).A - y - π*α) - S (π * (row α r).A - y + π*α)) +
        (S (π * (row α r).A + y - π*α) - S (π * (row α r).A + y + π*α))) := by
  obtain ⟨r, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have e := (h.uv hL r h2).1 y hy
  rcases sg_cases α (r+1) with hσ | hσ <;> rw [hσ] at e ⊢
  · rw [show y - 1 * π * (row α (r+1)).A - π*α = -(π * (row α (r+1)).A - y + π*α) by ring, h.even,
      show y + 1 * π * (row α (r+1)).A + π*α = π * (row α (r+1)).A + y + π*α by ring] at e
    push_cast at e ⊢
    linear_combination 2 * e
  · rw [show y - -1 * π * (row α (r+1)).A - π*α = π * (row α (r+1)).A + y - π*α by ring,
      show y + -1 * π * (row α (r+1)).A + π*α = -(π * (row α (r+1)).A - y - π*α) by ring, h.even] at e
    push_cast at e ⊢
    linear_combination -2 * e

theorem comb_cont_s (α : ℝ) (F : ℕ → ℂ) (k : ℝ) (r : ℕ) : Continuous fun s => comb α F k s r := by
  have h : ∀ a : ℝ, Continuous fun s : ℝ => ((Real.sinh (k * (s - a)) : ℝ) : ℂ) := fun a =>
    Complex.continuous_ofReal.comp (Real.continuous_sinh.comp (by fun_prop))
  exact (((h _).mul continuous_const).add ((h _).mul continuous_const)).sub ((h _).mul continuous_const)

/-- The strings of (1.6) have the data `SF` at every frequency q ≠ 0. -/
theorem sF_strings (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) (hq : q ≠ 0) :
    SF α Λ q (Fh Λ T ρ τ q) fun s => SS q (mC (cylT α Λ ρ τ)) ((π + s : ℝ) : Circ) := by
  haveI := cylT_fin hL C
  have hπ := Real.pi_pos
  have hS := SS_cont q (mC (cylT α Λ ρ τ))
  refine ⟨fun s => ?_, fun s => ?_, fun r h1 h2 s h3 h4 => ?_⟩
  · beta_reduce
    rw [coe_eq (x := π + (s + 2*π)) (y := π + s) 1 (by push_cast; ring)]
  · beta_reduce
    rw [← SS_neg (mC_refl (cylT_refl α Λ ρ τ)) q ((π + s : ℝ) : Circ), ← AddCircle.coe_neg,
      coe_eq (x := π + -s) (y := -(π + s)) 1 (by push_cast; ring)]
  · obtain ⟨r, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have hc := mul_pos hπ (hL.c_pos h1 h2)
    have hI := (hL.adm h1 h2).inv (r+1) le_rfl
    have hA1 : (row α (r+1)).A + (row α (r+1)).c ≤ 1 := by
      rcases Nat.eq_zero_or_pos r with h5 | h5
      · subst h5; change 1 - α + α ≤ 1; linarith
      · rw [A_pred α h5]; exact (hL.A_lt h5 (lt_of_succ h2).le).le
    have hA0 := mul_pos hπ (hI.c_pos.trans_le hI.c_le)
    have hA1' := mul_le_mul_of_nonneg_left hA1 hπ.le
    -- the open interval
    have key : ∀ s ∈ Ioo (π * (row α (r+1)).A) (π * ((row α (r+1)).A + (row α (r+1)).c)),
        SS q (mC (cylT α Λ ρ τ)) ((π + (s - π*α) : ℝ) : Circ) - SS q (mC (cylT α Λ ρ τ)) ((π + (s + π*α) : ℝ) : Circ) =
          -comb α (Fh Λ T ρ τ q) q s (r+1) := fun s hs => by
      have s0 : 0 ≤ s := hA0.le.trans hs.1.le
      have s1 : s ≤ π := hs.2.le.trans (by linarith)
      rw [mC_cylT]
      induction Λ using ENat.recTopCoe with
      | top =>
        rw [C.comb_tail hL q hs.1 hs.2]
        exact SS_strS hL C hq s0 s1
      | coe J =>
        rw [C.comb_gF hL.complete q (by exact_mod_cast h2) hs.1 hs.2]
        exact SS_strJ hL.complete C hq s0 s1
    have hcoe : Continuous fun s : ℝ => ((s : ℝ) : Circ) := AddCircle.continuous_mk' (2*π)
    have h5 : EqOn (fun s => SS q (mC (cylT α Λ ρ τ)) ((π + (s - π*α) : ℝ) : Circ) -
        SS q (mC (cylT α Λ ρ τ)) ((π + (s + π*α) : ℝ) : Circ)) (fun s => -comb α (Fh Λ T ρ τ q) q s (r+1))
          (Ioo (π * (row α (r+1)).A) (π * ((row α (r+1)).A + (row α (r+1)).c))) := key
    have h6 := h5.closure ((hS.comp (hcoe.comp (by fun_prop))).sub (hS.comp (hcoe.comp (by fun_prop)))) (comb_cont_s _ _ _ _).neg
    rw [closure_Ioo (by rw [mul_add]; linarith)] at h6
    exact h6 ⟨h3, h4⟩

/-! ### (5.3) for the strings -/

/-- An integrable function with the transform (π sinh(yq)/q) Φ(q), q ≠ 0, is the function `mulS` almost everywhere. -/
theorem mulS_of_ft {g : ℝ → ℝ} (hg : Integrable g) {Φ : ℝ → ℂ} {b y : ℝ} (hd : Decay b Φ) (hy : |y| ≤ b)
    (h : ∀ q : ℝ, q ≠ 0 → Plane.ft g q = ((π * shc y q : ℝ) : ℂ) * Φ q) : ∀ᵐ x : ℝ, (g x : ℂ) = mulS Φ y x := by
  have h1 : Plane.ft g =ᵐ[volume] fun κ : ℝ => ((π * shc y κ : ℝ) : ℂ) * Φ κ := by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with κ hκ
    exact h κ hκ
  filter_upwards [fext_ae hg ((mulS_int0 hd hy).congr h1.symm)] with x hx
  rw [← hx]
  unfold fext mulS
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [h1] with κ hκ
  rw [hκ]

theorem mulS_cont_x {Φ : ℝ → ℂ} {b y : ℝ} (hd : Decay b Φ) (hy : |y| ≤ b) : Continuous (mulS Φ y) := by
  unfold mulS
  refine continuous_const.mul (continuous_of_dominated (bound := fun κ => ‖((π * shc y κ : ℝ) : ℂ) * Φ κ‖)
    (fun x => (mulS_int hd hy x).aestronglyMeasurable) (fun x => Eventually.of_forall fun κ => ?_) (mulS_int0 hd hy).norm
    (Eventually.of_forall fun κ => by fun_prop))
  have := norm_wave κ x
  rw [Complex.ofReal_im, mul_zero, Real.exp_zero] at this
  rw [norm_mul, this, mul_one]

/-! ### Joint measurability -/

theorem mulS_meas₂ {Φ : ℝ → ℂ} (h : Measurable Φ) : Measurable fun p : ℝ × ℝ => mulS Φ p.2 p.1 := by
  have h0 : Measurable fun q : ℝ × ℝ => shc q.1 q.2 := by
    unfold shc
    exact Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_fst (by fun_prop)
  have h1 : Measurable fun q : (ℝ × ℝ) × ℝ => shc q.1.2 q.2 :=
    h0.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2))
  have h2 : Measurable fun q : (ℝ × ℝ) × ℝ => Φ q.2 := h.comp measurable_snd
  have h3 : Measurable fun q : (ℝ × ℝ) × ℝ =>
      ((π * shc q.1.2 q.2 : ℝ) : ℂ) * Φ q.2 * Complex.exp (-(q.2 * q.1.1 * Complex.I)) := by fun_prop
  exact h3.stronglyMeasurable.integral_prod_right'.measurable.const_mul _

theorem VP_shift_meas (μ : Measure Cyl) [IsFiniteMeasure μ] {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => VP μ (g p.2) p.1 := by
  have h1 : Measurable fun p : ℝ × ℝ => (p.1, g p.2) := measurable_fst.prodMk (hg.comp measurable_snd)
  have h2 := (VC_meas₂ μ).comp h1
  exact h2

theorem VP_diff_meas (μ : Measure Cyl) [IsFiniteMeasure μ] (c d : ℝ) : Measurable fun p : ℝ × ℝ =>
    ((VP μ (p.2 - c - d) p.1 - VP μ (p.2 + c + d) p.1 : ℝ) : ℂ) := by
  have h1 := VP_shift_meas μ (g := fun y => y - c - d) (by fun_prop)
  have h2 := VP_shift_meas μ (g := fun y => y + c + d) (by fun_prop)
  exact Complex.measurable_ofReal.comp (h1.sub h2)

/-- A relation that holds for every y and almost every x holds almost everywhere in the plane. -/
theorem ae_pairs {f g : ℝ × ℝ → ℂ} (hf : Measurable f) (hg : Measurable g) {b : ℝ}
    (h : ∀ y : ℝ, ∀ᵐ x : ℝ, |y| < b → f (x, y) = g (x, y)) : ∀ᵐ p : ℝ × ℝ, |p.2| < b → f p = g p := by
  have hs : MeasurableSet {p : ℝ × ℝ | |p.2| < b → f p = g p} :=
    (measurableSet_lt (continuous_abs.measurable.comp measurable_snd) measurable_const).imp (measurableSet_eq_fun hf hg)
  have h1 : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), |p.1| < b → f p.swap = g p.swap :=
    (Measure.ae_prod_iff_ae_ae (measurable_swap hs)).2 (Eventually.of_forall h)
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h1
  rw [Measure.volume_eq_prod]
  exact h2

section Rows
variable (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ)
include hL C

/-- The transform of a difference of the string potential in terms of the function S. -/
theorem VP_ft (s₁ s₂ : ℝ) : Integrable (fun x => VP (cylT α Λ ρ τ) s₁ x - VP (cylT α Λ ρ τ) s₂ x) ∧ ∀ q : ℝ, q ≠ 0 →
    Plane.ft (fun x => VP (cylT α Λ ρ τ) s₁ x - VP (cylT α Λ ρ τ) s₂ x) q = -((π/q : ℝ) : ℂ) *
      (SS q (mC (cylT α Λ ρ τ)) ((π + s₁ : ℝ) : Circ) - SS q (mC (cylT α Λ ρ τ)) ((π + s₂ : ℝ) : Circ)) := by
  haveI := cylT_fin hL C
  exact VC_tr (cylT α Λ ρ τ) _ _

variable (hr : Reg Λ (Plane.holes Λ T ρ τ))
include hr

/-- **(5.3) for the string measure** at the lengths D_r = u_r + v_r of every row, for every |y| ≤ πc_r and almost every x. -/
theorem rowD {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) {y : ℝ} (hy : |y| ≤ π * (row α r).c) : ∀ᵐ x : ℝ,
    ((VP (cylT α Λ ρ τ) (y - (row α r).σ * π * (row α r).d - π*α) x -
      VP (cylT α Λ ρ τ) (y + (row α r).σ * π * (row α r).d + π*α) x : ℝ) : ℂ) = mulS (XDh α (Plane.holes Λ T ρ τ) r) y x := by
  obtain ⟨i1, i2⟩ := VP_ft hL C (y - (row α r).σ * π * (row α r).d - π*α) (y + (row α r).σ * π * (row α r).d + π*α)
  refine mulS_of_ft i1 (decD hL hr h1 h2) hy fun q hq => ?_
  rw [i2 q hq, (sF_strings hL C hq).d hL h1 h2 hy]
  unfold shc XDh
  rw [ite_eq_right hq, show hh (Plane.holes Λ T ρ τ) q = Fh Λ T ρ τ q from rfl, mul_comm y q]
  push_cast; ring

/-- (5.3) at the lengths u_r and v_r of every row. -/
theorem rowU {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) {y : ℝ} (hy : |y| ≤ π * (row α r).c) : ∀ᵐ x : ℝ,
    ((VP (cylT α Λ ρ τ) (y - (row α r).σ * π * (row α r).A - π*α) x -
      VP (cylT α Λ ρ τ) (y + (row α r).σ * π * (row α r).A + π*α) x : ℝ) : ℂ) = mulS (XUh α (Plane.holes Λ T ρ τ) r) y x := by
  obtain ⟨i1, i2⟩ := VP_ft hL C (y - (row α r).σ * π * (row α r).A - π*α) (y + (row α r).σ * π * (row α r).A + π*α)
  refine mulS_of_ft i1 (decUV hL hr r h1 h2).1 hy fun q hq => ?_
  obtain ⟨r, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [i2 q hq, ((sF_strings hL C hq).uv hL r h2).1 y hy]
  unfold shc XUh
  rw [ite_eq_right hq, show hh (Plane.holes Λ T ρ τ) q = Fh Λ T ρ τ q from rfl, mul_comm y q]
  push_cast; ring

theorem rowV {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) {y : ℝ} (hy : |y| ≤ π * (row α r).A) : ∀ᵐ x : ℝ,
    ((VP (cylT α Λ ρ τ) (y + (row α r).σ * π * (row α r).c - π*α) x -
      VP (cylT α Λ ρ τ) (y - (row α r).σ * π * (row α r).c + π*α) x : ℝ) : ℂ) = mulS (XVh α (Plane.holes Λ T ρ τ) r) y x := by
  obtain ⟨i1, i2⟩ := VP_ft hL C (y + (row α r).σ * π * (row α r).c - π*α) (y - (row α r).σ * π * (row α r).c + π*α)
  refine mulS_of_ft i1 (decUV hL hr r h1 h2).2 hy fun q hq => ?_
  obtain ⟨r, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [i2 q hq, ((sF_strings hL C hq).uv hL r h2).2 y hy]
  unfold shc XVh
  rw [ite_eq_right hq, show hh (Plane.holes Λ T ρ τ) q = Fh Λ T ρ τ q from rfl, mul_comm y q]
  push_cast; ring

/-- The string measure satisfies the relations `DRow` of all rows. -/
theorem dRow_strings {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) : DRow α (Plane.holes Λ T ρ τ) (cylT α Λ ρ τ) r := by
  haveI := cylT_fin hL C
  have e := XDh_eq hL hr h1 h2
  have hc : Continuous (XDh α (Plane.holes Λ T ρ τ) r) := by
    rw [e]; exact ft_cont ((ft_XDf hL h1 h2 (hr.upto h2) 0).1).int
  refine ⟨decD hL hr h1 h2, hc, ?_⟩
  refine ae_pairs (VP_diff_meas (cylT α Λ ρ τ) _ _) (mulS_meas₂ hc.measurable) fun y => ?_
  by_cases hy : |y| ≤ π * (row α r).c
  · exact (rowD hL C hr h1 h2 hy).mono fun x hx _ => hx
  · exact Eventually.of_forall fun x hx => absurd (le_of_lt hx) hy

end Rows

/-! ### Convolutions with the kernel without its linear part -/

/-- ∫ f(x-u) log|1 - e^{-|u|+iθ}| du. -/
def cvE (f : ℝ → ℝ) (θ : Circ) (x : ℝ) : ℝ := ∫ u : ℝ, f (x - u) * ell θ u

section CvE
variable {f : ℝ → ℝ} {R : ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ R)
include hf hb

theorem cvE_int (θ : Circ) (x : ℝ) : Integrable fun u => f (x - u) * ell θ u :=
  (LineS.ell_int_x θ).bdd_mul (c := R) (by fun_prop : Continuous fun u => f (x - u)).aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hb _)

theorem cvE_int' (θ : Circ) (x : ℝ) : Integrable fun u => f u * ell θ (x - u) := by
  refine ((cvE_int hf hb θ x).comp_sub_left x).congr (Eventually.of_forall fun u => ?_)
  beta_reduce
  rw [sub_sub_cancel]

theorem cvE_eq (θ : Circ) (x : ℝ) : cvE f θ x = ∫ u, f u * ell θ (x - u) := by
  unfold cvE
  rw [← integral_sub_left_eq_self (fun u => f (x - u) * ell θ u) volume x]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  beta_reduce
  rw [sub_sub_cancel]

theorem cvE_cont : Continuous fun p : Circ × ℝ => cvE f p.1 p.2 := by
  unfold cvE
  refine continuous_of_dominated (bound := fun u => R * LineS.eB u) (fun p => (cvE_int hf hb p.1 p.2).aestronglyMeasurable)
    (fun p => ?_) (LineS.eB_int.const_mul R) ?_
  · filter_upwards [Measure.ae_ne volume (0:ℝ)] with u hu
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hb _) (LineS.ell_bd _ hu) (abs_nonneg _) ((abs_nonneg _).trans (hb 0))
  · filter_upwards [Measure.ae_ne volume (0:ℝ)] with u hu
    exact (hf.comp (by fun_prop)).mul ((LineS.ell_cont_θ hu).comp continuous_fst)

theorem cvE_abs (θ : Circ) (x : ℝ) : ∫ u, |f u * ell θ (x - u)| ≤ R * ∫ u, LineS.eB u := by
  have h1 : ∫ u, |f u * ell θ (x - u)| ≤ ∫ u, R * LineS.eB (x - u) := by
    refine integral_mono_ae (cvE_int' hf hb θ x).abs ((LineS.eB_int.comp_sub_left x).const_mul R) ?_
    filter_upwards [Measure.ae_ne volume x] with u hu
    rw [abs_mul]
    exact mul_le_mul (hb _) (LineS.ell_bd _ (sub_ne_zero.2 hu.symm)) (abs_nonneg _) ((abs_nonneg _).trans (hb 0))
  rw [integral_const_mul, integral_sub_left_eq_self (fun u => LineS.eB u) volume x] at h1
  exact h1

theorem cvE_le (θ : Circ) (x : ℝ) : |cvE f θ x| ≤ R * ∫ u, LineS.eB u := by
  rw [cvE_eq hf hb]
  exact (abs_integral_le_integral_abs).trans (cvE_abs hf hb θ x)

end CvE

/-! ### Integrals over string measures -/

section Str
variable {Y ι : Type*} [MeasurableSpace Y] [Countable ι] {n : ι → ℕ} {pt : ι → ℕ → ℝ → Y} {ϱ : ι → ℝ → ℝ}

theorem strT_hasSum_real (h : Dn volume n ϱ) (hp : ∀ i k, Measurable (pt i k)) {f : Y → ℝ} (hf : Measurable f)
    (hint : Integrable f (strT volume n pt ϱ)) :
    HasSum (fun i => ∑ k ∈ Finset.Icc 1 (n i), ∫ x, ϱ i x * f (pt i k x)) (∫ y, f y ∂(strT volume n pt ϱ)) := by
  have h1 := hasSum_integral_measure (μ := fun i => ∑ k ∈ Finset.Icc 1 (n i),
    ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϱ i x)).map (pt i k)) hint
  refine h1.congr_fun ?_
  intro i
  have hle : (∑ k ∈ Finset.Icc 1 (n i), ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϱ i x)).map (pt i k)) ≤
      strT volume n pt ϱ := Measure.le_sum (fun i => ∑ k ∈ Finset.Icc 1 (n i),
        ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϱ i x)).map (pt i k)) i
  have hk : ∀ k ∈ Finset.Icc 1 (n i), ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϱ i x)).map (pt i k) ≤
      ∑ k ∈ Finset.Icc 1 (n i), ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϱ i x)).map (pt i k) := fun k hk =>
    Finset.single_le_sum (f := fun k : ℕ => ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϱ i x)).map (pt i k))
      (fun _ _ => Measure.zero_le _) hk
  rw [integral_finsetSum_measure fun k hk' => hint.mono_measure ((hk k hk').trans hle)]
  refine Finset.sum_congr rfl fun k hk' => ?_
  have hi : 1 ≤ n i := by have := Finset.mem_Icc.1 hk'; omega
  rw [integral_map (hp i k).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (h.int i hi).aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [h.nonneg i hi] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

theorem strT_integrable (h : Dn volume n ϱ) (hp : ∀ i k, Measurable (pt i k)) {f : Y → ℝ} (hf : Measurable f) {B : ι → ℝ}
    (hB : Summable B) (hi : ∀ i, ∀ k ∈ Finset.Icc 1 (n i), Integrable fun x => ϱ i x * f (pt i k x))
    (hb : ∀ i, ∑ k ∈ Finset.Icc 1 (n i), ∫ x, |ϱ i x * f (pt i k x)| ≤ B i) : Integrable f (strT volume n pt ϱ) := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have h0 : ∀ i, 0 ≤ B i := fun i => (Finset.sum_nonneg fun k _ => integral_nonneg fun x => abs_nonneg _).trans (hb i)
  unfold HasFiniteIntegral strT
  rw [lintegral_sum_measure]
  have h1 : ∀ i, ∫⁻ y, ‖f y‖ₑ ∂(∑ k ∈ Finset.Icc 1 (n i),
      ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϱ i x)).map (pt i k)) ≤
      ENNReal.ofReal (B i) := by
    intro i
    rw [lintegral_finsetSum_measure]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hb i))
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => integral_nonneg fun x => abs_nonneg _]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h1i : 1 ≤ n i := by have := Finset.mem_Icc.1 hk; omega
    have hme : Measurable fun x => ‖f (pt i k x)‖ₑ := (hf.comp (hp i k)).eNorm
    rw [lintegral_map hf.eNorm (hp i k), lintegral_withDensity_eq_lintegral_mul₀ (h.int i h1i).aemeasurable.ennreal_ofReal
      hme.aemeasurable, ofReal_integral_eq_lintegral_ofReal (hi i k hk).abs (Eventually.of_forall fun x => abs_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [h.nonneg i h1i] with x hx
    rw [Pi.mul_apply, abs_mul, abs_of_nonneg hx, ENNReal.ofReal_mul hx, ← Real.norm_eq_abs, ofReal_norm]
  refine (tsum_le_tsum h1).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hB]
  exact ENNReal.ofReal_lt_top

end Str

/-! ### The potential of a string measure with continuous densities -/

theorem ker_split (θ : Circ) (x : ℝ) (p : ℝ × Circ) :
    kerCyl θ x (Sum.inl (p.2, p.1)) = ell (θ - p.2) (x - p.1) + (|x - p.1| - |p.1|) / 2 := by
  change UCirc (θ - p.2) (x - p.1) - (|p.1| / 2 - Real.log 2) = _
  unfold ell; ring

theorem lin_bd (x u : ℝ) : |(|x - u| - |u|) / 2| ≤ |x| / 2 := by
  have h := abs_abs_sub_abs_le (x - u) (-u)
  rw [abs_neg, show x - u - -u = x by ring] at h
  rw [abs_div, abs_two]
  linarith

theorem lin_cont (m : Measure (ℝ × Circ)) [IsFiniteMeasure m] :
    (∀ x : ℝ, Integrable (fun p : ℝ × Circ => (|x - p.1| - |p.1|) / 2) m) ∧
      Continuous fun x : ℝ => ∫ p : ℝ × Circ, (|x - p.1| - |p.1|) / 2 ∂m := by
  have hc : ∀ x : ℝ, Continuous fun p : ℝ × Circ => (|x - p.1| - |p.1|) / 2 := fun x => by fun_prop
  refine ⟨fun x => (integrable_const (|x| / 2)).mono' (hc x).aestronglyMeasurable
    (Eventually.of_forall fun p => lin_bd x p.1), ?_⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  refine continuousAt_of_dominated (bound := fun _ => (|x₀| + 1) / 2) (Eventually.of_forall fun x => (hc x).aestronglyMeasurable)
    ?_ (integrable_const _) (Eventually.of_forall fun p => by fun_prop)
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
  refine Eventually.of_forall fun p => (lin_bd x p.1).trans ?_
  have h1 : |x - x₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at hx
  have h2 := abs_sub_abs_le_abs_sub x x₀
  linarith

theorem ellT_meas (θ : Circ) (x : ℝ) : Measurable fun p : ℝ × Circ => ell (θ - p.2) (x - p.1) := by
  have h1 : Measurable fun p : ℝ × Circ => (θ - p.2, x - p.1) :=
    (measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst)
  have h2 := ell_meas.comp h1
  exact h2

theorem kerCyl_meas_p (θ : Circ) (x : ℝ) : Measurable fun s : Cyl => kerCyl θ x s := by
  have h1 : Measurable fun s : Cyl => ((θ, x), s) := measurable_const.prodMk measurable_id
  have h2 := kerCyl_meas.comp h1
  exact h2

section Lines
variable {ι : Type*} [Countable ι] {n : ι → ℕ} {th : ι → ℕ → Circ} {ϱ : ι → ℝ → ℝ} {R : ι → ℝ}
  (hD : Dn volume n ϱ) (hc : ∀ i, Continuous (ϱ i)) (hb : ∀ i x, |ϱ i x| ≤ R i) (hs : Summable fun i => (n i : ℝ) * R i)
include hD hc hb hs

theorem line_int (θ : Circ) (x : ℝ) : ∀ i, ∀ r ∈ Finset.Icc 1 (n i), Integrable fun u => ϱ i u * ell (θ - th i r) (x - u) :=
  fun i r _ => cvE_int' (hc i) (hb i) _ x

theorem line_abs (θ : Circ) (x : ℝ) :
    ∀ i, ∑ r ∈ Finset.Icc 1 (n i), ∫ u, |ϱ i u * ell (θ - th i r) (x - u)| ≤ (n i : ℝ) * R i * ∫ u, LineS.eB u := fun i => by
  refine (Finset.sum_le_sum fun r _ => cvE_abs (hc i) (hb i) (θ - th i r) x).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_assoc]

theorem lines_int (θ : Circ) (x : ℝ) :
    Integrable (fun p : ℝ × Circ => ell (θ - p.2) (x - p.1)) (strT volume n (fun i r x => (x, th i r)) ϱ) := by
  have hm := ellT_meas θ x
  have hp : ∀ (i : ι) (r : ℕ), Measurable fun x : ℝ => (x, th i r) := fun i r => by fun_prop
  exact strT_integrable hD hp hm (hs.mul_right (∫ u, LineS.eB u)) (line_int hD hc hb hs θ x) (line_abs hD hc hb hs θ x)

theorem lines_sum (θ : Circ) (x : ℝ) :
    ∫ p : ℝ × Circ, ell (θ - p.2) (x - p.1) ∂(strT volume n (fun i r x => (x, th i r)) ϱ) =
      ∑' i, ∑ r ∈ Finset.Icc 1 (n i), cvE (ϱ i) (θ - th i r) x := by
  have hm := ellT_meas θ x
  have hp : ∀ (i : ι) (r : ℕ), Measurable fun x : ℝ => (x, th i r) := fun i r => by fun_prop
  have h1 := (strT_hasSum_real hD hp hm (lines_int hD hc hb hs θ x)).tsum_eq
  rw [← h1]
  refine tsum_congr fun i => Finset.sum_congr rfl fun r _ => ?_
  have h2 := cvE_eq (hc i) (hb i) (θ - th i r) x
  exact h2.symm

omit hc hb hs in
theorem lines_fin : IsFiniteMeasure (strT volume n (fun i r x => (x, th i r)) ϱ) := strT_finite hD fun i r => by fun_prop

/-- The potential of a measure on lines as a sum over the lines. -/
theorem VC_lines (θ : Circ) (x : ℝ) :
    VC ((strT volume n (fun i r x => (x, th i r)) ϱ).map fun p => (Sum.inl (p.2, p.1) : Cyl)) θ x =
      (∑' i, ∑ r ∈ Finset.Icc 1 (n i), cvE (ϱ i) (θ - th i r) x) +
        ∫ p : ℝ × Circ, (|x - p.1| - |p.1|) / 2 ∂(strT volume n (fun i r x => (x, th i r)) ϱ) := by
  haveI := lines_fin (th := th) hD
  have h1 := lines_int (th := th) hD hc hb hs θ x
  unfold VC
  rw [integral_map (by fun_prop) (kerCyl_meas_p θ x).aestronglyMeasurable, ← lines_sum hD hc hb hs θ x,
    ← integral_add h1 ((lin_cont _).1 x)]
  exact integral_congr_ae (Eventually.of_forall fun p => ker_split θ x p)

theorem lines_cont1 (i : ι) : Continuous fun q : Circ × ℝ => ∑ r ∈ Finset.Icc 1 (n i), cvE (ϱ i) (q.1 - th i r) q.2 := by
  refine continuous_finsetSum _ fun r _ => ?_
  have h1 : Continuous fun q : Circ × ℝ => (q.1 - th i r, q.2) := (continuous_fst.sub continuous_const).prodMk continuous_snd
  have h2 := (cvE_cont (hc i) (hb i)).comp h1
  exact h2

theorem lines_bd (i : ι) (q : Circ × ℝ) :
    ‖∑ r ∈ Finset.Icc 1 (n i), cvE (ϱ i) (q.1 - th i r) q.2‖ ≤ (n i : ℝ) * R i * ∫ u, LineS.eB u := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => cvE_le (hc i) (hb i) (q.1 - th i r) q.2).trans ?_)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_assoc]

theorem VC_lines_cont : Continuous fun q : Circ × ℝ =>
    VC ((strT volume n (fun i r x => (x, th i r)) ϱ).map fun p => (Sum.inl (p.2, p.1) : Cyl)) q.1 q.2 := by
  haveI := lines_fin (th := th) hD
  have h1 := continuous_tsum (lines_cont1 (th := th) hD hc hb hs) (hs.mul_right (∫ u, LineS.eB u))
    (lines_bd (th := th) hD hc hb hs)
  have h2 := h1.add ((lin_cont (strT volume n (fun i r x => (x, th i r)) ϱ)).2.comp continuous_snd)
  refine h2.congr fun q => ?_
  exact (VC_lines (th := th) hD hc hb hs q.1 q.2).symm

end Lines

/-- **The potential of the string measure is continuous** on ℝ × ℝ/2πℤ when the densities are continuous and
Σ_i u_i sup ρ_i < ∞. -/
theorem VC_strings_cont (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) (hc : ∀ i : Sp Λ, Continuous (spd ρ τ i.1))
    {R : Sp Λ → ℝ} (hb : ∀ (i : Sp Λ) x, |spd ρ τ i.1 x| ≤ R i) (hs : Summable fun i : Sp Λ => (i.1.len α : ℝ) * R i) :
    Continuous fun q : Circ × ℝ => VC (cylT α Λ ρ τ) q.1 q.2 :=
  VC_lines_cont (th := fun (i : Sp Λ) r => ((angle α i.1 r : ℝ) : Circ)) (Dn_of_competitor hL C) hc hb hs

/-! ### The densities at equilibrium -/

/-- The fillings of the ordinary rows are at most exp(D) exp(-|z| u)/(1 - exp(-|z|)), for every z. -/
theorem fill_ord (hL : IsLen α Λ) {b z D : ℝ} {j : ℕ} (hD : ‖dev α b z j‖ ≤ D) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) < Λ) (x : ℝ) :
    (1 - Real.exp (-|z|)) * thE Λ α b z j x ≤ Real.exp D * Real.exp (-(|z| * (row α j).u)) := by
  have hu := u_pos α j h1
  have hv := v_pos α j
  have hd := abs_le.1 (((dev α b z j).abs_le_norm x).trans hD)
  have cu := chi_pos z hu
  have cv := chi_pos z hv
  have cw : 0 < chi z ((row α j).u + 2 * (row α j).v) := chi_pos z (by omega)
  have hd0 : (row α j).d ≠ 0 := (hL.d_pos j h1 h2).ne'
  have e0 : lP0 α z j = (row α j).refL z := ite_eq_right hd0
  unfold thE
  rw [ite_eq_right h2.ne]
  have h4 : (1 + Real.exp (lE α b z j x))⁻¹ ≤ Real.exp D * (chi z (row α j).v ^ 2 /
      (chi z (row α j).u * chi z ((row α j).u + 2 * (row α j).v))) := by
    refine (inv_le_exp_neg _).trans ?_
    have e1 : chi z (row α j).v ^ 2 / (chi z (row α j).u * chi z ((row α j).u + 2 * (row α j).v)) =
        Real.exp (-(row α j).refL z) := by
      rw [Real.exp_neg, Step.refL, Real.exp_log (by positivity), inv_div]
    rw [e1, ← Real.exp_add, lE_apply, e0]
    exact Real.exp_le_exp.2 (by linarith [hd.1])
  refine (mul_le_mul_of_nonneg_left h4 (kappa_nonneg z)).trans ?_
  calc _ = Real.exp D * (((1 - Real.exp (-|z|)) * chi z (row α j).v ^ 2) /
        (chi z (row α j).u * chi z ((row α j).u + 2 * (row α j).v))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 (chi_ratio z hu hv)) (Real.exp_pos _).le

/-- Σ_j u_j exp(-y u_j) < ∞ over the rows. -/
theorem wgt_summable (h : α ≤ 1/2) {y : ℝ} (hy : 0 < y) : Summable fun j : ℕ => wgt y (row α (j+1)).u := by
  have h1 : ∀ m : ℕ, ∑ j ∈ Finset.range m, wgt y (row α (j+1)).u =
      wgt y (row α 0).v - wgt y (row α m).v + ∑ j ∈ Finset.range m, wgt y ((row α j).u + (row α j).v) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      linarith [lengths_step h (wgt y) m]
  refine summable_of_sum_range_le (c := wgt y (row α 0).v + 2 / y * ∑' i, Real.exp (-(y/2)) ^ (i + (0+1)))
    (fun j => wgt_nonneg _ _) fun m => ?_
  rw [h1]
  have h5 : ∑ j ∈ Finset.range m, wgt y ((row α j).u + (row α j).v) ≤ 2 / y * ∑' i, Real.exp (-(y/2)) ^ (i + (0+1)) := by
    have h6 : ∀ j ∈ Finset.range m, wgt y ((row α j).u + (row α j).v) ≤ 2 / y * Real.exp (-(y/2)) ^ (j + (0+1)) := fun j _ => by
      refine (wgt_le hy _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h7 : (((j + (0+1) : ℕ)) : ℝ) ≤ ((row α j).u + (row α j).v : ℕ) := by exact_mod_cast D_ge h j
      nlinarith
    refine (Finset.sum_le_sum h6).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((geom_summable hy 0).sum_le_tsum _ fun i _ => by positivity) (by positivity)
  linarith [wgt_nonneg y (row α m).v]

theorem spdE_cont (hL : IsLen α Λ) (b z : ℝ) (i : Species) : Continuous (spd (rhoE Λ α b z) (tauE Λ α b z) i) := by
  cases i with
  | U j => exact (tot α b z j).fn.continuous.mul (continuous_thE Λ α b z j)
  | V j => exact (tot α b z Λ.toNat).fn.continuous.mul (continuous_thm α b z Λ.toNat)

theorem spdE_bd (hL : IsLen α Λ) (b z : ℝ) (i : Species) (x : ℝ) : |spd (rhoE Λ α b z) (tauE Λ α b z) i x| ≤ bdC α := by
  have key : ∀ (j : ℕ) {t : ℝ}, 0 < t ∧ t < 1 → |(tot α b z j).fn x * t| ≤ bdC α := fun j t ht => by
    rw [abs_mul, abs_of_pos ht.1]
    have h1 := ((tot α b z j).abs_le_norm x).trans (tot_norm hL.pos hL.le_half b z j)
    have h2 := abs_nonneg ((tot α b z j).fn x)
    nlinarith [ht.1, ht.2]
  cases i with
  | U j => exact key j (thE_mem Λ α b z j x)
  | V j => exact key Λ.toNat (thm_mem α z Λ.toNat _)

/-- **The potential V of the measure (1.6) at the solution of (4.22) is continuous** on ℝ × ℝ/2πℤ for every rational angle, and
for every irrational angle if z ≠ 0. -/
theorem potE_cont (hL : IsLen α Λ) (b z : ℝ) (h : Λ ≠ ⊤ ∨ z ≠ 0) :
    Continuous fun q : Circ × ℝ => VC (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) q.1 q.2 := by
  have hc : ∀ i : Sp Λ, Continuous (spd (rhoE Λ α b z) (tauE Λ α b z) i.1) := fun i => spdE_cont hL b z i
  by_cases hN : Λ = ⊤
  · subst hN
    have hz : z ≠ 0 := h.resolve_left fun h => h rfl
    have hy : 0 < |z| := abs_pos.2 hz
    have hk : 0 < 1 - Real.exp (-|z|) := by
      have : Real.exp (-|z|) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      linarith
    have hB : 0 ≤ bdC α := (abs_nonneg _).trans (spdE_bd hL b z (.U 1) 0)
    obtain ⟨D, hD⟩ : ∃ D, ∀ j, ‖dev α b z j‖ ≤ D := ⟨_, fun j => dev_norm hL.pos hL.le_half b z j⟩
    refine VC_strings_cont hL (eqComp hL b z) hc
      (R := fun i => bdC α * (Real.exp D * Real.exp (-(|z| * (row α i.1.idx).u)) / (1 - Real.exp (-|z|)))) (fun i x => ?_) ?_
    · obtain ⟨i, hi⟩ := i
      cases i with
      | V j => exact absurd hi.2 (ENat.natCast_ne_top j)
      | U j =>
        have h1 := thE_mem ⊤ α b z j x
        have h2 := fill_ord hL (hD j) hi.1 (lt_top_iff_ne_top.2 (ENat.natCast_ne_top j)) x
        have h3 := ((tot α b z j).abs_le_norm x).trans (tot_norm hL.pos hL.le_half b z j)
        change |(tot α b z j).fn x * thE ⊤ α b z j x| ≤
          bdC α * (Real.exp D * Real.exp (-(|z| * (row α j).u)) / (1 - Real.exp (-|z|)))
        rw [abs_mul, abs_of_pos h1.1]
        refine mul_le_mul h3 ?_ h1.1.le hB
        rw [le_div_iff₀ hk]; linarith
    · refine (spTop.summable_iff).1 ?_
      refine ((wgt_summable hL.le_half hy).mul_left (bdC α * (Real.exp D / (1 - Real.exp (-|z|))))).congr fun j => ?_
      change _ = ((row α (j+1)).u : ℝ) * (bdC α * (Real.exp D * Real.exp (-(|z| * (row α (j+1)).u)) / (1 - Real.exp (-|z|))))
      unfold wgt; ring
  · exact VC_strings_cont hL (eqComp hL b z) hc (R := fun _ => bdC α) (fun i x => spdE_bd hL b z i x)
      (summable_fin' hL hN fun i => (i.1.len α : ℝ) * bdC α)

theorem swap_diff {θ₁ θ₂ : Circ} {x : ℝ} {m : Measure (ℝ × Circ)}
    (h : Integrable (fun p : Circ × ℝ => ell (θ₁ - p.1) (x - p.2) - ell (θ₂ - p.1) (x - p.2)) (m.map Prod.swap)) :
    Integrable (fun p : ℝ × Circ => ell (θ₁ - p.2) (x - p.1) - ell (θ₂ - p.2) (x - p.1)) m ∧
      ∫ p : Circ × ℝ, (ell (θ₁ - p.1) (x - p.2) - ell (θ₂ - p.1) (x - p.2)) ∂(m.map Prod.swap) =
        ∫ p : ℝ × Circ, (ell (θ₁ - p.2) (x - p.1) - ell (θ₂ - p.2) (x - p.1)) ∂m := by
  have h1 := h.comp_measurable measurable_swap
  have h2 := integral_map measurable_swap.aemeasurable h.aestronglyMeasurable
  exact ⟨h1, h2⟩

theorem lines_diff {ι : Type*} [Countable ι] {n : ι → ℕ} {th : ι → ℕ → Circ} {ϱ : ι → ℝ → ℝ} (hD : Dn volume n ϱ)
    {θ₁ θ₂ : Circ} {x : ℝ} (h : Integrable (fun p : ℝ × Circ => ell (θ₁ - p.2) (x - p.1) - ell (θ₂ - p.2) (x - p.1))
      (strT volume n (fun i r x => (x, th i r)) ϱ)) :
    HasSum (fun i => ∑ r ∈ Finset.Icc 1 (n i), ∫ u, ϱ i u * (ell (θ₁ - th i r) (x - u) - ell (θ₂ - th i r) (x - u)))
      (∫ p : ℝ × Circ, (ell (θ₁ - p.2) (x - p.1) - ell (θ₂ - p.2) (x - p.1)) ∂(strT volume n (fun i r x => (x, th i r)) ϱ)) := by
  have hm := (ellT_meas θ₁ x).sub (ellT_meas θ₂ x)
  have hp : ∀ (i : ι) (r : ℕ), Measurable fun x : ℝ => (x, th i r) := fun i r => by fun_prop
  have h1 := strT_hasSum_real hD hp hm h
  exact h1

/-! ### The differences of the potential for an infinite table -/

/-- The strings of one species telescope in a sum of differences. -/
theorem spec_tele_gen (α : ℝ) (i : Species) (g : Circ → ℝ) (s : ℝ) :
    ∑ r ∈ Finset.Icc 1 (i.len α), (g (((π + (s - π*α) : ℝ) : Circ) - ((angle α i r : ℝ) : Circ)) -
      g (((π + (s + π*α) : ℝ) : Circ) - ((angle α i r : ℝ) : Circ))) =
        g ((s + π * (i.sg α * i.wid α) : ℝ) : Circ) - g ((s - π * (i.sg α * i.wid α) : ℝ) : Circ) := by
  have h1 : ∀ r : ℕ, ((π + (s - π*α) : ℝ) : Circ) - ((angle α i (r+1) : ℝ) : Circ) =
      ((s - (π * (i.sg α * i.wid α) + 2 * ((r+1:ℕ):ℝ) * (π*α)) : ℝ) : Circ) := fun r => by
    rw [← AddCircle.coe_sub]
    exact coe_eq 1 (by unfold angle; push_cast; ring)
  have h2 : ∀ r : ℕ, ((π + (s + π*α) : ℝ) : Circ) - ((angle α i (r+1) : ℝ) : Circ) =
      ((s - (π * (i.sg α * i.wid α) + 2 * (r:ℝ) * (π*α)) : ℝ) : Circ) := fun r => by
    rw [← AddCircle.coe_sub]
    exact coe_eq 1 (by unfold angle; push_cast; ring)
  rw [sum_Icc_one]
  simp only [h1, h2]
  rw [Finset.sum_range_sub (fun r : ℕ => g ((s - (π * (i.sg α * i.wid α) + 2 * (r:ℝ) * (π*α)) : ℝ) : Circ))]
  obtain ⟨m, hm⟩ := spec_edge α i
  congr 2
  · exact coe_eq (m-1) (by push_cast; linear_combination -hm)
  · congr 1; push_cast; ring

/-- |log|1 - e^{-|u|+iθ}|| is bounded for θ away from 0. -/
theorem ell_far {ε : ℝ} (hε : 0 < ε) : ∃ B, 0 ≤ B ∧ ∀ θ : Circ, ε ≤ ‖θ‖ → ∀ u : ℝ, u ≠ 0 → |ell θ u| ≤ B := by
  rcases lt_or_ge π ε with h0 | h0
  · exact ⟨0, le_rfl, fun θ h => absurd (h.trans (LineS.norm_le_pi θ)) (not_le.2 h0)⟩
  have hκ : 0 < 1 - Real.cos ε := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h0 hε
    rw [Real.cos_zero] at this; linarith
  obtain ⟨m, hm⟩ : ∃ m, m = min (1 - Real.cos ε) 1 := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; exact lt_min hκ one_pos
  have m1 : m ≤ 1 := by rw [hm]; exact min_le_right _ _
  have m2 : m ≤ 1 - Real.cos ε := by rw [hm]; exact min_le_left _ _
  refine ⟨(|Real.log m| + Real.log 4) / 2, by have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); positivity,
    fun θ hθ u hu => ?_⟩
  obtain ⟨s, hs, h1⟩ := LineS.phase_rep θ
  -- θ = ±t with 0 ≤ t ≤ π
  obtain ⟨t, t0, t1, ht⟩ : ∃ t, 0 ≤ t ∧ t ≤ π ∧ ell θ u = ell ((t : ℝ) : Circ) u ∧ ‖θ‖ = t := by
    have e : ((π + s : ℝ) : Circ) = -((π - s : ℝ) : Circ) := by
      rw [← AddCircle.coe_neg]; exact coe_eq 1 (by push_cast; ring)
    have n1 : ‖((π - s : ℝ) : Circ)‖ = π - s := by
      rw [LineS.norm_coe_of (by rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]), abs_of_nonneg (by linarith [hs.2])]
    refine ⟨π - s, by linarith [hs.2], by linarith [hs.1], ?_⟩
    rcases h1 with h1 | h1
    · rw [h1, e, LineS.ell_neg, norm_neg]; exact ⟨rfl, n1⟩
    · rw [h1, e, neg_neg]; exact ⟨rfl, n1⟩
  rw [ht.2] at hθ
  have h3 : Real.cos t ≤ Real.cos ε := Real.cos_le_cos_of_nonneg_of_le_pi hε.le t1 hθ
  have hu' := abs_pos.2 hu
  rw [ht.1, ← ell_even, ell_eq t hu']
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-|u|) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact Real.exp_pos _
  have r1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.2 (by linarith)
  rw [← hr]
  have g1 : m ≤ 1 - 2 * r * Real.cos t + r^2 := by
    nlinarith [mul_nonneg r0.le (show 0 ≤ 1 - Real.cos t - m by linarith), sq_nonneg (1 - r)]
  have g2 : 1 - 2 * r * Real.cos t + r^2 ≤ 4 := by nlinarith [Real.neg_one_le_cos t]
  have l1 := Real.log_le_log m0 g1
  have l2 := Real.log_le_log (m0.trans_le g1) g2
  have l3 := neg_abs_le (Real.log m)
  have l4 := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  have l5 := abs_nonneg (Real.log m)
  rw [abs_le]
  constructor <;> linarith

/-- Convolutions with ell θ for θ away from 0. -/
theorem cvE_far {f : ℝ → ℝ} (hi : Integrable f) {θ : Circ} {B : ℝ} (h : ∀ u : ℝ, u ≠ 0 → |ell θ u| ≤ B) (x : ℝ) :
    |cvE f θ x| ≤ B * ∫ u, |f u| := by
  unfold cvE
  have h1 : ∀ᵐ u : ℝ, ‖f (x - u) * ell θ u‖ ≤ B * |f (x - u)| := by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with u hu
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (h u hu) (abs_nonneg _)
  have h2 := norm_integral_le_of_norm_le ((hi.abs.comp_sub_left x).const_mul B) h1
  rw [integral_const_mul, integral_sub_left_eq_self (fun u => |f u|) volume x] at h2
  exact h2

/-- 𝒟(x,π+s) = V(x+i(π+s-a)) - V(x+i(π+s+a)) of 13_matching.tex:5-7 for the string measure of an infinite table: only the two
ends of every string enter. -/
def Dc (α : ℝ) (ρ : ℕ → ℝ → ℝ) (s x : ℝ) : ℝ :=
  ∑' j : ℕ, (cvE (ρ (j+1)) ((s + π * ((row α (j+1)).σ * (row α (j+1)).A) : ℝ) : Circ) x -
    cvE (ρ (j+1)) ((s - π * ((row α (j+1)).σ * (row α (j+1)).A) : ℝ) : Circ) x)

section Infinite
variable (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ) (hc : ∀ j, 1 ≤ j → Continuous (ρ j))
  (hb : ∀ j, 1 ≤ j → ∃ R, ∀ x, |ρ j x| ≤ R)
include hL C hc hb

theorem Dc_row (s x : ℝ) (j : ℕ) :
    ∑ r ∈ Finset.Icc 1 ((Species.U (j+1)).len α), ∫ u, ρ (j+1) u *
      (ell (((π + (s - π*α) : ℝ) : Circ) - ((angle α (.U (j+1)) r : ℝ) : Circ)) (x - u) -
        ell (((π + (s + π*α) : ℝ) : Circ) - ((angle α (.U (j+1)) r : ℝ) : Circ)) (x - u)) =
    cvE (ρ (j+1)) ((s + π * ((row α (j+1)).σ * (row α (j+1)).A) : ℝ) : Circ) x -
      cvE (ρ (j+1)) ((s - π * ((row α (j+1)).σ * (row α (j+1)).A) : ℝ) : Circ) x := by
  obtain ⟨R, hR⟩ := hb (j+1) (by omega)
  have h1 := spec_tele_gen α (.U (j+1)) (fun θ => cvE (ρ (j+1)) θ x) s
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h1
  beta_reduce
  rw [cvE_eq (hc (j+1) (by omega)) hR, cvE_eq (hc (j+1) (by omega)) hR,
    ← integral_sub (cvE_int' (hc (j+1) (by omega)) hR _ x) (cvE_int' (hc (j+1) (by omega)) hR _ x)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  beta_reduce; ring

theorem Dc_sum {s x : ℝ}
    (a1 : Integrable (fun p : Circ × ℝ => ell (((π + (s - π*α) : ℝ) : Circ) - p.1) (x - p.2)) (mC (cylT α ⊤ ρ τ)))
    (a2 : Integrable (fun p : Circ × ℝ => ell (((π + (s + π*α) : ℝ) : Circ) - p.1) (x - p.2)) (mC (cylT α ⊤ ρ τ))) :
    ∫ p : Circ × ℝ, (ell (((π + (s - π*α) : ℝ) : Circ) - p.1) (x - p.2) -
      ell (((π + (s + π*α) : ℝ) : Circ) - p.1) (x - p.2)) ∂(mC (cylT α ⊤ ρ τ)) = Dc α ρ s x := by
  have h1 := a1.sub a2
  rw [mC_cylT] at h1 ⊢
  obtain ⟨h2, h3⟩ := swap_diff h1
  have h4 := lines_diff (th := fun (i : Sp ⊤) r => ((angle α i.1 r : ℝ) : Circ)) (Dn_of_competitor hL C) h2
  have h5 := (spTop.hasSum_iff).2 h4
  rw [h3]
  refine h5.tsum_eq.symm.trans ?_
  unfold Dc
  exact tsum_congr fun j => Dc_row hL C hc hb s x j

/-- At every height and almost every x the function `Dc` is the difference V(x+i(π+s-a)) - V(x+i(π+s+a)). -/
theorem Dc_ae (s : ℝ) :
    ∀ᵐ x : ℝ, Dc α ρ s x = VP (cylT α ⊤ ρ τ) (s - π*α) x - VP (cylT α ⊤ ρ τ) (s + π*α) x := by
  haveI := cylT_fin hL C
  filter_upwards [LineS.VC_sub (cylT α ⊤ ρ τ) ((π + (s - π*α) : ℝ) : Circ) ((π + (s + π*α) : ℝ) : Circ),
    LineS.ker_int (mC (cylT α ⊤ ρ τ)) ((π + (s - π*α) : ℝ) : Circ),
    LineS.ker_int (mC (cylT α ⊤ ρ τ)) ((π + (s + π*α) : ℝ) : Circ)] with x a0 a1 a2
  unfold VP
  rw [a0]
  exact (Dc_sum hL C hc hb a1.1 a2.1).symm

omit hc hb in
theorem rho_summ : Summable fun j : ℕ => ∫ u, |ρ (j+1) u| := by
  have h1 := (spTop.summable_iff).2 (Dn_of_competitor hL C).summ
  refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun u => abs_nonneg _) (fun j => ?_) h1
  have h2 := C.ρ_mem (j+1) (by omega) le_top
  have h3 : ∫ u, |ρ (j+1) u| = ∫ u, ρ (j+1) u := integral_congr_ae (h2.mono fun u hu => abs_of_nonneg hu.1)
  have h4 : 0 ≤ ∫ u, ρ (j+1) u := integral_nonneg_of_ae (h2.mono fun u hu => hu.1)
  have h5 : (1:ℝ) ≤ (row α (j+1)).u := by exact_mod_cast u_pos α (j+1) (by omega)
  change _ ≤ ((row α (j+1)).u : ℝ) * ∫ u, ρ (j+1) u
  rw [h3]
  nlinarith

/-- **𝒟 is continuous** in (s,x) away from the height π, that is for s ∉ 2πℤ. -/
theorem Dc_cont : ContinuousOn (fun p : ℝ × ℝ => Dc α ρ p.1 p.2) {p | ((p.1 : ℝ) : Circ) ≠ 0} := by
  have hπ := Real.pi_pos
  intro p₀ hp₀
  apply ContinuousAt.continuousWithinAt
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖((p₀.1 : ℝ) : Circ)‖ := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; exact norm_pos_iff.2 hp₀
  obtain ⟨B, B0, hB⟩ := ell_far (show 0 < δ/4 by positivity)
  obtain ⟨r₀, hr₀⟩ := exists_A_lt hL (show 0 < δ/(4*π) by positivity)
  have hcoe : Continuous fun s : ℝ => ((s : ℝ) : Circ) := AddCircle.continuous_mk' (2*π)
  have hU : IsOpen {p : ℝ × ℝ | δ/2 < ‖((p.1 : ℝ) : Circ)‖} := isOpen_lt continuous_const (hcoe.comp continuous_fst).norm
  choose R hR using fun j : ℕ => hb (j+1) (by omega)
  have hc' : ∀ j : ℕ, Continuous (ρ (j+1)) := fun j => hc (j+1) (by omega)
  have key : ContinuousOn (fun p : ℝ × ℝ => Dc α ρ p.1 p.2) {p : ℝ × ℝ | δ/2 < ‖((p.1 : ℝ) : Circ)‖} := by
    unfold Dc
    refine continuousOn_tsum (u := fun j => if j < r₀ then 2 * (R j * ∫ u, LineS.eB u) else 2 * (B * ∫ u, |ρ (j+1) u|)) ?_ ?_ ?_
    · intro j
      have a1 : ∀ c : ℝ, Continuous fun p : ℝ × ℝ => cvE (ρ (j+1)) ((p.1 + c : ℝ) : Circ) p.2 := fun c => by
        have b1 : Continuous fun p : ℝ × ℝ => (((p.1 + c : ℝ) : Circ), p.2) :=
          (hcoe.comp (continuous_fst.add continuous_const)).prodMk continuous_snd
        have b2 := (cvE_cont (hc' j) (hR j)).comp b1
        exact b2
      have a2 := a1 (-(π * ((row α (j+1)).σ * (row α (j+1)).A)))
      simp only [← sub_eq_add_neg] at a2
      exact ((a1 _).sub a2).continuousOn
    · refine (summable_nat_add_iff r₀).1 ?_
      have a1 := (((summable_nat_add_iff r₀).2 (rho_summ hL C)).mul_left B).mul_left 2
      refine a1.congr fun j => ?_
      rw [ite_eq_right (by omega)]
    · intro j p hp
      have hp : δ/2 < ‖((p.1 : ℝ) : Circ)‖ := hp
      rw [Real.norm_eq_abs]
      split_ifs with hj
      · have b1 := cvE_le (hc' j) (hR j) ((p.1 + π * ((row α (j+1)).σ * (row α (j+1)).A) : ℝ) : Circ) p.2
        have b2 := cvE_le (hc' j) (hR j) ((p.1 - π * ((row α (j+1)).σ * (row α (j+1)).A) : ℝ) : Circ) p.2
        have b3 := abs_sub (cvE (ρ (j+1)) ((p.1 + π * ((row α (j+1)).σ * (row α (j+1)).A) : ℝ) : Circ) p.2)
          (cvE (ρ (j+1)) ((p.1 - π * ((row α (j+1)).σ * (row α (j+1)).A) : ℝ) : Circ) p.2)
        linarith
      · have hA0 : 0 < (row α (j+1)).A := by
          have hI := (hL.adm (show 1 ≤ j+1 by omega) le_top).inv (j+1) le_rfl
          exact hI.c_pos.trans_le hI.c_le
        have hA : (row α (j+1)).A < δ/(4*π) := by
          rcases (not_lt.1 hj).eq_or_lt with h1 | h1
          · rw [← h1]; exact hr₀
          · exact (hL.A_strict (show 1 ≤ r₀+1 by omega) (show r₀+1 < j+1 by omega) le_top).trans hr₀
        have hw : |π * ((row α (j+1)).σ * (row α (j+1)).A)| < δ/4 := by
          rw [abs_mul, abs_mul, abs_of_pos hπ, abs_of_pos hA0]
          have : |(row α (j+1)).σ| = 1 := by rcases sg_cases α (j+1) with e | e <;> rw [e] <;> norm_num
          rw [this, one_mul]
          rw [lt_div_iff₀ (by positivity)] at hA
          linarith
        have n1 : ∀ c : ℝ, |c| < δ/4 → δ/4 ≤ ‖((p.1 + c : ℝ) : Circ)‖ := fun c hc => by
          have b1 := LineS.norm_coe_le c
          have b2 := norm_sub_le ((p.1 + c : ℝ) : Circ) ((c : ℝ) : Circ)
          rw [← AddCircle.coe_sub, add_sub_cancel_right] at b2
          linarith
        have hi := C.int_ρ (j+1) (by omega) le_top
        have b1 := cvE_far hi (hB _ (n1 _ hw)) p.2
        have b2 := cvE_far hi (hB _ (n1 _ (by rw [abs_neg]; exact hw))) p.2
        rw [← sub_eq_add_neg] at b2
        have b3 := abs_sub (cvE (ρ (j+1)) ((p.1 + π * ((row α (j+1)).σ * (row α (j+1)).A) : ℝ) : Circ) p.2)
          (cvE (ρ (j+1)) ((p.1 - π * ((row α (j+1)).σ * (row α (j+1)).A) : ℝ) : Circ) p.2)
        linarith
  refine key.continuousAt (hU.mem_nhds ?_)
  change δ/2 < ‖((p₀.1 : ℝ) : Circ)‖
  rw [← hδ]; linarith

end Infinite

/-! ### (5.3) at every point -/

theorem VP_cont {μ : Measure Cyl} (h : Continuous fun q : Circ × ℝ => VC μ q.1 q.2) :
    Continuous fun p : ℝ × ℝ => VP μ p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × ℝ => (((π + p.1 : ℝ) : Circ), p.2) :=
    ((AddCircle.continuous_mk' (2*π)).comp (continuous_const.add continuous_fst)).prodMk continuous_snd
  have h2 := h.comp h1
  exact h2

theorem VP_cont_x {μ : Measure Cyl} (h : Continuous fun q : Circ × ℝ => VC μ q.1 q.2) (s : ℝ) :
    Continuous fun x : ℝ => VP μ s x := by
  have h1 := (VP_cont h).comp (continuous_const.prodMk continuous_id : Continuous fun x : ℝ => (s, x))
  exact h1

theorem all_of_ae {μ : Measure Cyl} (h : Continuous fun q : Circ × ℝ => VC μ q.1 q.2) {s₁ s₂ : ℝ} {G : ℝ → ℂ} (hG : Continuous G)
    (h1 : ∀ᵐ x : ℝ, ((VP μ s₁ x - VP μ s₂ x : ℝ) : ℂ) = G x) (x : ℝ) : ((VP μ s₁ x - VP μ s₂ x : ℝ) : ℂ) = G x := by
  have h2 : Continuous fun x : ℝ => ((VP μ s₁ x - VP μ s₂ x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((VP_cont_x h s₁).sub (VP_cont_x h s₂))
  exact congrFun ((h2.ae_eq_iff_eq volume hG).1 h1) x

section Points
variable (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) (hr : Reg Λ (Plane.holes Λ T ρ τ))
  (hV : Continuous fun q : Circ × ℝ => VC (cylT α Λ ρ τ) q.1 q.2)
include hL C hr hV

/-- **(5.3) at every point** for the length D_r = u_r + v_r of every row, |y| ≤ πc_r. -/
theorem rowD_all {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) {y : ℝ} (hy : |y| ≤ π * (row α r).c) (x : ℝ) :
    ((VP (cylT α Λ ρ τ) (y - (row α r).σ * π * (row α r).d - π*α) x -
      VP (cylT α Λ ρ τ) (y + (row α r).σ * π * (row α r).d + π*α) x : ℝ) : ℂ) = mulS (XDh α (Plane.holes Λ T ρ τ) r) y x :=
  all_of_ae hV (mulS_cont_x (decD hL hr h1 h2) hy) (rowD hL C hr h1 h2 hy) x

/-- (5.3) at every point for the length u_r of every row, |y| ≤ πc_r. -/
theorem rowU_all {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) {y : ℝ} (hy : |y| ≤ π * (row α r).c) (x : ℝ) :
    ((VP (cylT α Λ ρ τ) (y - (row α r).σ * π * (row α r).A - π*α) x -
      VP (cylT α Λ ρ τ) (y + (row α r).σ * π * (row α r).A + π*α) x : ℝ) : ℂ) = mulS (XUh α (Plane.holes Λ T ρ τ) r) y x :=
  all_of_ae hV (mulS_cont_x (decUV hL hr r h1 h2).1 hy) (rowU hL C hr h1 h2 hy) x

/-- (5.3) at every point for the length v_r of every row, |y| ≤ πA_r. -/
theorem rowV_all {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) {y : ℝ} (hy : |y| ≤ π * (row α r).A) (x : ℝ) :
    ((VP (cylT α Λ ρ τ) (y + (row α r).σ * π * (row α r).c - π*α) x -
      VP (cylT α Λ ρ τ) (y - (row α r).σ * π * (row α r).c + π*α) x : ℝ) : ℂ) = mulS (XVh α (Plane.holes Λ T ρ τ) r) y x :=
  all_of_ae hV (mulS_cont_x (decUV hL hr r h1 h2).2 hy) (rowV hL C hr h1 h2 hy) x

end Points

/-! ### The measure (1.6) at equilibrium -/

/-- The measure (1.6) at (α, b, z), `targetE`, on the cylinder with its two ends. -/
def cylE (α b z : ℝ) : Measure Cyl := (targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl)

theorem cylE_eq (hL : IsLen α Λ) (b z : ℝ) : cylE α b z = cylT α Λ (rhoE Λ α b z) (tauE Λ α b z) := by
  unfold cylE cylT
  rw [targetE_small hL.le_half, hL.eq_len]

/-- **The potential of the measure (1.6) at equilibrium.**  For every row r the measure satisfies `DRow`.  If α is rational or
z ≠ 0, its potential is continuous on ℝ × ℝ/2πℤ and (5.3) holds at every point:
V(x+i(π+y-σπd-a)) - V(x+i(π+y+σπd+a)) = I_D(x,y) for D = u_r + v_r, d = A_r - c_r and |y| ≤ πc_r, where I_D has the transform
(π sinh(yq)/q) X_D(q) in x. -/
theorem string_potential (hL : IsLen α Λ) (b z : ℝ) :
    (∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Plane.holes Λ (TE α b z) (rhoE Λ α b z) (tauE Λ α b z)) (cylE α b z) r) ∧
    (Λ ≠ ⊤ ∨ z ≠ 0 → Continuous (fun q : Circ × ℝ => VC (cylE α b z) q.1 q.2) ∧
      ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ x y : ℝ, |y| ≤ π * (row α r).c →
        ((VP (cylE α b z) (y - (row α r).σ * π * (row α r).d - π*α) x -
          VP (cylE α b z) (y + (row α r).σ * π * (row α r).d + π*α) x : ℝ) : ℂ) =
            mulS (XDh α (Plane.holes Λ (TE α b z) (rhoE Λ α b z) (tauE Λ α b z)) r) y x) := by
  rw [cylE_eq hL b z]
  refine ⟨fun r h1 h2 => dRow_strings hL (eqComp hL b z) (eq_reg hL b z) h1 h2, fun h => ?_⟩
  have hV := potE_cont hL b z h
  exact ⟨hV, fun r h1 h2 x y hy => rowD_all hL (eqComp hL b z) (eq_reg hL b z) hV h1 h2 hy x⟩

#print axioms sF_strings
#print axioms fext_ae
#print axioms rowD
#print axioms dRow_strings
#print axioms VC_strings_cont
#print axioms potE_cont
#print axioms Dc_ae
#print axioms Dc_cont
#print axioms rowD_all
#print axioms string_potential
end XXZ.AnnalsGibbs.TBA.Ang
end
