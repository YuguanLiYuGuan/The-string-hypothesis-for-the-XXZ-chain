import AnnalsGibbs.ClaudeTBATiePV
import AnnalsGibbs.ClaudeTBALineM

/-!
(5.27) for the measure of the strings at rational angles α = p/s, 0 < α ≤ 1/2.

The phases of all strings differ from π - πα by a multiple of π/s, and none of them is π - πα.  So the strip |y| < π/s about the
height π - πα carries no string, and the transforms in x of the potential of the strings are combinations of cosh qy and sinh qy
there.  The odd part is the relation (5.3) for D_J = s.  The even part follows from the density of the strings on the line at the
phase π + π/s + πα and from (4.36).  This gives (5.27), differentiated in the height, for the strings (12_endpoints.tex:259-278).

Main results: `vertex_far`, `SS_mid`, `edge_strings`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Species Raw

variable {α : ℝ} {J : ℕ} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

/-! ### The phases of the strings -/

/-- The phases θ with π - πα - θ ∈ [πc, 2π - πc]. -/
def farS (α c : ℝ) : Set Circ := {θ | ∃ t : ℝ, π*c ≤ t ∧ t ≤ 2*π - π*c ∧ ((π - π*α : ℝ) : Circ) - θ = (t : Circ)}

theorem farS_meas (α c : ℝ) : MeasurableSet (farS α c) := by
  have h1 : IsCompact ((fun t : ℝ => (t : Circ)) '' Icc (π*c) (2*π - π*c)) := isCompact_Icc.image (AddCircle.continuous_mk' (2*π))
  have h2 : farS α c = (fun θ : Circ => ((π - π*α : ℝ) : Circ) - θ) ⁻¹' ((fun t : ℝ => (t : Circ)) '' Icc (π*c) (2*π - π*c)) := by
    ext θ
    constructor
    · rintro ⟨t, h3, h4, h5⟩
      exact ⟨t, ⟨h3, h4⟩, h5.symm⟩
    · rintro ⟨t, ⟨h3, h4⟩, h5⟩
      exact ⟨t, h3, h4, h5.symm⟩
  rw [h2]
  exact h1.isClosed.measurableSet.preimage (by fun_prop)

/-- The phases of the vertices of all strings are at least π/s away from π - πα. -/
theorem vertex_far (h : Complete α J) {i : Species} (hi : i.mem (J:ℕ∞)) {r : ℕ} (hr : r ∈ Finset.Icc 1 (i.len α)) :
    ((angle α i r : ℝ) : Circ) ∈ farS α (row α J).c := by
  have hπ := Real.pi_pos
  obtain ⟨hc, p, hp, -, -⟩ := h.rational
  set s := (row α J).u + (row α J).v with hs
  have hs1 : 1 ≤ s := by have := (h.inv J le_rfl).v_pos; omega
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs1
  have hs2 : (0:ℤ) < 2 * s := by omega
  -- the difference is a multiple of π/s
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ((π - π*α : ℝ) : Circ) - ((angle α i r : ℝ) : Circ) = ((π * n / s : ℝ) : Circ) := by
    obtain ⟨k, hk | hk⟩ := angle_orbit h i r
    · refine ⟨-(2*k*p), ?_⟩
      rw [hk, ← AddCircle.coe_sub]
      congr 1
      rw [hp]; push_cast; field_simp; ring
    · refine ⟨-(1 + 2*p + 2*k*p), ?_⟩
      rw [hk, ← AddCircle.coe_sub]
      congr 1
      rw [hc, hp]; push_cast; field_simp; ring
  have hm0 := Int.emod_nonneg n hs2.ne'
  have hm1 := Int.emod_lt_of_pos n hs2
  have e : ((π * n / s : ℝ) : Circ) = ((π * (n % (2*s) : ℤ) / s : ℝ) : Circ) := by
    refine coe_eq (n / (2*s)) ?_
    have h1 : ((n % (2*s) : ℤ) : ℝ) + 2 * s * ((n / (2*s) : ℤ) : ℝ) = n := by exact_mod_cast Int.emod_add_mul_ediv n (2*s)
    rw [← h1]
    field_simp
  have hm2 : n % (2*s) ≠ 0 := fun h0 => by
    refine no_vertex h hi hr ?_
    rw [e, h0, Int.cast_zero, mul_zero, zero_div, AddCircle.coe_zero, sub_eq_zero] at hn
    exact hn.symm
  have hm3 : (1:ℝ) ≤ ((n % (2*s) : ℤ) : ℝ) := by exact_mod_cast (by omega : (1:ℤ) ≤ n % (2*s))
  have hm4 : ((n % (2*s) : ℤ) : ℝ) ≤ 2*s - 1 := by exact_mod_cast (by omega : n % (2*s) ≤ 2*s - 1)
  refine ⟨π * (n % (2*s) : ℤ) / s, ?_, ?_, hn.trans e⟩
  · rw [hc, mul_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hs0.le
  · rw [hc, div_le_iff₀ hs0]
    have : (2 * π - π * (1/s)) * s = π * (2*s - 1) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hm4 hπ.le

/-- No string has a vertex at a height at distance less than π/s from π - πα. -/
theorem strJ_far (h : Complete α J) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : ∀ᵐ p ∂(strJ α J ρ τ), p.1 ∈ farS α (row α J).c := by
  have hS : MeasurableSet {p : Circ × ℝ | ¬ p.1 ∈ farS α (row α J).c} := (measurable_fst (farS_meas α _)).compl
  rw [ae_iff]
  unfold strJ Plane.target strT
  rw [Measure.map_apply measurable_swap hS, Measure.sum_apply _ (measurable_swap hS), tsum_eq_zero_iff]
  intro i
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Measure.map_apply (by fun_prop) (measurable_swap hS)]
  have e : (fun x : ℝ => (x, ((angle α i.1 r : ℝ) : Circ))) ⁻¹'
      (Prod.swap ⁻¹' {p : Circ × ℝ | ¬ p.1 ∈ farS α (row α J).c}) = ∅ := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, Prod.fst_swap, mem_empty_iff_false, iff_false, not_not]
    exact vertex_far h i.2 hr
  rw [e, measure_empty]

/-! ### The transforms in the strip -/

section Strip
variable {c q : ℝ}

theorem far_shift {θ : Circ} {t y : ℝ} (h : ((π - π*α : ℝ) : Circ) - θ = (t : Circ)) :
    ((π + (y - π*α) : ℝ) : Circ) - θ = ((t + y : ℝ) : Circ) := by
  rw [show ((t + y : ℝ) : Circ) = (t : Circ) + (y : Circ) from rfl, ← h, show π + (y - π*α) = (π - π*α) + y by ring,
    show (((π - π*α) + y : ℝ) : Circ) = ((π - π*α : ℝ) : Circ) + (y : Circ) from rfl]
  abel

/-- EC in the strip: EC(t+y) = cosh(qy) EC(t) - (sinh(qy)/π) k(t), k the transform of the kernel ∂_θ log|sinh((x+iθ)/2)|. -/
theorem EC_far (hc : 0 < c) (hq : q ≠ 0) {θ : Circ} (h : θ ∈ farS α c) {y : ℝ} (hy : |y| ≤ π*c) :
    (EC q (((π + (y - π*α) : ℝ) : Circ) - θ) : ℂ) = (Real.cosh (q*y) : ℂ) * (EC q (((π - π*α : ℝ) : Circ) - θ) : ℂ) -
      ((Real.sinh (q*y) / π : ℝ) : ℂ) * StripT.kH q (((π - π*α : ℝ) : Circ) - θ) := by
  have hπ := Real.pi_pos
  have hc' := mul_pos hπ hc
  obtain ⟨t, h1, h2, h3⟩ := h
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  have hs : Real.sinh (π*q) ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero hπ.ne' hq
  rw [far_shift h3, h3, EC_coe (by linarith) (by linarith), EC_coe (by linarith) (by linarith)]
  unfold StripT.kH
  rw [(kV_tr (by linarith) (by linarith) hq).2]
  norm_cast
  rw [show q * (π - (t + y)) = q * (π - t) - q * y by ring, Real.cosh_sub]
  field_simp

/-- The transform of the kernel in the strip: k(t+y) = cosh(qy) k(t) - π sinh(qy) EC(t). -/
theorem kH_far (hc : 0 < c) (hq : q ≠ 0) {θ : Circ} (h : θ ∈ farS α c) {y : ℝ} (hy : |y| < π*c) :
    StripT.kH q (((π + (y - π*α) : ℝ) : Circ) - θ) = (Real.cosh (q*y) : ℂ) * StripT.kH q (((π - π*α : ℝ) : Circ) - θ) -
      ((π * Real.sinh (q*y) : ℝ) : ℂ) * (EC q (((π - π*α : ℝ) : Circ) - θ) : ℂ) := by
  have hπ := Real.pi_pos
  have hc' := mul_pos hπ hc
  obtain ⟨t, h1, h2, h3⟩ := h
  obtain ⟨y1, y2⟩ := abs_lt.1 hy
  have hs : Real.sinh (π*q) ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero hπ.ne' hq
  rw [far_shift h3, h3, EC_coe (by linarith) (by linarith)]
  unfold StripT.kH
  rw [(kV_tr (by linarith) (by linarith) hq).2, (kV_tr (by linarith) (by linarith) hq).2]
  norm_cast
  rw [show q * (π - (t + y)) = q * (π - t) - q * y by ring, Real.sinh_sub]
  field_simp

variable (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] (hm : ∀ᵐ p ∂m, p.1 ∈ farS α c)
include hm

theorem kH_exp_int (q : ℝ) (θ : Circ) :
    Integrable (fun p : Circ × ℝ => StripT.kH q (θ - p.1) * Complex.exp (q * p.2 * Complex.I)) m := by
  refine Integrable.mono' (integrable_const π) ?_ (Eventually.of_forall fun p => ?_)
  · exact (((StripT.kH_meas q).comp_measurable (by fun_prop : Measurable fun p : Circ × ℝ => θ - p.1)).mul
      (Continuous.stronglyMeasurable (by fun_prop))).aestronglyMeasurable
  · rw [norm_mul, show ((q:ℂ) * p.2 * Complex.I) = ((q * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact StripT.kH_le q _

/-- S in the strip. -/
theorem SS_strip (hc : 0 < c) (hq : q ≠ 0) {y : ℝ} (hy : |y| ≤ π*c) :
    SS q m ((π + (y - π*α) : ℝ) : Circ) = (Real.cosh (q*y) : ℂ) * SS q m ((π - π*α : ℝ) : Circ) -
      ((Real.sinh (q*y) / π : ℝ) : ℂ) *
        ∫ p, StripT.kH q (((π - π*α : ℝ) : Circ) - p.1) * Complex.exp (q * p.2 * Complex.I) ∂m := by
  unfold SS
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((SS_int q m _).const_mul _) ((kH_exp_int m hm q _).const_mul _)]
  refine integral_congr_ae (hm.mono fun p hp => ?_)
  beta_reduce
  rw [EC_far hc hq hp hy]
  ring

/-- The transform of the vertical derivative in the strip. -/
theorem kH_strip (hc : 0 < c) (hq : q ≠ 0) {y : ℝ} (hy : |y| < π*c) :
    ∫ p, StripT.kH q (((π + (y - π*α) : ℝ) : Circ) - p.1) * Complex.exp (q * p.2 * Complex.I) ∂m =
      (Real.cosh (q*y) : ℂ) * (∫ p, StripT.kH q (((π - π*α : ℝ) : Circ) - p.1) * Complex.exp (q * p.2 * Complex.I) ∂m) -
        ((π * Real.sinh (q*y) : ℝ) : ℂ) * SS q m ((π - π*α : ℝ) : Circ) := by
  unfold SS
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((kH_exp_int m hm q _).const_mul _) ((SS_int q m _).const_mul _)]
  refine integral_congr_ae (hm.mono fun p hp => ?_)
  beta_reduce
  rw [kH_far hc hq hp hy]
  ring

end Strip

/-! ### The strings in the strip -/

section Str
local notation "ℋ" => Plane.holes (J:ℕ∞) T ρ τ
local notation "𝔪" => mC (cylT α (J:ℕ∞) ρ τ)
variable (hJ : Complete α J) (C : Plane.Competitor α J T ρ τ) (hr : Reg (J:ℕ∞) (Plane.holes (J:ℕ∞) T ρ τ))
include hJ

theorem cylT_far : ∀ᵐ p ∂𝔪, p.1 ∈ farS α (row α J).c := by
  rw [mC_cylT]; exact strJ_far hJ ρ τ

include C hr

/-- The odd part of the transform of the potential in the strip is given by (5.3) for D_J = s. -/
theorem kH_mid {q : ℝ} (hq : q ≠ 0) :
    ∫ p, StripT.kH q (((π - π*α : ℝ) : Circ) - p.1) * Complex.exp (q * p.2 * Complex.I) ∂𝔪 = ((π/2 : ℝ) : ℂ) * XDh α ℋ J q := by
  have hπ := Real.pi_pos
  have := cylT_fin hJ.isLen C
  have hc0 := hJ.isLen.c_pos hJ.one_le le_rfl
  have hc := mul_pos hπ hc0
  have a1 : |π * (row α J).c| ≤ π * (row α J).c := by rw [abs_of_pos hc]
  have hf := cylT_far (ρ := ρ) (τ := τ) hJ
  have e1 := last_SS hJ C (fun r h1 h2 => dRow_strings hJ.isLen C hr h1 (by exact_mod_cast h2)) hq (y := π * (row α J).c) a1
  have e2 : SS q 𝔪 ((π + (π * (row α J).c + π*α) : ℝ) : Circ) = SS q 𝔪 ((π + (-(π * (row α J).c) - π*α) : ℝ) : Circ) := by
    rw [← SS_neg (mC_refl (cylT_refl α (J:ℕ∞) ρ τ)) q ((π + (π * (row α J).c + π*α) : ℝ) : Circ), ← AddCircle.coe_neg]
    congr 1
    exact coe_eq (-1) (by push_cast; ring)
  have e3 := SS_strip 𝔪 hf hc0 hq (y := π * (row α J).c) a1
  have e4 := SS_strip 𝔪 hf hc0 hq (y := -(π * (row α J).c)) (by rwa [abs_neg])
  rw [e2, e3, e4, mul_neg, Real.sinh_neg, Real.cosh_neg] at e1
  have hs : (Real.sinh (q * (π * (row α J).c)) : ℂ) ≠ 0 := by
    have : Real.sinh (q * (π * (row α J).c)) ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero hq hc.ne'
    exact_mod_cast this
  have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  refine mul_left_cancel₀ hs ?_
  generalize (∫ p, StripT.kH q (((π - π*α : ℝ) : Circ) - p.1) * Complex.exp (q * p.2 * Complex.I) ∂𝔪) = K at e1 ⊢
  generalize SS q 𝔪 ((π - π*α : ℝ) : Circ) = S at e1
  generalize XDh α ℋ J q = φ at e1 ⊢
  generalize Real.sinh (q * (π * (row α J).c)) = s1 at e1 ⊢
  generalize Real.cosh (q * (π * (row α J).c)) = c1 at e1
  push_cast at e1 ⊢
  field_simp at e1 ⊢
  linear_combination -e1

/-- The even part of the transform of the potential in the strip, from the strings on the line at the phase π + π/s + πα and
(4.36). -/
theorem SS_mid {q : ℝ} (hq : q ≠ 0) :
    SS q 𝔪 ((π - π*α : ℝ) : Circ) = Rs (row α J).c (XDh α ℋ J) (fun u => T J u - ρ J u - τ u) q 0 := by
  have hπ := Real.pi_pos
  have hL := hJ.isLen
  have := cylT_fin hL C
  have hc0 := hL.c_pos hJ.one_le le_rfl
  have hc := mul_pos hπ hc0
  have hf := cylT_far (ρ := ρ) (τ := τ) hJ
  have hD : ∀ r : ℕ, 1 ≤ r → r ≤ J → DRow α ℋ (cylT α (J:ℕ∞) ρ τ) r := fun r h1 h2 =>
    dRow_strings hL C hr h1 (by exact_mod_cast h2)
  have km := kH_mid hJ C hr hq
  set c := (row α J).c with hcdef
  set W : ℝ → ℝ := fun u => T J u - ρ J u - τ u with hW
  set Φ := XDh α ℋ J with hΦ
  set X : ℂ := if (row α J).σ = 1 then XUh α ℋ J q else XVh α ℋ J q with hX
  set K := SS q 𝔪 ((π - π*α : ℝ) : Circ) with hK
  -- S in the strip
  have hS : ∀ y : ℝ, |y| ≤ π*c →
      SS q 𝔪 ((π + (y - π*α) : ℝ) : Circ) = (Real.cosh (q*y) : ℂ) * K - ((Real.sinh (q*y) / 2 : ℝ) : ℂ) * Φ q := by
    intro y hy
    rw [SS_strip 𝔪 hf hc0 hq hy, km, ← hK]
    have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    push_cast
    field_simp
  -- the kink at the phase π + πc + πα
  have d0 : HasDerivAt (fun b : ℝ => q * (π*c - b)) (-q) 0 := by simpa using ((hasDerivAt_id (0:ℝ)).const_sub (π*c)).const_mul q
  have d1 : HasDerivAt (fun b : ℝ => ((Real.sinh (q * (π*c - b)) : ℝ) : ℂ)) ((-(q * Real.cosh (q * (π*c))) : ℝ) : ℂ) 0 := by
    have h2 := d0.sinh.ofReal_comp
    rw [sub_zero] at h2
    exact h2.congr_deriv (by push_cast; ring)
  have d2 : HasDerivAt (fun b : ℝ => ((Real.cosh (q * (π*c - b)) : ℝ) : ℂ)) ((-(q * Real.sinh (q * (π*c))) : ℝ) : ℂ) 0 := by
    have h2 := d0.cosh.ofReal_comp
    rw [sub_zero] at h2
    exact h2.congr_deriv (by push_cast; ring)
  have d3 : HasDerivAt (fun b : ℝ => ((Real.sinh (q * b) : ℝ) : ℂ)) ((q : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt (fun b : ℝ => q * b) q 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul q
    exact h1.sinh.ofReal_comp.congr_deriv (by rw [mul_zero, Real.cosh_zero, one_mul])
  have d4 := (((((hasDerivAt_const (0:ℝ) ((Real.cosh (q * (π*c)) : ℝ) : ℂ)).sub d2).const_mul 2).mul_const K).add
    (((hasDerivAt_const (0:ℝ) ((Real.sinh (q * (π*c)) : ℝ) : ℂ)).sub d1).mul_const (Φ q))).sub (d3.mul_const X)
  have l1 := slope_right (G := fun b : ℝ => 2 * (((Real.cosh (q * (π*c)) : ℝ) : ℂ) - ((Real.cosh (q * (π*c - b)) : ℝ) : ℂ)) * K +
    (((Real.sinh (q * (π*c)) : ℝ) : ℂ) - ((Real.sinh (q * (π*c - b)) : ℝ) : ℂ)) * Φ q - ((Real.sinh (q * b) : ℝ) : ℂ) * X) d4 (by
      rw [sub_zero, mul_zero, Real.sinh_zero, Complex.ofReal_zero]; ring)
  have l2 := SS_kink hq 𝔪 ((π + (π * c + π*α) : ℝ) : Circ)
  have l3 := tendsto_nhds_unique l2 (l1.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hc] with b hb
    obtain ⟨b0, b1⟩ := hb
    have a0 : |π*c| ≤ π*c := by rw [abs_of_pos hc]
    have a1 : |π*c - b| ≤ π*c := by rw [abs_of_pos (by linarith)]; linarith
    have a2 : |-(π*c)| ≤ π*c := by rw [abs_neg]; exact a0
    have a3 : |b - π*c| ≤ π*c := by rw [abs_sub_comm]; exact a1
    have a4 : |b| ≤ π*c := by rw [abs_of_pos b0]; exact b1.le
    have a5 : |(0:ℝ)| ≤ π*c := by rw [abs_zero]; exact hc.le
    have e4 := last_SS hJ C hD hq (y := π*c - b) a1
    have e5 := far_SS hJ hD hq (y := b) a4
    have e6 := far_SS hJ hD hq (y := 0) a5
    rw [← hX] at e5 e6
    rw [mul_zero, Real.sinh_zero, Complex.ofReal_zero, neg_zero, zero_mul, zero_add, zero_add] at e6
    rw [show π + (b + (-(π*c) - π*α)) = π + (b - π*c - π*α) by ring, hS _ a3] at e5
    rw [hS _ a2] at e6
    rw [hS _ a1] at e4
    rw [show q * (b - π*c) = -(q * (π*c - b)) by ring, Real.cosh_neg, Real.sinh_neg] at e5
    rw [show q * -(π*c) = -(q * (π*c)) by ring, Real.cosh_neg, Real.sinh_neg] at e6
    rw [← AddCircle.coe_sub, ← AddCircle.coe_add,
      show π + (π*c + π*α) - b = π + (π*c - b + π*α) by ring, show π + (π*c + π*α) + b = π + (b + (π*c + π*α)) by ring]
    congr 1
    push_cast at e4 e5 e6 ⊢
    linear_combination 2 * e6 - e4 - e5))
  have hML : ML q 𝔪 ((π + (π * c + π*α) : ℝ) : Circ) = if (row α J).σ = 1 then ft (ρ J) q else ft τ q := by
    rw [mC_cylT]; exact ML_strJ_one hJ C q
  rw [hML] at l3
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hsc : (Real.sinh (π*q*c) : ℂ) ≠ 0 := by
    have : Real.sinh (π*q*c) ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero (mul_ne_zero hπ.ne' hq) hc0.ne'
    exact_mod_cast this
  have hs1 : (Real.sinh (π*q) : ℂ) ≠ 0 := by
    have : Real.sinh (π*q) ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero hπ.ne' hq
    exact_mod_cast this
  have k1 : 2 * (if (row α J).σ = 1 then ft (ρ J) q else ft τ q) = 2 * (Real.sinh (π*q*c) : ℂ) * K + (Ch c q : ℂ) * Φ q - X := by
    refine mul_left_cancel₀ hq0 ?_
    rw [← mul_assoc, mul_comm (q:ℂ) 2, l3]
    unfold Ch
    rw [show q * (π*c) = π*q*c by ring, show π*c*q = π*q*c by ring]
    push_cast
    ring
  -- (4.36) and (4.37)
  obtain ⟨j1, j2⟩ := C.jump_terminal hJ rfl q
  have j3 := ft_holes_last hJ C q
  have j4 : ft W q = ft (T J) q - ft (ρ J) q - ft τ q := by
    have i1 := ft_int (C.int_T J hJ.one_le le_rfl) q
    have i2 := ft_int (C.int_ρ J hJ.one_le le_rfl) q
    have i3 := ft_int (C.int_τ J rfl) q
    have h1 := integral_sub (i1.sub i2) i3
    simp only [Pi.sub_apply] at h1
    unfold ft
    rw [← integral_sub i1 i2, ← h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [hW]; push_cast; ring
  rw [← hcdef] at j1 j2
  have eΦ : Φ q = XD α q (Fh J T ρ τ q) J := rfl
  have k2 : 2 * (Real.sinh (π*q*c) : ℂ) * K = (Sh c q : ℂ) - ft W q := by
    rcases Plane.sg_cases α J with hσ | hσ
    · rw [hσ, ite_eq_left rfl] at k1 hX
      rw [hσ] at j1
      have eX : X = XU α q (Fh J T ρ τ q) J := hX
      push_cast at j1
      rw [eΦ, eX] at k1
      linear_combination -k1 - j1 + j3 + j4
    · have h1 : ¬ (row α J).σ = 1 := by rw [hσ]; norm_num
      rw [ite_eq_right h1] at k1 hX
      have eX : X = XV α q (Fh J T ρ τ q) J := hX
      rw [hσ] at j2
      push_cast at j2
      rw [eΦ, eX] at k1
      linear_combination -k1 + j2 - j3 + j4
  unfold Rs
  rw [mul_zero, Real.cosh_zero, Real.sinh_zero, zero_div, Complex.ofReal_zero, zero_mul, sub_zero]
  have e7 : (Sh c q : ℂ) = (Real.sinh (π*q*c) : ℂ) / (Real.sinh (π*q) : ℂ) := by
    unfold Sh
    rw [ite_eq_right hq, show π*c*q = π*q*c by ring]
    push_cast; ring
  rw [e7] at k2
  push_cast at k2 hsc hs1 ⊢
  field_simp at k2 ⊢
  linear_combination k2

/-- The transform of the vertical derivative of the potential of the strings at every height of the strip. -/
theorem KV_strip_tr {q : ℝ} (hq : q ≠ 0) {y : ℝ} (hy : |y| < π * (row α J).c) :
    ft (KV (cylT α (J:ℕ∞) ρ τ) ((π + (y - π*α) : ℝ) : Circ)) q =
      StripT.Rg (row α J).c (XDh α ℋ J) (fun u => T J u - ρ J u - τ u) q y := by
  have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have := cylT_fin hJ.isLen C
  rw [StripT.KV_ft, kH_strip 𝔪 (cylT_far (ρ := ρ) (τ := τ) hJ) (hJ.isLen.c_pos hJ.one_le le_rfl) hq hy, kH_mid hJ C hr hq,
    SS_mid hJ C hr hq]
  unfold Rs StripT.Rg
  rw [mul_zero, Real.cosh_zero, Real.sinh_zero, zero_div, Complex.ofReal_zero, zero_mul, sub_zero]
  push_cast
  ring

/-- **(5.27), differentiated in the height, for the strings** at every height |y| < π/s and almost every x. -/
theorem edge_strings {y : ℝ} (hy : |y| < π * (row α J).c) :
    ∀ᵐ x : ℝ, KV (cylT α (J:ℕ∞) ρ τ) ((π + (y - π*α) : ℝ) : Circ) x =
      Th' x y / 2 + π/2 * (mulC (XDh α ℋ J) y x).re + 1/(4*(row α J).c) * ∫ u, (T J u - ρ J u - τ u) *
        (Real.sin (y/(row α J).c) / (Real.cosh ((x-u)/(row α J).c) + Real.cos (y/(row α J).c))) := by
  have hπ := Real.pi_pos
  have hL := hJ.isLen
  have := cylT_fin hL C
  have hc := hL.c_pos hJ.one_le le_rfl
  have hc1 : (row α J).c < 1 := by rw [hJ.c_eq]; exact hL.A_lt hJ.one_le le_rfl
  have hyπ : |y| < π := hy.trans (mul_lt_of_lt_one_right hπ hc1)
  have hd := (dRow_strings hL C hr hJ.one_le le_rfl).dD
  have hW : Integrable fun u => T J u - ρ J u - τ u :=
    ((C.int_T J hJ.one_le le_rfl).sub (C.int_ρ J hJ.one_le le_rfl)).sub (C.int_τ J rfl)
  have htr := fun q hq => KV_strip_tr (q := q) (y := y) hJ C hr hq hy
  set Φ := XDh α ℋ J with hΦ
  set c := (row α J).c with hcdef
  set W : ℝ → ℝ := fun u => T J u - ρ J u - τ u with hWdef
  have hwt : ∀ q : ℝ, q ≠ 0 → Integrable (fun x => ∫ u, W u * StripT.kW c y (x - u)) ∧
      ft (fun x => ∫ u, W u * StripT.kW c y (x - u)) q =
        ((2*π*c * Real.sinh (q*y) / Real.sinh (π*q*c) : ℝ) : ℂ) * ft W q := fun q hq => StripT.wW_tr hc hy hW hq
  set F : ℝ → ℝ := KV (cylT α (J:ℕ∞) ρ τ) ((π + (y - π*α) : ℝ) : Circ) with hF
  have iF : Integrable F := KV_int _ _
  have iT := (StripT.Th'_tr hyπ (q := 1) one_ne_zero).1
  have iC := (hwt 1 one_ne_zero).1
  set g : ℝ → ℝ := fun x => F x + (-(1/2) * Th' x y + -(1/(4*c)) * ∫ u, W u * StripT.kW c y (x - u)) with hg
  have i3 : Integrable fun x => -(1/2) * Th' x y := iT.const_mul _
  have i4 : Integrable fun x => -(1/(4*c)) * ∫ u, W u * StripT.kW c y (x - u) := iC.const_mul _
  have i5 : Integrable fun x => -(1/2) * Th' x y + -(1/(4*c)) * ∫ u, W u * StripT.kW c y (x - u) := i3.add i4
  have ig : Integrable g := iF.add i5
  -- its transform
  have e1 : ∀ q : ℝ, q ≠ 0 → ft g q = ((π/2 : ℝ) : ℂ) * (((Real.cosh (y*q) : ℝ) : ℂ) * Φ q) := fun q hq => by
    rw [hg, Plane.ft_add iF i5, Plane.ft_add i3 i4, Plane.ft_smul, Plane.ft_smul, (StripT.Th'_tr hyπ hq).2, (hwt q hq).2,
      htr q hq]
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    unfold StripT.Rg
    rw [mul_comm y q]
    push_cast
    field_simp
    ring
  have i2 := (dec_int hd hy.le).const_mul ((π/2 : ℝ) : ℂ)
  have e2 : ft g =ᵐ[volume] fun q : ℝ => ((π/2 : ℝ) : ℂ) * (((Real.cosh (y*q) : ℝ) : ℂ) * Φ q) := by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with q hq
    exact e1 q hq
  filter_upwards [fext_ae ig (i2.congr e2.symm)] with x hx
  have e3 : fext (ft g) x = ((π/2 : ℝ) : ℂ) * mulC Φ y x := by
    have h1 : ∫ κ : ℝ, ft g κ * Complex.exp (-(κ * (x:ℂ) * Complex.I)) =
        ((π/2 : ℝ) : ℂ) * ∫ κ : ℝ, ((Real.cosh (y * κ) : ℝ) : ℂ) * Φ κ * Complex.exp (-(κ * (x:ℂ) * Complex.I)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (e2.mono fun q hq => by beta_reduce; rw [hq]; ring)
    unfold fext mulC
    rw [h1]; ring
  have e4 : g x = π/2 * (mulC Φ y x).re := by
    have h1 := congrArg Complex.re (hx.symm.trans e3)
    rwa [Complex.ofReal_re, Complex.re_ofReal_mul] at h1
  have e5 : F x = Th' x y / 2 + π/2 * (mulC Φ y x).re + 1/(4*c) * ∫ u, W u * StripT.kW c y (x - u) := by
    rw [← e4, hg]; ring
  exact e5

end Str

#print axioms vertex_far
#print axioms SS_mid
#print axioms edge_strings
end XXZ.AnnalsGibbs.TBA.Ang
end
