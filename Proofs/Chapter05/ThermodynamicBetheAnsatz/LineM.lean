import AnnalsGibbs.ClaudeTBAKink
import AnnalsGibbs.ClaudeTBAStripT
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
The measures on the lines at rational angles (13_matching.tex, (5.28)-(5.30) and "Determination of the line measures").

The relation (5.27) at the phases π + y - a, |y| ≤ πc, c = c_J = 1/s, fixes the kinks of S(θ), and hence the part of the root
measure on the two lines at the phases π - a and π + πc + a.  The first is zero.  The second has the density ρ_+ if σ_J = 1 and
ρ_- if σ_J = -1, by (4.36) and (4.37).  Every vertex of a string lies on the orbit of one of the two phases under the rotation by 2a,
so the root measure and the strings agree on every line that carries a string.  The masses are equal, hence the measures.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Species Raw

variable {α : ℝ} {J : ℕ} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {μ : Measure Cyl}

/-- (5.27) for the limit of the root measures, differentiated in the height: the vertical derivative of the potential at the
phase π + y - a, |y| < πc_J, where W = T - ρ_+ - ρ_- is the density (4.37). -/
def EdgeV (α : ℝ) (J : ℕ) (T ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (μ : Measure Cyl) : Prop :=
  ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c → KV μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 =
    Th' p.1 p.2 / 2 + π/2 * (mulC (XDh α (Plane.holes (J:ℕ∞) T ρ τ) J) p.2 p.1).re +
      1/(4*(row α J).c) * ∫ u, (T J u - ρ J u - τ u) *
        (Real.sin (p.2/(row α J).c) / (Real.cosh ((p.1-u)/(row α J).c) + Real.cos (p.2/(row α J).c)))

theorem slope_right {G : ℝ → ℂ} {G' : ℂ} (h : HasDerivAt G G' 0) (h0 : G 0 = 0) :
    Tendsto (fun b : ℝ => G b / (b:ℂ)) (𝓝[>] 0) (𝓝 G') := by
  refine h.tendsto_slope_zero_right.congr fun b => ?_
  rw [zero_add, h0, sub_zero, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

theorem deriv_comp {R : ℝ → ℂ} {R' : ℂ} {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt R R' (f x)) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun b : ℝ => R (f b)) ((f' : ℂ) * R') x := by
  have h1 := HasDerivAt.scomp x h hf
  rw [Complex.real_smul] at h1
  exact h1

section Edge
local notation "ℋ" => Plane.holes (J:ℕ∞) T ρ τ
variable (hJ : Complete α J) (C : Plane.Competitor α J T ρ τ) (hr : Reg (J:ℕ∞) (Plane.holes (J:ℕ∞) T ρ τ))
  (hD : ∀ r : ℕ, 1 ≤ r → r ≤ J → DRow α (Plane.holes (J:ℕ∞) T ρ τ) μ r) (hE : EdgeV α J T ρ τ μ)
include hJ C hr hD hE

theorem edge_tr [IsFiniteMeasure μ] {q : ℝ} (hq : q ≠ 0) {y₁ y₂ : ℝ} (h1 : |y₁| ≤ π * (row α J).c) (h2 : |y₂| ≤ π * (row α J).c) :
    SS q (mC μ) ((π + (y₂ - π*α) : ℝ) : Circ) - SS q (mC μ) ((π + (y₁ - π*α) : ℝ) : Circ) =
      Rs (row α J).c (XDh α ℋ J) (fun u => T J u - ρ J u - τ u) q y₂ - Rs (row α J).c (XDh α ℋ J) (fun u => T J u - ρ J u - τ u) q y₁ := by
  have hL := hJ.isLen
  have hd := hD J hJ.one_le le_rfl
  have hc1 : (row α J).c < 1 := by rw [hJ.c_eq]; exact hL.A_lt hJ.one_le le_rfl
  refine strip_tr μ (hL.c_pos hJ.one_le le_rfl) hc1 hd.dD hd.cD (fun κ => ?_)
    (((C.int_T J hJ.one_le le_rfl).sub (C.int_ρ J hJ.one_le le_rfl)).sub (C.int_τ J rfl)) hE hq h1 h2
  rw [XDh_eq hL hr hJ.one_le le_rfl, ft_symm]

/-- The root measure has no mass on the line at the phase π - a. -/
theorem ML_zero [IsFiniteMeasure μ] {q : ℝ} (hq : q ≠ 0) : ML q (mC μ) ((π - π*α : ℝ) : Circ) = 0 := by
  have hc := mul_pos Real.pi_pos (hJ.isLen.c_pos hJ.one_le le_rfl)
  set R := Rs (row α J).c (XDh α ℋ J) (fun u => T J u - ρ J u - τ u) q with hR
  have d0 := StripT.Rs_deriv (row α J).c (XDh α ℋ J) (fun u => T J u - ρ J u - τ u) q 0
  rw [← hR] at d0
  have d1 : HasDerivAt (fun b : ℝ => R (-b)) (-(-((q/π : ℝ) : ℂ) * StripT.Rg (row α J).c (XDh α ℋ J) (fun u => T J u - ρ J u - τ u) q 0)) 0 := by
    refine (deriv_comp (f := fun b : ℝ => -b) (by rw [neg_zero]; exact d0) ((hasDerivAt_id (0:ℝ)).neg)).congr_deriv ?_
    push_cast; ring
  have d2 := (((hasDerivAt_const (0:ℝ) (2 * R 0)).sub d1).sub d0)
  have l1 := slope_right (G := fun b : ℝ => 2 * R 0 - R (-b) - R b) d2 (by beta_reduce; rw [neg_zero]; ring)
  have l2 := SS_kink hq (mC μ) ((π - π*α : ℝ) : Circ)
  have l3 := tendsto_nhds_unique l2 (l1.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hc] with b hb
    have a0 : |(0:ℝ)| ≤ π * (row α J).c := by rw [abs_zero]; exact hc.le
    have a1 : |b| ≤ π * (row α J).c := by rw [abs_of_pos hb.1]; exact hb.2.le
    have e1 := edge_tr hJ C hr hD hE hq (y₁ := -b) (y₂ := 0) (by rwa [abs_neg]) a0
    have e2 := edge_tr hJ C hr hD hE hq (y₁ := b) (y₂ := 0) a1 a0
    rw [← hR] at e1 e2
    rw [show ((π - π*α : ℝ) : Circ) = ((π + (0 - π*α) : ℝ) : Circ) by congr 1; ring, ← AddCircle.coe_sub, ← AddCircle.coe_add,
      show π + (0 - π*α) - b = π + (-b - π*α) by ring, show π + (0 - π*α) + b = π + (b - π*α) by ring]
    congr 1
    linear_combination -e1 - e2))
  have hq' : (2 * q : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hq)
  refine (mul_eq_zero.1 ?_).resolve_left hq'
  rw [l3]; ring

omit C hr hE in
/-- The relation at u_J if σ_J = 1, at v_J if σ_J = -1: both have A_J = c_J. -/
theorem far_SS [IsFiniteMeasure μ] {q : ℝ} (hq : q ≠ 0) {y : ℝ} (hy : |y| ≤ π * (row α J).c) :
    SS q (mC μ) ((π + (y + (-(π * (row α J).c) - π*α)) : ℝ) : Circ) - SS q (mC μ) ((π + (y + (π * (row α J).c + π*α)) : ℝ) : Circ) =
      -(Real.sinh (q * y) : ℂ) * (if (row α J).σ = 1 then XUh α ℋ J q else XVh α ℋ J q) := by
  have hL := hJ.isLen
  have hJ1 := hJ.one_le
  have hc := mul_pos Real.pi_pos (hL.c_pos hJ1 le_rfl)
  have hU : URow α ℋ μ J := by
    have h1 := uRow hL (fun r a b => hD r a (by exact_mod_cast b)) (J-1) (by rw [show J - 1 + 1 = J by omega])
    rwa [show J - 1 + 1 = J by omega] at h1
  have hA := hJ.c_eq
  rcases Plane.sg_cases α J with hσ | hσ
  · rw [ite_eq_left hσ]
    refine SS_of_mulS hc hU.dU hU.cU (hU.eU.mono fun p hp hy => ?_) hq hy
    rw [← hp hy, hσ, one_mul, ← hA, ← add_assoc, ← add_sub_assoc, ← sub_eq_add_neg]
  · have h1 : ¬ (row α J).σ = 1 := by rw [hσ]; norm_num
    rw [ite_eq_right h1]
    refine SS_of_mulS hc (by rw [hA]; exact hU.dV) hU.cV (hU.eV.mono fun p hp hy => ?_) hq hy
    rw [← hp (by rwa [← hA]), hσ, show p.2 + (-(π * (row α J).c) - π*α) = p.2 + -1 * π * (row α J).c - π*α by ring,
      show p.2 + (π * (row α J).c + π*α) = p.2 - -1 * π * (row α J).c + π*α by ring]

/-- On the line at the phase π + πc + a the root measure has the density ρ_+ if σ = 1 and ρ_- if σ = -1. -/
theorem ML_one [IsFiniteMeasure μ] {q : ℝ} (hq : q ≠ 0) :
    ML q (mC μ) ((π + (π * (row α J).c + π*α) : ℝ) : Circ) = if (row α J).σ = 1 then ft (ρ J) q else ft τ q := by
  have hπ := Real.pi_pos
  have hL := hJ.isLen
  have hc := mul_pos hπ (hL.c_pos hJ.one_le le_rfl)
  set c := (row α J).c with hcdef
  set W : ℝ → ℝ := fun u => T J u - ρ J u - τ u with hW
  set Φ := XDh α ℋ J with hΦ
  set R := Rs c Φ W q with hR
  set X : ℂ := if (row α J).σ = 1 then XUh α ℋ J q else XVh α ℋ J q with hX
  have d0 := fun y => StripT.Rs_deriv c Φ W q y
  rw [← hR] at d0
  have d1 : HasDerivAt (fun b : ℝ => R (π*c - b)) (-(-((q/π : ℝ) : ℂ) * StripT.Rg c Φ W q (π*c))) 0 := by
    refine (deriv_comp (f := fun b : ℝ => π*c - b) (by rw [sub_zero]; exact d0 _) ((hasDerivAt_id (0:ℝ)).const_sub (π*c))).congr_deriv ?_
    push_cast; ring
  have d2 : HasDerivAt (fun b : ℝ => R (b - π*c)) (-((q/π : ℝ) : ℂ) * StripT.Rg c Φ W q (-(π*c))) 0 := by
    refine (deriv_comp (f := fun b : ℝ => b - π*c) (by rw [zero_sub]; exact d0 _) ((hasDerivAt_id (0:ℝ)).sub_const (π*c))).congr_deriv ?_
    push_cast; ring
  have d3 : HasDerivAt (fun b : ℝ => ((Real.sinh (q * (π*c - b)) : ℝ) : ℂ)) ((-(q * Real.cosh (q * (π*c))) : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt (fun b : ℝ => q * (π*c - b)) (-q) 0 := by simpa using ((hasDerivAt_id (0:ℝ)).const_sub (π*c)).const_mul q
    have h2 := h1.sinh.ofReal_comp
    rw [sub_zero] at h2
    refine h2.congr_deriv ?_
    push_cast; ring
  have d4 : HasDerivAt (fun b : ℝ => ((Real.sinh (q * b) : ℝ) : ℂ)) ((q : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt (fun b : ℝ => q * b) q 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul q
    have h2 := h1.sinh.ofReal_comp
    refine h2.congr_deriv ?_
    rw [mul_zero, Real.cosh_zero, one_mul]
  have d5 := ((((hasDerivAt_const (0:ℝ) (R (π*c))).sub d1).add (((hasDerivAt_const (0:ℝ) ((Real.sinh (q * (π*c)) : ℝ) : ℂ)).sub d3).mul_const (Φ q))).add
    ((hasDerivAt_const (0:ℝ) (R (-(π*c)))).sub d2)).sub (d4.mul_const X)
  have l1 := slope_right (G := fun b : ℝ => R (π*c) - R (π*c - b) + (((Real.sinh (q * (π*c)) : ℝ) : ℂ) - ((Real.sinh (q * (π*c - b)) : ℝ) : ℂ)) * Φ q +
    (R (-(π*c)) - R (b - π*c)) - ((Real.sinh (q * b) : ℝ) : ℂ) * X) d5 (by
      beta_reduce; rw [sub_zero, zero_sub, mul_zero, Real.sinh_zero, Complex.ofReal_zero]; ring)
  have l2 := SS_kink hq (mC μ) ((π + (π * c + π*α) : ℝ) : Circ)
  have l3 := tendsto_nhds_unique l2 (l1.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hc] with b hb
    obtain ⟨b0, b1⟩ := hb
    have a0 : |π*c| ≤ π*c := by rw [abs_of_pos hc]
    have a1 : |π*c - b| ≤ π*c := by rw [abs_of_pos (by linarith)]; linarith
    have a2 : |-(π*c)| ≤ π*c := by rw [abs_neg]; exact a0
    have a3 : |b - π*c| ≤ π*c := by rw [abs_sub_comm]; exact a1
    have a4 : |b| ≤ π*c := by rw [abs_of_pos b0]; exact b1.le
    have a5 : |(0:ℝ)| ≤ π*c := by rw [abs_zero]; exact hc.le
    have e1 := edge_tr hJ C hr hD hE hq (y₁ := π*c - b) (y₂ := π*c) a1 a0
    have e2 := edge_tr hJ C hr hD hE hq (y₁ := b - π*c) (y₂ := -(π*c)) a3 a2
    have e3 := last_SS hJ C hD hq (y := π*c) a0
    have e4 := last_SS hJ C hD hq (y := π*c - b) a1
    have e5 := far_SS hJ hD hq (y := b) a4
    have e6 := far_SS hJ hD hq (y := 0) a5
    rw [← hR] at e1 e2
    rw [← hX] at e5 e6
    rw [mul_zero, Real.sinh_zero, Complex.ofReal_zero, neg_zero, zero_mul, zero_add, zero_add] at e6
    rw [show π + (b + (-(π*c) - π*α)) = π + (b - π*c - π*α) by ring] at e5
    rw [← AddCircle.coe_sub, ← AddCircle.coe_add,
      show π + (π*c + π*α) - b = π + (π*c - b + π*α) by ring, show π + (π*c + π*α) + b = π + (b + (π*c + π*α)) by ring]
    congr 1
    linear_combination -e1 - e2 + e3 - e4 + e6 - e5))
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have hsc : (Real.sinh (π*q*c) : ℂ) ≠ 0 := by
    have : Real.sinh (π*q*c) ≠ 0 := by
      rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero (mul_ne_zero hπ.ne' hq) (hL.c_pos hJ.one_le le_rfl).ne'
    exact_mod_cast this
  have hs1 : (Real.sinh (π*q) : ℂ) ≠ 0 := by
    have : Real.sinh (π*q) ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero hπ.ne' hq
    exact_mod_cast this
  -- the value of the kink
  have k1 : 2 * ML q (mC μ) ((π + (π * c + π*α) : ℝ) : Circ) = (Sh c q : ℂ) - ft W q + Ch c q * Φ q - X := by
    refine mul_left_cancel₀ hq0 ?_
    rw [← mul_assoc, mul_comm (q:ℂ) 2, l3]
    unfold StripT.Rg Sh Ch
    rw [ite_eq_right hq, show q * -(π*c) = -(π*q*c) by ring, Real.sinh_neg, Real.cosh_neg, show q * (π*c) = π*q*c by ring,
      show π*c*q = π*q*c by ring]
    generalize ft W q = w
    generalize Φ q = φ
    generalize Real.sinh (π*q*c) = s1 at hsc ⊢
    generalize Real.cosh (π*q*c) = c1
    generalize Real.sinh (π*q) = s2 at hs1 ⊢
    push_cast
    field_simp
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
  have hX' := hX
  rcases Plane.sg_cases α J with hσ | hσ
  · rw [ite_eq_left hσ] at hX' ⊢
    have eX : X = XU α q (Fh J T ρ τ q) J := hX'
    rw [hσ] at j1
    push_cast at j1
    rw [eΦ, eX] at k1
    linear_combination k1/2 + j1/2 - j3/2 - j4/2
  · have h1 : ¬ (row α J).σ = 1 := by rw [hσ]; norm_num
    rw [ite_eq_right h1] at hX' ⊢
    have eX : X = XV α q (Fh J T ρ τ q) J := hX'
    rw [hσ] at j2
    push_cast at j2
    rw [eΦ, eX] at k1
    linear_combination k1/2 - j2/2 + j3/2 - j4/2

end Edge

/-! ### Measures on lines -/

/-- The part of m on the line at the phase θ. -/
def lineM (m : Measure (Circ × ℝ)) (θ : Circ) : Measure ℝ := (m.restrict {p : Circ × ℝ | p.1 = θ}).map Prod.snd

instance (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] (θ : Circ) : IsFiniteMeasure (lineM m θ) := by unfold lineM; infer_instance

theorem charFun_lineM (m : Measure (Circ × ℝ)) (θ : Circ) (q : ℝ) : charFun (lineM m θ) q = ML q m θ := by
  rw [charFun_apply_real]
  unfold lineM ML
  rw [integral_map measurable_snd.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

theorem lineM_eq {m m' : Measure (Circ × ℝ)} [IsFiniteMeasure m] [IsFiniteMeasure m'] {θ : Circ}
    (h : ∀ q : ℝ, q ≠ 0 → ML q m θ = ML q m' θ) : lineM m θ = lineM m' θ := by
  refine Measure.ext_of_charFun (Continuous.ext_on (dense_compl_singleton (0:ℝ)) continuous_charFun continuous_charFun fun q hq => ?_)
  rw [charFun_lineM, charFun_lineM, h q hq]

/-- Measures with the same line transforms at the phases of a countable set F agree on F × ℝ. -/
theorem agree_lines {m m' : Measure (Circ × ℝ)} [IsFiniteMeasure m] [IsFiniteMeasure m'] {F : Set Circ} (hF : F.Countable)
    (h : ∀ θ ∈ F, ∀ q : ℝ, q ≠ 0 → ML q m θ = ML q m' θ) {E : Set (Circ × ℝ)} (hE : MeasurableSet E) (hEF : E ⊆ F ×ˢ univ) :
    m E = m' E := by
  have hS : ∀ θ : Circ, MeasurableSet {p : Circ × ℝ | p.1 = θ} := fun θ => measurable_fst (measurableSet_singleton θ)
  have h1 : ∀ θ ∈ F, m (E ∩ {p | p.1 = θ}) = m' (E ∩ {p | p.1 = θ}) := by
    intro θ hθ
    have h2 : MeasurableSet {x : ℝ | (θ, x) ∈ E} := measurable_prodMk_left hE
    have h3 : ∀ m₁ : Measure (Circ × ℝ), lineM m₁ θ {x : ℝ | (θ, x) ∈ E} = m₁ (E ∩ {p | p.1 = θ}) := fun m₁ => by
      unfold lineM
      rw [Measure.map_apply measurable_snd h2, Measure.restrict_apply (measurable_snd h2)]
      congr 1
      ext ⟨a, x⟩
      constructor
      · rintro ⟨h4, h5⟩
        obtain rfl : a = θ := h5
        exact ⟨h4, rfl⟩
      · rintro ⟨h4, h5⟩
        obtain rfl : a = θ := h5
        exact ⟨h4, rfl⟩
    rw [← h3 m, ← h3 m', lineM_eq (h θ hθ)]
  have h4 : E = ⋃ θ ∈ F, E ∩ {p : Circ × ℝ | p.1 = θ} := by
    ext p
    simp only [mem_iUnion, mem_inter_iff, exists_prop]
    exact ⟨fun hp => ⟨p.1, (hEF hp).1, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
  have h5 : F.PairwiseDisjoint fun θ => E ∩ {p : Circ × ℝ | p.1 = θ} := fun θ _ θ' _ hne =>
    disjoint_left.2 fun p hp hp' => hne ((show p.1 = θ from hp.2).symm.trans hp'.2)
  rw [h4, measure_biUnion hF h5 fun θ _ => hE.inter (hS θ), measure_biUnion hF h5 fun θ _ => hE.inter (hS θ)]
  exact tsum_congr fun θ => h1 θ θ.2

/-- The phases of the vertices of all species. -/
def vtx (α : ℝ) : Set Circ :=
  (range fun s : ℕ × ℕ => ((angle α (.U s.1) s.2 : ℝ) : Circ)) ∪ range fun s : ℕ × ℕ => ((angle α (.V s.1) s.2 : ℝ) : Circ)

theorem vtx_countable (α : ℝ) : (vtx α).Countable := (countable_range _).union (countable_range _)

theorem mem_vtx (α : ℝ) (i : Species) (r : ℕ) : ((angle α i r : ℝ) : Circ) ∈ vtx α := by
  cases i with
  | U j => exact Or.inl ⟨(j, r), rfl⟩
  | V j => exact Or.inr ⟨(j, r), rfl⟩

theorem vtx_angle {α : ℝ} {θ : Circ} (h : θ ∈ vtx α) : ∃ i : Species, ∃ r : ℕ, θ = ((angle α i r : ℝ) : Circ) := by
  rcases h with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact ⟨.U s.1, s.2, rfl⟩
  · exact ⟨.V s.1, s.2, rfl⟩

theorem strJ_vtx (α : ℝ) (J : ℕ) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : strJ α J ρ τ (vtx α ×ˢ univ)ᶜ = 0 := by
  have hS : MeasurableSet (vtx α ×ˢ (univ : Set ℝ))ᶜ := ((vtx_countable α).measurableSet.prod MeasurableSet.univ).compl
  unfold strJ Plane.target strT
  rw [Measure.map_apply measurable_swap hS, Measure.sum_apply _ (measurable_swap hS), tsum_eq_zero_iff]
  intro i
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [Measure.map_apply (by fun_prop) (measurable_swap hS)]
  have e : (fun x : ℝ => (x, ((angle α i.1 r : ℝ) : Circ))) ⁻¹' (Prod.swap ⁻¹' (vtx α ×ˢ (univ : Set ℝ))ᶜ) = ∅ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_prod, mem_univ, and_true, mem_empty_iff_false, iff_false, not_not]
    exact mem_vtx α i.1 r
  rw [e, measure_empty]

/-- The string measure of a finite table has mass Σ_j u_j ∫ρ_j + v_J ∫ρ_-. -/
theorem targetJ_real (hJ : Complete α J) (C : Plane.Competitor α J T ρ τ) : (Plane.target α J ρ τ).real univ = nuS α J ρ τ := by
  have h1 := hJ.one_le
  obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by omega⟩
  have h3 := strT_univ (Dn_of_competitor hJ.isLen C) (pt := fun i r x => (x, ((angle α i.1 r : ℝ) : Circ))) (fun i r => by fun_prop)
  have h5 := (hasSum_spJ (J := t+1) h1 fun i : Species => (i.len α : ℝ) * ∫ x, spd ρ τ i x).tsum_eq
  have h6 := (hasSum_spc t (fun i => ((row α i).u:ℝ) * ∫ x, ρ i x) (fun i => ((row α i).v:ℝ) * ∫ x, τ x)).tsum_eq
  have h7 : ∑' i : Sp ((t+1:ℕ):ℕ∞), (i.1.len α : ℝ) * ∫ x, spd ρ τ i.1 x = nuS α ((t+1:ℕ):ℕ∞) ρ τ := by
    unfold nuS
    rw [h6]; exact h5
  change (strT volume _ _ _ univ).toReal = _
  rw [h3, h7, ENNReal.toReal_ofReal (C.nu_nonneg hJ.isLen)]

/-- **(1.6) at rational angles.**  Let α = p/s, 0 < α ≤ 1/2, with the finite table of J rows, and let (T,ρ) be a solution of the
density equation with holes H_j whose transforms are integrable.  Let μ be a finite measure on the cylinder x + iθ, θ ∈ ℝ/2πℤ, with
its two ends, invariant under complex conjugation and of mass at most ν' = Σ_j u_j ∫ρ_j + v_J ∫ρ_-.  Let its potential satisfy the
relations (5.3) for the lengths D_j of all rows, and (5.27) near the phase π - a.  Then μ is the measure of the strings, without mass
at the ends. -/
theorem strings_rational [IsFiniteMeasure μ] (hJ : Complete α J) (C : Plane.Competitor α J T ρ τ)
    (hr : Reg (J:ℕ∞) (Plane.holes (J:ℕ∞) T ρ τ)) (hD : ∀ r : ℕ, 1 ≤ r → r ≤ J → DRow α (Plane.holes (J:ℕ∞) T ρ τ) μ r)
    (hE : EdgeV α J T ρ τ μ) (hμ : μ.map reflCyl = μ) (hm : μ.real univ ≤ nuS α J ρ τ) :
    μ = (Plane.target α J ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl) := by
  haveI := targetJ_fin hJ C
  haveI := strJ_fin hJ C
  -- the lines
  have h1 : ∀ θ ∈ vtx α, ∀ q : ℝ, q ≠ 0 → ML q (mC μ) θ = ML q (strJ α J ρ τ) θ := by
    intro θ hθ q hq
    obtain ⟨i, r, rfl⟩ := vtx_angle hθ
    obtain ⟨k, hk | hk⟩ := angle_orbit hJ i r
    · have h2 := ML_orbit hJ C hD hμ hq k ((π - π*α : ℝ) : Circ)
      rw [ML_zero hJ C hr hD hE hq, ML_strJ_zero hJ C, ← AddCircle.coe_add, ← hk] at h2
      linear_combination h2
    · have h2 := ML_orbit hJ C hD hμ hq k ((π + (π * (row α J).c + π*α) : ℝ) : Circ)
      rw [ML_one hJ C hr hD hE hq, ML_strJ_one hJ C, ← AddCircle.coe_add, ← hk] at h2
      linear_combination h2
  set S : Set (Circ × ℝ) := vtx α ×ˢ univ with hSdef
  have hS : MeasurableSet S := (vtx_countable α).measurableSet.prod MeasurableSet.univ
  have h2 : strJ α J ρ τ ≤ mC μ := by
    refine Measure.le_intro fun E hE _ => ?_
    have h3 := measure_inter_add_sdiff (μ := strJ α J ρ τ) E hS
    have h4 : strJ α J ρ τ (E \ S) = 0 := measure_mono_null (fun p hp => hp.2) (strJ_vtx α J ρ τ)
    rw [h4, add_zero] at h3
    rw [← h3, ← agree_lines (vtx_countable α) h1 (hE.inter hS) inter_subset_right]
    exact measure_mono inter_subset_left
  have hν : (strJ α J ρ τ).real univ = nuS α J ρ τ := by
    unfold strJ
    rw [measureReal_def, Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ]
    exact targetJ_real hJ C
  have h3 : (strJ α J ρ τ).real univ ≤ (mC μ).real univ := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (h2 univ)
  have h4 := cyl_mass (μ := μ)
  have p1 := measureReal_nonneg (μ := μ) (s := {Sum.inr true})
  have p2 := measureReal_nonneg (μ := μ) (s := {Sum.inr false})
  have e1 : μ {Sum.inr true} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by linarith)
  have e2 : μ {Sum.inr false} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by linarith)
  have e3 : strJ α J ρ τ = mC μ := by
    refine Measure.eq_of_le_of_measure_univ_eq h2 ?_
    refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    linarith
  conv_lhs => rw [cyl_split μ, e1, e2, zero_smul, zero_smul, add_zero, add_zero, ← e3]
  unfold strJ
  rw [Measure.map_map measurable_inl measurable_swap]
  rfl

#print axioms ML_zero
#print axioms ML_one
#print axioms agree_lines
#print axioms strings_rational
end XXZ.AnnalsGibbs.TBA.Ang
end
