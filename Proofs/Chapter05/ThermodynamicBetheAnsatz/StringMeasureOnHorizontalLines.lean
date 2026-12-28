import AnnalsGibbs.ClaudeTBAFinS
import AnnalsGibbs.ClaudeTBALineS
import AnnalsGibbs.ClaudeTBAIrr
import AnnalsGibbs.ClaudeTBAArith

/-!
The string measure of a finite table on the lines Im w = const (13_matching.tex, "Determination of the line measures").
Its function S satisfies S(π+s-a) - S(π+s+a) = -gF(s) for 0 ≤ s ≤ π.  No string has a vertex at the phase π - a, and exactly one
species of the last row, + for σ = 1 and - for σ = -1, has a vertex at π + πc + a.  All vertices lie on the orbits of these two
phases under the rotation by 2a.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Species Raw

variable {α : ℝ} {J : ℕ} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

theorem coe_eq {x y : ℝ} (n : ℤ) (h : x = y + n * (2*π)) : ((x : ℝ) : Circ) = ((y : ℝ) : Circ) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub]
  exact (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨n, by rw [zsmul_eq_mul, h]; ring⟩

/-! ### Sums over the species of a finite table -/

theorem hasSum_spJ {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (hJ : 1 ≤ J) (f : Species → E) :
    HasSum (fun i : Sp (J:ℕ∞) => f i.1) ((∑ j ∈ Finset.range J, f (.U (j+1))) + f (.V J)) := by
  classical
  let s : Finset Species := ((Finset.range J).image fun j => Species.U (j+1)) ∪ {.V J}
  have hs : ∀ i : Species, i.mem (J:ℕ∞) ↔ i ∈ s := fun i => by
    simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
    cases i with
    | U j =>
      constructor
      · rintro ⟨h1, h2⟩
        have h2' : j ≤ J := by exact_mod_cast h2
        exact Or.inl ⟨j - 1, by omega, congrArg _ (by omega)⟩
      · rintro (⟨k, h1, h2⟩ | h)
        · have h3 : k + 1 = j := by injection h2
          exact ⟨by omega, by exact_mod_cast (show j ≤ J by omega)⟩
        · exact absurd h (by simp)
    | V j =>
      constructor
      · rintro ⟨h1, h2⟩
        have h2' : j = J := by exact_mod_cast h2
        exact Or.inr (by rw [h2'])
      · rintro (⟨k, h1, h2⟩ | h)
        · exact absurd h2 (by simp)
        · have h3 : j = J := by injection h
          exact ⟨by omega, by rw [h3]⟩
  have h1 := Finset.hasSum s f
  have h2 : ∑ i ∈ s, f i = (∑ j ∈ Finset.range J, f (.U (j+1))) + f (.V J) := by
    rw [Finset.sum_union (by simp), Finset.sum_image (fun a _ b _ h => by injection h with h; omega), Finset.sum_singleton]
  rw [← h2]
  exact (Equiv.subtypeEquivRight hs).hasSum_iff.2 h1

/-! ### The string measure of a finite table -/

/-- The string measure of (1.6) in the coordinates (θ,x), for a table of J rows. -/
def strJ (α : ℝ) (J : ℕ) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : Measure (Circ × ℝ) := (Plane.target α J ρ τ).map Prod.swap

theorem targetJ_fin (h : Complete α J) (C : Plane.Competitor α J T ρ τ) : IsFiniteMeasure (Plane.target α J ρ τ) :=
  strT_finite (Dn_of_competitor h.isLen C) fun i r => by fun_prop

theorem strJ_fin (h : Complete α J) (C : Plane.Competitor α J T ρ τ) : IsFiniteMeasure (strJ α J ρ τ) := by
  haveI := targetJ_fin h C
  unfold strJ
  infer_instance

/-- Integrals of f(θ) e^{iqx} with respect to the string measure. -/
theorem strJ_int (h : Complete α J) (C : Plane.Competitor α J T ρ τ) (q : ℝ) {f : Circ → ℂ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ θ, ‖f θ‖ ≤ B) : ∫ p, f p.1 * Complex.exp (q * p.2 * Complex.I) ∂(strJ α J ρ τ) =
      ∑ j ∈ Finset.range J, (∑ r ∈ Finset.Icc 1 ((Species.U (j+1)).len α), f ((angle α (.U (j+1)) r : ℝ) : Circ)) * ft (ρ (j+1)) q +
        (∑ r ∈ Finset.Icc 1 ((Species.V J).len α), f ((angle α (.V J) r : ℝ) : Circ)) * ft τ q := by
  have hm : Measurable fun p : Circ × ℝ => f p.1 * Complex.exp (q * p.2 * Complex.I) :=
    (hf.comp measurable_fst).mul (by fun_prop)
  obtain ⟨F, hF⟩ : ∃ F : ℝ × Circ → ℂ, F = fun y => f y.2 * Complex.exp (q * y.1 * Complex.I) := ⟨_, rfl⟩
  have hFm : Measurable F := by rw [hF]; exact (hf.comp measurable_snd).mul (by fun_prop)
  have hFB : ∀ y, ‖F y‖ ≤ B := fun y => by
    rw [hF]
    beta_reduce
    rw [norm_mul, show (q * y.1 * Complex.I : ℂ) = ((q * y.1 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
      mul_one]
    exact hB _
  have h1 := strT_hasSum (Dn_of_competitor h.isLen C) (pt := fun i r x => (x, ((angle α i.1 r : ℝ) : Circ))) (fun i r => by fun_prop)
    hFm hFB
  obtain ⟨G, hG⟩ : ∃ G : Species → ℂ, G = fun i => (∑ r ∈ Finset.Icc 1 (i.len α), f ((angle α i r : ℝ) : Circ)) * ft (spd ρ τ i) q := ⟨_, rfl⟩
  have h2 := hasSum_spJ h.one_le G
  have h3 : ∀ i : Species, ∑ r ∈ Finset.Icc 1 (i.len α), ∫ x, (spd ρ τ i x : ℂ) * F (x, ((angle α i r : ℝ) : Circ)) = G i := fun i => by
    rw [hG, hF]
    beta_reduce
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold ft
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce; ring
  simp only [h3] at h1
  have h4 := h1.unique h2
  have h5 : ∫ p, f p.1 * Complex.exp (q * p.2 * Complex.I) ∂(strJ α J ρ τ) = ∫ y, F y ∂(Plane.target α J ρ τ) := by
    have h6 := integral_map (μ := Plane.target α J ρ τ) measurable_swap.aemeasurable hm.aestronglyMeasurable
    unfold strJ
    rw [h6]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [hF]
    simp only [Prod.fst_swap, Prod.snd_swap]
  rw [h5]
  unfold Plane.target
  rw [h4, hG]
  rfl

/-! ### The telescoping sum of one species -/

theorem spec_edge (α : ℝ) (i : Species) : ∃ m : ℤ, 2 * (i.len α : ℝ) * (π*α) = 2 * π * (1 - i.sg α * i.wid α) - m * (2*π) := by
  obtain ⟨m, hm⟩ := i.phase_int (α := α)
  exact ⟨m, by unfold phase at hm; linear_combination -2 * hm⟩

theorem spec_tele (α : ℝ) (i : Species) (q s : ℝ) :
    ∑ r ∈ Finset.Icc 1 (i.len α), (EC q (((π + (s - π*α) : ℝ) : Circ) - ((angle α i r : ℝ) : Circ)) -
      EC q (((π + (s + π*α) : ℝ) : Circ) - ((angle α i r : ℝ) : Circ))) =
        EC q ((s + π * (i.sg α * i.wid α) : ℝ) : Circ) - EC q ((s - π * (i.sg α * i.wid α) : ℝ) : Circ) := by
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
  rw [Finset.sum_range_sub (fun r : ℕ => EC q ((s - (π * (i.sg α * i.wid α) + 2 * (r:ℝ) * (π*α)) : ℝ) : Circ))]
  obtain ⟨m, hm⟩ := spec_edge α i
  congr 2
  · exact coe_eq (m-1) (by push_cast; linear_combination -hm)
  · congr 1; push_cast; ring

/-- The difference for one species at an offset s ∈ [0,π]. -/
theorem EC_pair {q : ℝ} (hq : q ≠ 0) {A ς s : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ 1) (hς : ς = 1 ∨ ς = -1) (s0 : 0 ≤ s) (s1 : s ≤ π) :
    EC q ((s + π * (ς * A) : ℝ) : Circ) - EC q ((s - π * (ς * A) : ℝ) : Circ) =
      -2 * ς * (Real.sinh (q * (π - s)) * Real.sinh (q * (π * A)) / Real.sinh (π * q) +
        if s < π * A then Real.sinh (q * (s - π * A)) else 0) := by
  have hπ := Real.pi_pos
  have hs : Real.sinh (π * q) ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero hπ.ne' hq
  have hA0 := mul_nonneg hπ.le h0
  have hA1 : π * A ≤ π := by nlinarith
  have key : EC q ((s + π * A : ℝ) : Circ) - EC q ((s - π * A : ℝ) : Circ) =
      -2 * (Real.sinh (q * (π - s)) * Real.sinh (q * (π * A)) / Real.sinh (π * q) +
        if s < π * A then Real.sinh (q * (s - π * A)) else 0) := by
    rw [EC_coe (by linarith) (by linarith)]
    split_ifs with h
    · rw [show ((s - π * A : ℝ) : Circ) = -((π * A - s : ℝ) : Circ) by rw [← AddCircle.coe_neg]; congr 1; ring, EC_neg,
        EC_coe (by linarith) (by linarith)]
      rw [div_sub_div_same, div_add' _ _ _ hs, ← mul_div_assoc]
      congr 1
      rw [show q * (π - (s + π * A)) = π * q - q * s - q * (π * A) by ring, show q * (π - (π * A - s)) = π * q + q * s - q * (π * A) by ring,
        show q * (π - s) = π * q - q * s by ring, show q * (s - π * A) = q * s - q * (π * A) by ring]
      simp only [Real.cosh_sub, Real.cosh_add, Real.sinh_sub, Real.sinh_add]
      ring
    · rw [EC_coe (by linarith [not_lt.1 h]) (by linarith), add_zero, div_sub_div_same, ← mul_div_assoc]
      congr 1
      rw [show q * (π - (s + π * A)) = q * (π - s) - q * (π * A) by ring, show q * (π - (s - π * A)) = q * (π - s) + q * (π * A) by ring,
        Real.cosh_sub, Real.cosh_add]
      ring
  rcases hς with rfl | rfl
  · rw [one_mul, key, mul_one]
  · rw [show s + π * (-1 * A) = s - π * A by ring, show s - π * (-1 * A) = s + π * A by ring]
    linear_combination -key

/-- S(π+s-a) - S(π+s+a) for the strings, at every offset s. -/
theorem SS_strJ_sum (h : Complete α J) (C : Plane.Competitor α J T ρ τ) (q s : ℝ) :
    SS q (strJ α J ρ τ) ((π + (s - π*α) : ℝ) : Circ) - SS q (strJ α J ρ τ) ((π + (s + π*α) : ℝ) : Circ) =
      ∑ j ∈ Finset.range J, ((EC q ((s + π * ((row α (j+1)).σ * (row α (j+1)).A) : ℝ) : Circ) -
        EC q ((s - π * ((row α (j+1)).σ * (row α (j+1)).A) : ℝ) : Circ) : ℝ) : ℂ) * ft (ρ (j+1)) q +
      ((EC q ((s + π * (-(row α J).σ * (row α J).c) : ℝ) : Circ) - EC q ((s - π * (-(row α J).σ * (row α J).c) : ℝ) : Circ) : ℝ) : ℂ) *
        ft τ q := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ θ, ‖(EC q θ : ℂ)‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_range (EC_cont q)).isBounded.exists_norm_le
    exact ⟨B, fun θ => by rw [Complex.norm_real]; exact hB _ ⟨θ, rfl⟩⟩
  have hm : ∀ θ, Measurable fun θ' : Circ => (EC q (θ - θ') : ℂ) := fun θ =>
    (Complex.continuous_ofReal.comp ((EC_cont q).comp (continuous_const.sub continuous_id))).measurable
  unfold SS
  rw [strJ_int h C q (hm _) (fun θ => hB _), strJ_int h C q (hm _) (fun θ => hB _)]
  have t1 : ∀ i : Species,
      (∑ r ∈ Finset.Icc 1 (i.len α), (EC q (((π + (s - π*α) : ℝ) : Circ) - ((angle α i r : ℝ) : Circ)) : ℂ)) -
        ∑ r ∈ Finset.Icc 1 (i.len α), (EC q (((π + (s + π*α) : ℝ) : Circ) - ((angle α i r : ℝ) : Circ)) : ℂ) =
      ((EC q ((s + π * (i.sg α * i.wid α) : ℝ) : Circ) - EC q ((s - π * (i.sg α * i.wid α) : ℝ) : Circ) : ℝ) : ℂ) := fun i => by
    rw [← Finset.sum_sub_distrib, ← spec_tele]
    push_cast
    rfl
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← sub_mul, t1 (.V J)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) rfl
  rw [← sub_mul, t1 (.U (j+1))]
  rfl

/-- The difference is odd in s. -/
theorem SS_strJ_odd (h : Complete α J) (C : Plane.Competitor α J T ρ τ) (q s : ℝ) :
    SS q (strJ α J ρ τ) ((π + (-s - π*α) : ℝ) : Circ) - SS q (strJ α J ρ τ) ((π + (-s + π*α) : ℝ) : Circ) =
      -(SS q (strJ α J ρ τ) ((π + (s - π*α) : ℝ) : Circ) - SS q (strJ α J ρ τ) ((π + (s + π*α) : ℝ) : Circ)) := by
  rw [SS_strJ_sum h C, SS_strJ_sum h C]
  have e : ∀ A : ℝ, EC q ((-s + π * A : ℝ) : Circ) - EC q ((-s - π * A : ℝ) : Circ) =
      -(EC q ((s + π * A : ℝ) : Circ) - EC q ((s - π * A : ℝ) : Circ)) := fun A => by
    have e1 : ((-s + π * A : ℝ) : Circ) = -((s - π * A : ℝ) : Circ) := by rw [← AddCircle.coe_neg]; congr 1; ring
    have e2 : ((-s - π * A : ℝ) : Circ) = -((s + π * A : ℝ) : Circ) := by rw [← AddCircle.coe_neg]; congr 1; ring
    rw [e1, e2, EC_neg, EC_neg]; ring
  simp only [e]
  rw [neg_add, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_ <;> push_cast <;> ring

/-- S(π+s-a) - S(π+s+a) = -gF(s) for the strings. -/
theorem SS_strJ (h : Complete α J) (C : Plane.Competitor α J T ρ τ) {q : ℝ} (hq : q ≠ 0) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ π) :
    SS q (strJ α J ρ τ) ((π + (s - π*α) : ℝ) : Circ) - SS q (strJ α J ρ τ) ((π + (s + π*α) : ℝ) : Circ) =
      -gF α J T ρ τ q s := by
  have hπ := Real.pi_pos
  have hs : Real.sinh (π * q) ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero hπ.ne' hq
  have hs' : (Real.sinh (π * q) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hb : ∀ i : Species, i.mem (J:ℕ∞) → 0 ≤ i.wid α ∧ i.wid α ≤ 1 := fun i hi => by
    obtain ⟨b1, b2⟩ := wid_bounds h.isLen ⟨i, hi⟩
    exact ⟨b1.le, by linarith [h.pos]⟩
  rw [SS_strJ_sum h C]
  have t2 : ∀ j ∈ Finset.range J, ((EC q ((s + π * ((row α (j+1)).σ * (row α (j+1)).A) : ℝ) : Circ) -
        EC q ((s - π * ((row α (j+1)).σ * (row α (j+1)).A) : ℝ) : Circ) : ℝ) : ℂ) * ft (ρ (j+1)) q =
      -(2 * Real.sinh (q * (π - s)) / Real.sinh (π * q)) * ((((row α (j+1)).σ * Real.sinh (q * (π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) q) -
        2 * tailT α ρ q s j := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    obtain ⟨b1, b2⟩ : 0 ≤ (row α (j+1)).A ∧ (row α (j+1)).A ≤ 1 :=
      hb (.U (j+1)) ⟨by omega, by exact_mod_cast (show j + 1 ≤ J by omega)⟩
    rw [EC_pair hq b1 b2 (Plane.sg_cases α (j+1)) s0 s1]
    unfold tailT
    split_ifs <;> push_cast <;> field_simp <;> ring
  have t3 : ((EC q ((s + π * (-(row α J).σ * (row α J).c) : ℝ) : Circ) - EC q ((s - π * (-(row α J).σ * (row α J).c) : ℝ) : Circ) : ℝ) : ℂ) *
        ft τ q =
      (2 * Real.sinh (q * (π - s)) / Real.sinh (π * q)) * ((((row α J).σ * Real.sinh (q * (π * (row α J).A)) : ℝ) : ℂ) * ft τ q) +
        if s < π * (row α J).A then 2 * (((row α J).σ * Real.sinh (q * (s - π * (row α J).A)) : ℝ) : ℂ) * ft τ q else 0 := by
    obtain ⟨b1, b2⟩ : 0 ≤ (row α J).c ∧ (row α J).c ≤ 1 := hb (.V J) ⟨h.one_le, rfl⟩
    have b3 : -(row α J).σ = 1 ∨ -(row α J).σ = -1 := Species.sg_cases (α := α) (.V J)
    rw [EC_pair hq b1 b2 b3 s0 s1, h.c_eq]
    split_ifs <;> push_cast <;> field_simp <;> ring
  rw [Finset.sum_congr rfl t2, t3, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := C.first_row_fin h q
  unfold gF
  rw [mul_comm q π] at h1
  set S1 := ∑ j ∈ Finset.range J, (((row α (j+1)).σ * Real.sinh (q * (π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) q with hS1
  set X := XD α q (Fh J T ρ τ q) 1 with hX
  have h2 : X = (2 * S1 - 2 * (((row α J).σ * Real.sinh (q * (π * (row α J).A)) : ℝ) : ℂ) * ft τ q) / Real.sinh (π * q) := by
    rw [eq_div_iff hs', ← h1]; ring
  rw [h2]
  field_simp
  ring

/-! ### The two exceptional lines -/

theorem coe_iff {x y : ℝ} : ((x : ℝ) : Circ) = ((y : ℝ) : Circ) ↔ ∃ n : ℤ, x = y + n * (2*π) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [zsmul_eq_mul] at hn
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [zsmul_eq_mul, hn]; ring⟩

/-- No string has a vertex at the phase π - a: the next edge would lie at π. -/
theorem no_vertex (h : Complete α J) {i : Species} (hi : i.mem (J:ℕ∞)) {r : ℕ} (hr : r ∈ Finset.Icc 1 (i.len α)) :
    ((angle α i r : ℝ) : Circ) ≠ ((π - π*α : ℝ) : Circ) := by
  have hπ := Real.pi_pos
  rw [Finset.mem_Icc] at hr
  have hd := Species.data h.isLen i (Species.idx_mem hi)
  have ht := hd.tiedArc 0
  rw [Int.cast_zero, mul_zero, add_zero] at ht
  have h0 : dpi (-(π * (1 - i.sg α * i.wid α))) = π * i.wid α := by
    rw [dpi_neg, dpi_tie hd.wid_pos.le hd.wid_lt.le i.sg_cases]
  intro he
  obtain ⟨n, hn⟩ := coe_iff.1 he
  have h1 : dpi (-(π * (1 - i.sg α * i.wid α)) + 2 * r * (π*α)) = 0 := by
    have h2 : -(π * (1 - i.sg α * i.wid α)) + 2 * r * (π*α) = π * 1 + 2 * π * n := by
      unfold angle at hn; linear_combination hn
    rw [h2, dpi_eq (by norm_num)]
    norm_num
  have h3 : π * i.wid α ≤ 0 := by
    rcases hr.2.lt_or_eq with h4 | h4
    · have := ht.inside r (by omega) h4
      rw [h0, h1] at this
      exact this.le
    · have := ht.tied
      rw [← h4, h1, h0] at this
      exact this.ge
  exact absurd h3 (not_le.2 (mul_pos hπ hd.wid_pos))

/-- A vertex at the phase π + πc + a is the first one of a string of the last row with σ_i = 1. -/
theorem one_vertex (h : Complete α J) {i : Species} (hi : i.mem (J:ℕ∞)) {r : ℕ} (hr : r ∈ Finset.Icc 1 (i.len α)) :
    ((angle α i r : ℝ) : Circ) = ((π + (π * (row α J).c + π*α) : ℝ) : Circ) ↔ r = 1 ∧ i.sg α = 1 ∧ i.wid α = (row α J).c := by
  have hπ := Real.pi_pos
  rw [Finset.mem_Icc] at hr
  have hL := h.isLen
  have hd := Species.data hL i (Species.idx_mem hi)
  have ht := hd.tiedArc 0
  rw [Int.cast_zero, mul_zero, add_zero] at ht
  have h0 : dpi (-(π * (1 - i.sg α * i.wid α))) = π * i.wid α := by
    rw [dpi_neg, dpi_tie hd.wid_pos.le hd.wid_lt.le i.sg_cases]
  have hc := hL.c_pos h.one_le le_rfl
  have hA1 := hL.A_lt h.one_le le_rfl
  have hc1 : (row α J).c < 1 := by rw [h.c_eq]; exact hA1
  have hw : (row α J).c ≤ i.wid α := by
    cases i with
    | U j =>
      have h2 : j ≤ J := by exact_mod_cast hi.2
      change _ ≤ (row α j).A
      rw [h.c_eq]
      rcases h2.eq_or_lt with h3 | h3
      · rw [h3]
      · exact (hL.A_strict hi.1 h3 le_rfl).le
    | V j =>
      have h2 : j = J := by exact_mod_cast hi.2
      change _ ≤ (row α j).c
      rw [h2]
  constructor
  · intro he
    obtain ⟨n, hn⟩ := coe_iff.1 he
    have h2 : -(π * (1 - i.sg α * i.wid α)) + 2 * ((r-1:ℕ):ℝ) * (π*α) = π * -(1 - (row α J).c) + 2 * π * ((n+1:ℤ):ℝ) := by
      rw [Nat.cast_sub hr.1]
      unfold angle at hn
      push_cast
      linear_combination hn
    have h1 : dpi (-(π * (1 - i.sg α * i.wid α)) + 2 * ((r-1:ℕ):ℝ) * (π*α)) = π * (row α J).c := by
      rw [h2, dpi_eq (by rw [abs_neg, abs_of_pos (by linarith)]; linarith), abs_neg, abs_of_pos (by linarith)]
      ring
    have h3 : r = 1 := by
      by_contra h4
      have := ht.inside (r-1) (by omega) (by omega)
      rw [h0, h1] at this
      exact absurd (mul_le_mul_of_nonneg_left hw hπ.le) (not_le.2 this)
    subst h3
    refine ⟨rfl, ?_⟩
    rw [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero, h0] at h1
    have h5 : i.wid α = (row α J).c := mul_left_cancel₀ hπ.ne' h1
    refine ⟨?_, h5⟩
    rcases i.sg_cases (α := α) with h6 | h6
    · exact h6
    · exfalso
      rw [Nat.sub_self, Nat.cast_zero, h5, h6] at h2
      have h7 : ((n:ℤ):ℝ) = -(1:ℝ) - (row α J).c := by
        have h8 : (2 * π) * ((n:ℤ):ℝ) = (2 * π) * (-(1:ℝ) - (row α J).c) := by push_cast at h2; linear_combination -h2
        exact mul_left_cancel₀ (by positivity) h8
      have h9 : ((-2:ℤ):ℝ) < ((n:ℤ):ℝ) := by rw [h7]; push_cast; linarith
      have h10 : ((n:ℤ):ℝ) < ((-1:ℤ):ℝ) := by rw [h7]; push_cast; linarith
      have h11 : -2 < n := by exact_mod_cast h9
      have h12 : n < -1 := by exact_mod_cast h10
      omega
  · rintro ⟨rfl, h1, h2⟩
    refine coe_iff.2 ⟨-1, ?_⟩
    unfold angle
    rw [h1, h2]
    push_cast; ring

/-! ### The orbits -/

/-- Every multiple of π/s lies on the orbit of -p or of 1 + p under the translations by 2p and 2s. -/
theorem grid {p s : ℤ} (h : IsCoprime p s) (n : ℤ) : ∃ k l : ℤ, n = -p + 2*k*p + 2*s*l ∨ n = 1 + p + 2*k*p + 2*s*l := by
  obtain ⟨x, y, hxy⟩ := h
  rcases Int.even_or_odd' (n + p) with ⟨t, ht | ht⟩
  · exact ⟨t * x, t * y, Or.inl (by linear_combination ht - 2 * t * hxy)⟩
  · exact ⟨(t - p) * x, (t - p) * y, Or.inr (by linear_combination ht - 2 * (t - p) * hxy)⟩

/-- The vertices of all strings lie on the orbits of π - a and π + πc + a under the rotation by 2a. -/
theorem angle_orbit (h : Complete α J) (i : Species) (r : ℕ) : ∃ k : ℤ,
    ((angle α i r : ℝ) : Circ) = ((π - π*α + k * (2 * (π*α)) : ℝ) : Circ) ∨
      ((angle α i r : ℝ) : Circ) = ((π + (π * (row α J).c + π*α) + k * (2 * (π*α)) : ℝ) : Circ) := by
  have hπ := Real.pi_pos
  obtain ⟨hc, p, hp, hcop, -⟩ := h.rational
  obtain ⟨m, hm⟩ := i.phase_int (α := α)
  set s := (row α J).u + (row α J).v with hs
  have hs1 : 1 ≤ s := by have := (h.inv J le_rfl).v_pos; omega
  have hs0 : (s:ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  obtain ⟨k, l, hkl⟩ := grid hcop (-(m * s) + (2*r - 1 - i.len α) * p - s)
  have e : angle α i r = π + π * ((-(m * s) + (2*r - 1 - i.len α) * p - s : ℤ) : ℝ) / s := by
    have h1 : π * (1 - i.sg α * i.wid α) = m * π + i.len α * (π*α) := by rw [← hm]; unfold phase; ring
    unfold angle
    rw [h1, hp]
    push_cast
    field_simp
    ring
  refine ⟨k, hkl.imp (fun h1 => ?_) fun h1 => ?_⟩
  · refine coe_iff.2 ⟨l, ?_⟩
    rw [e, h1, hp]
    push_cast
    field_simp
    ring
  · refine coe_iff.2 ⟨l, ?_⟩
    rw [e, h1, hc, hp]
    push_cast
    field_simp
    ring

/-! ### The strings on one line -/

theorem ML_eq (q : ℝ) (m : Measure (Circ × ℝ)) (θ : Circ) [DecidablePred fun θ' : Circ => θ' = θ] :
    ML q m θ = ∫ p, (if p.1 = θ then (1:ℂ) else 0) * Complex.exp (q * p.2 * Complex.I) ∂m := by
  unfold ML
  have hS : MeasurableSet {p : Circ × ℝ | p.1 = θ} := measurable_fst (measurableSet_singleton θ)
  rw [← integral_indicator hS]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hp : p.1 = θ
  · rw [indicator_of_mem (show p ∈ {p : Circ × ℝ | p.1 = θ} from hp)]
    beta_reduce
    rw [ite_eq_left hp, one_mul]
  · rw [indicator_of_notMem (show p ∉ {p : Circ × ℝ | p.1 = θ} from hp)]
    beta_reduce
    rw [ite_eq_right hp, zero_mul]

/-- The restriction to the phase θ in terms of the number of vertices of every species at θ. -/
theorem ML_strJ (h : Complete α J) (C : Plane.Competitor α J T ρ τ) (q : ℝ) (θ : Circ) [DecidablePred fun θ' : Circ => θ' = θ] :
    ML q (strJ α J ρ τ) θ =
      ∑ j ∈ Finset.range J, (∑ r ∈ Finset.Icc 1 ((Species.U (j+1)).len α), if ((angle α (.U (j+1)) r : ℝ) : Circ) = θ then (1:ℂ) else 0) *
        ft (ρ (j+1)) q + (∑ r ∈ Finset.Icc 1 ((Species.V J).len α), if ((angle α (.V J) r : ℝ) : Circ) = θ then (1:ℂ) else 0) * ft τ q := by
  rw [ML_eq]
  exact strJ_int h C q (f := fun θ' => if θ' = θ then (1:ℂ) else 0)
    (Measurable.ite (measurableSet_singleton θ) measurable_const measurable_const) (B := 1) fun θ' => by split_ifs <;> simp

/-- The strings have no mass on the line at the phase π - a. -/
theorem ML_strJ_zero (h : Complete α J) (C : Plane.Competitor α J T ρ τ) (q : ℝ) :
    ML q (strJ α J ρ τ) ((π - π*α : ℝ) : Circ) = 0 := by
  classical
  rw [ML_strJ h C]
  have h0 : ∀ i : Species, i.mem (J:ℕ∞) → (∑ r ∈ Finset.Icc 1 (i.len α), if ((angle α i r : ℝ) : Circ) = ((π - π*α : ℝ) : Circ) then
      (1:ℂ) else 0) = 0 := fun i hi => Finset.sum_eq_zero fun r hr => ite_eq_right (no_vertex h hi hr)
  rw [h0 (.V J) ⟨h.one_le, rfl⟩, zero_mul, add_zero]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [h0 (.U (j+1)) ⟨by omega, by exact_mod_cast (show j + 1 ≤ J by omega)⟩, zero_mul]

/-- On the line at the phase π + πc + a the strings have the density ρ_+ if σ = 1 and ρ_- if σ = -1. -/
theorem ML_strJ_one (h : Complete α J) (C : Plane.Competitor α J T ρ τ) (q : ℝ) :
    ML q (strJ α J ρ τ) ((π + (π * (row α J).c + π*α) : ℝ) : Circ) = if (row α J).σ = 1 then ft (ρ J) q else ft τ q := by
  classical
  have hL := h.isLen
  rw [ML_strJ h C]
  have h0 : ∀ i : Species, i.mem (J:ℕ∞) → (∑ r ∈ Finset.Icc 1 (i.len α),
      if ((angle α i r : ℝ) : Circ) = ((π + (π * (row α J).c + π*α) : ℝ) : Circ) then (1:ℂ) else 0) =
        if i.sg α = 1 ∧ i.wid α = (row α J).c then 1 else 0 := fun i hi => by
    have hd := Species.data hL i (Species.idx_mem hi)
    by_cases hc : i.sg α = 1 ∧ i.wid α = (row α J).c
    · rw [ite_eq_left hc, Finset.sum_eq_single 1]
      · rw [ite_eq_left ((one_vertex h hi (Finset.mem_Icc.2 ⟨le_rfl, hd.len_pos⟩)).2 ⟨rfl, hc⟩)]
      · intro r hr h1
        exact ite_eq_right fun h2 => h1 ((one_vertex h hi hr).1 h2).1
      · intro h1; exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hd.len_pos⟩) h1
    · rw [ite_eq_right hc]
      exact Finset.sum_eq_zero fun r hr => ite_eq_right fun h2 => hc ((one_vertex h hi hr).1 h2).2
  have h1 : ∑ j ∈ Finset.range J, (∑ r ∈ Finset.Icc 1 ((Species.U (j+1)).len α),
      if ((angle α (.U (j+1)) r : ℝ) : Circ) = ((π + (π * (row α J).c + π*α) : ℝ) : Circ) then (1:ℂ) else 0) * ft (ρ (j+1)) q =
        if (row α J).σ = 1 then ft (ρ J) q else 0 := by
    have hJ := h.one_le
    rw [Finset.sum_eq_single (J-1)]
    · rw [show J - 1 + 1 = J by omega, h0 (.U J) ⟨hJ, le_rfl⟩]
      change (if (row α J).σ = 1 ∧ (row α J).A = (row α J).c then (1:ℂ) else 0) * _ = _
      by_cases hs : (row α J).σ = 1
      · rw [ite_eq_left hs, ite_eq_left ⟨hs, h.c_eq.symm⟩, one_mul]
      · rw [ite_eq_right hs, ite_eq_right fun h2 => hs h2.1, zero_mul]
    · intro j hj hj2
      have hj' := Finset.mem_range.1 hj
      rw [h0 (.U (j+1)) ⟨by omega, by exact_mod_cast (show j + 1 ≤ J by omega)⟩]
      change (if (row α (j+1)).σ = 1 ∧ (row α (j+1)).A = (row α J).c then (1:ℂ) else 0) * _ = _
      rw [ite_eq_right, zero_mul]
      rintro ⟨-, h2⟩
      rw [h.c_eq] at h2
      exact absurd h2 (hL.A_strict (by omega) (show j + 1 < J by omega) le_rfl).ne'
    · intro hj; exact absurd (Finset.mem_range.2 (by omega)) hj
  rw [h1, h0 (.V J) ⟨h.one_le, rfl⟩]
  change _ + (if -(row α J).σ = 1 ∧ (row α J).c = (row α J).c then (1:ℂ) else 0) * _ = _
  rcases sg_cases α J with hs | hs
  · have h2 : ¬ (-(row α J).σ = 1 ∧ (row α J).c = (row α J).c) := fun h3 => by rw [hs] at h3; norm_num at h3
    rw [ite_eq_right h2, ite_eq_left hs, ite_eq_left hs, zero_mul, add_zero]
  · have h2 : -(row α J).σ = 1 ∧ (row α J).c = (row α J).c := ⟨by rw [hs]; norm_num, rfl⟩
    have h3 : ¬ (row α J).σ = 1 := by rw [hs]; norm_num
    rw [ite_eq_left h2, ite_eq_right h3, ite_eq_right h3, one_mul, zero_add]

#print axioms SS_strJ
#print axioms angle_orbit
#print axioms ML_strJ_zero
#print axioms ML_strJ_one
end XXZ.AnnalsGibbs.TBA.Ang
end
