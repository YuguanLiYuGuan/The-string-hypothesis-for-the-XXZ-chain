import AnnalsGibbs.ClaudeTBATiePV

/-!
The lines of the string measure for 0 < α ≤ 1/2 (13_matching.tex:69-87).

A string of type i, with the length u_i and the exit height t_i = π(1 - σ_i A_i), has its vertices at -t_i + (2r-1)a,
r = 1, …, u_i, a = πα.  Its edges have the heights -t_i + 2ra, r = 0, …, u_i, the last one is t_i modulo 2π.  Hence a string
contributes equally to the vertices on both sides of any of its interior edges, and only the entrance and the exit contribute to
the difference of the lines at ϑ - a and ϑ + a (`vnum_step`, `str_step`).

* `lineM_strings`: the restriction of the string measure to the height θ is Σ_i #{r : θ_{i,r} = θ} ρ_i dx.
* `str_step`: μ_{ϑ-a} + Σ_{-t_i=ϑ} ρ_i dx = μ_{ϑ+a} + Σ_{t_i=ϑ} ρ_i dx at every height ϑ.
* `exitM_row`, `exitM_last`: at the exit of a type with a successor the last sum is ρ_j dx and the other one is zero; at the exit
  of the terminal pair they are ρ₊ dx and ρ₋ dx.
* `str_pi`: no string has a vertex at π ± a.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg Species Raw

variable {α : ℝ} {Λ : ℕ∞} {J : ℕ} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

/-! ### The vertices of one string -/

/-- The exit height t_i = π(1 - σ_i A_i) of the strings of type i.  The entrance height is -t_i. -/
def exitH (α : ℝ) (i : Species) : ℝ := π * (1 - i.sg α * i.wid α)

open Classical in
/-- The number of vertices of a string of type i at the phase θ. -/
def vnum (α : ℝ) (i : Species) (θ : Circ) : ℕ := {r ∈ Finset.Icc 1 (i.len α) | ((angle α i r : ℝ) : Circ) = θ}.card

open Classical in
theorem count_shift (P : ℕ → Prop) (n : ℕ) : {r ∈ Finset.Icc 1 n | P r}.card + (if P 0 then 1 else 0) =
    {r ∈ Finset.Icc 1 n | P (r-1)}.card + if P n then 1 else 0 := by
  simp only [Finset.card_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
    linarith

open Classical in
/-- Only the entrance and the exit contribute to the difference of the numbers of vertices at ϑ - a and ϑ + a. -/
theorem vnum_step (α : ℝ) (i : Species) (ϑ : Circ) :
    vnum α i (ϑ - ((π*α : ℝ) : Circ)) + (if ((-exitH α i : ℝ) : Circ) = ϑ then 1 else 0) =
      vnum α i (ϑ + ((π*α : ℝ) : Circ)) + if ((exitH α i : ℝ) : Circ) = ϑ then 1 else 0 := by
  have h := count_shift (fun r : ℕ => ((-exitH α i + 2 * r * (π*α) : ℝ) : Circ) = ϑ) (i.len α)
  have e0 : ((-exitH α i + 2 * ((0:ℕ):ℝ) * (π*α) : ℝ) : Circ) = ((-exitH α i : ℝ) : Circ) := by
    congr 1; push_cast; ring
  have e1 : ((-exitH α i + 2 * ((i.len α : ℕ):ℝ) * (π*α) : ℝ) : Circ) = ((exitH α i : ℝ) : Circ) := by
    obtain ⟨m, hm⟩ := spec_edge α i
    exact coe_eq (-m) (by unfold exitH; push_cast; linear_combination hm)
  have e2 : vnum α i (ϑ - ((π*α : ℝ) : Circ)) =
      {r ∈ Finset.Icc 1 (i.len α) | ((-exitH α i + 2 * ((r:ℕ):ℝ) * (π*α) : ℝ) : Circ) = ϑ}.card := by
    unfold vnum
    refine congrArg _ (Finset.filter_congr fun r _ => ?_)
    rw [eq_sub_iff_add_eq, ← AddCircle.coe_add,
      show angle α i r + π*α = -exitH α i + 2 * r * (π*α) by unfold angle exitH; ring]
  have e3 : vnum α i (ϑ + ((π*α : ℝ) : Circ)) =
      {r ∈ Finset.Icc 1 (i.len α) | ((-exitH α i + 2 * ((r-1:ℕ):ℝ) * (π*α) : ℝ) : Circ) = ϑ}.card := by
    unfold vnum
    refine congrArg _ (Finset.filter_congr fun r hr => ?_)
    rw [← sub_eq_iff_eq_add, ← AddCircle.coe_sub, Nat.cast_sub (Finset.mem_Icc.1 hr).1,
      show angle α i r - π*α = -exitH α i + 2 * ((r:ℝ) - ((1:ℕ):ℝ)) * (π*α) by unfold angle exitH; push_cast; ring]
  simp only [e0, e1] at h
  rw [e2, e3]
  convert h

/-! ### The heights of the entrances and exits -/

theorem exitH_eq {i i' : Species} (hi : Data α i) (hi' : Data α i') {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (h : ((exitH α i : ℝ) : Circ) = ((ς * exitH α i' : ℝ) : Circ)) : i.sg α * i.wid α = ς * (i'.sg α * i'.wid α) := by
  have hπ := Real.pi_pos
  obtain ⟨n, hn⟩ := coe_iff.1 h
  unfold exitH at hn
  have a1 := hi.wid_pos
  have a2 := hi.wid_lt
  have b1 := hi'.wid_pos
  have b2 := hi'.wid_lt
  have h1 : |i.sg α * i.wid α| < 1 := by
    rcases i.sg_cases (α := α) with h | h <;> rw [h, abs_lt] <;> constructor <;> linarith
  have h2 : |i'.sg α * i'.wid α| < 1 := by
    rcases i'.sg_cases (α := α) with h | h <;> rw [h, abs_lt] <;> constructor <;> linarith
  rw [abs_lt] at h1 h2
  rcases hς with rfl | rfl
  · have h3 : i.sg α * i.wid α - i'.sg α * i'.wid α = -2 * n := by
      have : π * (i.sg α * i.wid α - i'.sg α * i'.wid α) = π * (-2 * n) := by linear_combination -hn
      exact mul_left_cancel₀ hπ.ne' this
    have h4 : (-1:ℝ) < n := by linarith [h1.1, h1.2, h2.1, h2.2]
    have h5 : (n:ℝ) < 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
    have h6 : n = 0 := by
      have h7 : (-1:ℤ) < n := by exact_mod_cast h4
      have h8 : n < (1:ℤ) := by exact_mod_cast h5
      omega
    rw [h6, Int.cast_zero, mul_zero] at h3
    linarith
  · have h3 : 2 - i.sg α * i.wid α - i'.sg α * i'.wid α = 2 * n := by
      have : π * (2 - i.sg α * i.wid α - i'.sg α * i'.wid α) = π * (2 * n) := by linear_combination hn
      exact mul_left_cancel₀ hπ.ne' this
    have h4 : (0:ℝ) < n := by linarith [h1.1, h1.2, h2.1, h2.2]
    have h5 : (n:ℝ) < 2 := by linarith [h1.1, h1.2, h2.1, h2.2]
    have h6 : n = 1 := by
      have h7 : (0:ℤ) < n := by exact_mod_cast h4
      have h8 : n < (2:ℤ) := by exact_mod_cast h5
      omega
    rw [h6, Int.cast_one] at h3
    linarith

/-- Equal products σ_i A_i up to a sign have equal A_i. -/
theorem wid_eq {i i' : Species} (hi : Data α i) (hi' : Data α i') {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (h : i.sg α * i.wid α = ς * (i'.sg α * i'.wid α)) : i.wid α = i'.wid α ∧ i.sg α = ς * i'.sg α := by
  have a1 := hi.wid_pos
  have b1 := hi'.wid_pos
  rcases hς with rfl | rfl <;> rcases i.sg_cases (α := α) with h1 | h1 <;> rcases i'.sg_cases (α := α) with h2 | h2 <;>
    rw [h1, h2] at h ⊢ <;> constructor <;> linarith

/-- The width c_J of the last species is A_J. -/
theorem last_wid (hL : IsLen α Λ) {j : ℕ} (hj : (Species.V j).mem Λ) : (row α j).c = (row α j).A := by
  have h1 : (row α j).d = 0 := (hL.last j hj.2.symm).2
  unfold Step.d at h1
  linarith

/-- Two species of a table with the same width belong to the same row. -/
theorem idx_eq (hL : IsLen α Λ) {i i' : Species} (hi : i.mem Λ) (hi' : i'.mem Λ) (h : i.wid α = i'.wid α) : i.idx = i'.idx := by
  have hw : ∀ i : Species, i.mem Λ → i.wid α = (row α i.idx).A := fun i hi => by
    cases i with
    | U j => rfl
    | V j => exact last_wid hL hi
  rw [hw i hi, hw i' hi'] at h
  have h1 := Species.idx_mem hi
  have h2 := Species.idx_mem hi'
  rcases lt_trichotomy i.idx i'.idx with h3 | h3 | h3
  · exact absurd h (hL.A_strict h1.1 h3 h2.2).ne'
  · exact h3
  · exact absurd h (hL.A_strict h2.1 h3 h1.2).ne

/-- Different types have different exit heights. -/
theorem exit_inj (hL : IsLen α Λ) {i i' : Species} (hi : i.mem Λ) (hi' : i'.mem Λ)
    (h : ((exitH α i : ℝ) : Circ) = ((exitH α i' : ℝ) : Circ)) : i = i' := by
  have d := Species.data hL i (Species.idx_mem hi)
  have d' := Species.data hL i' (Species.idx_mem hi')
  have h1 := exitH_eq d d' (Or.inl rfl) (by rw [one_mul]; exact h)
  obtain ⟨h2, h3⟩ := wid_eq d d' (Or.inl rfl) h1
  have h4 := idx_eq hL hi hi' h2
  cases i with
  | U j =>
    cases i' with
    | U k => exact congrArg _ h4
    | V k =>
      obtain rfl : j = k := h4
      exfalso
      change (row α j).σ = 1 * -(row α j).σ at h3
      rcases Plane.sg_cases α j with h5 | h5 <;> rw [h5] at h3 <;> norm_num at h3
  | V j =>
    cases i' with
    | V k => exact congrArg _ h4
    | U k =>
      obtain rfl : j = k := h4
      exfalso
      change -(row α j).σ = 1 * (row α j).σ at h3
      rcases Plane.sg_cases α j with h5 | h5 <;> rw [h5] at h3 <;> norm_num at h3

/-- An exit height is an entrance height only for the two types of the terminal row. -/
theorem exit_entrance (hL : IsLen α Λ) {i i' : Species} (hi : i.mem Λ) (hi' : i'.mem Λ)
    (h : ((exitH α i : ℝ) : Circ) = ((-exitH α i' : ℝ) : Circ)) :
    ∃ j : ℕ, (j:ℕ∞) = Λ ∧ ((i = .U j ∧ i' = .V j) ∨ (i = .V j ∧ i' = .U j)) := by
  have d := Species.data hL i (Species.idx_mem hi)
  have d' := Species.data hL i' (Species.idx_mem hi')
  have h1 := exitH_eq d d' (Or.inr rfl) (by rw [neg_one_mul]; exact h)
  obtain ⟨h2, h3⟩ := wid_eq d d' (Or.inr rfl) h1
  have h4 := idx_eq hL hi hi' h2
  cases i with
  | U j =>
    cases i' with
    | U k =>
      obtain rfl : j = k := h4
      exfalso
      change (row α j).σ = -1 * (row α j).σ at h3
      rcases Plane.sg_cases α j with h5 | h5 <;> rw [h5] at h3 <;> norm_num at h3
    | V k =>
      obtain rfl : j = k := h4
      exact ⟨j, hi'.2, Or.inl ⟨rfl, rfl⟩⟩
  | V j =>
    cases i' with
    | V k =>
      obtain rfl : j = k := h4
      exfalso
      change -(row α j).σ = -1 * -(row α j).σ at h3
      rcases Plane.sg_cases α j with h5 | h5 <;> rw [h5] at h3 <;> norm_num at h3
    | U k =>
      obtain rfl : j = k := h4
      exact ⟨j, hi.2, Or.inr ⟨rfl, rfl⟩⟩

/-- The exit height is neither 0 nor π. -/
theorem exit_ne (hL : IsLen α Λ) {i : Species} (hi : i.mem Λ) :
    ((exitH α i : ℝ) : Circ) ≠ 0 ∧ ((exitH α i : ℝ) : Circ) ≠ ((π : ℝ) : Circ) := by
  have hπ := Real.pi_pos
  have d := Species.data hL i (Species.idx_mem hi)
  have a1 := d.wid_pos
  have a2 := d.wid_lt
  constructor
  · intro h
    rw [show (0:Circ) = ((0:ℝ) : Circ) from rfl] at h
    obtain ⟨n, hn⟩ := coe_iff.1 h
    unfold exitH at hn
    have h3 : 1 - i.sg α * i.wid α = 2 * n := by
      have : π * (1 - i.sg α * i.wid α) = π * (2 * n) := by linear_combination hn
      exact mul_left_cancel₀ hπ.ne' this
    have h4 : (0:ℝ) < n ∧ (n:ℝ) < 1 := by
      rcases i.sg_cases (α := α) with h | h <;> rw [h] at h3 <;> constructor <;> linarith
    have h7 : (0:ℤ) < n := by exact_mod_cast h4.1
    have h8 : n < (1:ℤ) := by exact_mod_cast h4.2
    omega
  · intro h
    obtain ⟨n, hn⟩ := coe_iff.1 h
    unfold exitH at hn
    have h3 : - (i.sg α * i.wid α) = 2 * n := by
      have : π * (- (i.sg α * i.wid α)) = π * (2 * n) := by linear_combination hn
      exact mul_left_cancel₀ hπ.ne' this
    have h4 : (-1:ℝ) < n ∧ (n:ℝ) < 1 ∧ (n:ℝ) ≠ 0 := by
      rcases i.sg_cases (α := α) with h | h <;> rw [h] at h3 <;> refine ⟨by linarith, by linarith, fun h9 => ?_⟩ <;>
        rw [h9] at h3 <;> linarith
    have h7 : (-1:ℤ) < n := by exact_mod_cast h4.1
    have h8 : n < (1:ℤ) := by exact_mod_cast h4.2.1
    have h9 : n ≠ 0 := by exact_mod_cast h4.2.2
    omega

/-! ### The lines of the string measure -/

/-- The restriction of the string measure to the height θ is Σ_i #{r : θ_{i,r} = θ} ρ_i dx, the sum over the types i of the
table (13_matching.tex:70-72). -/
theorem lineM_strings (α : ℝ) (Λ : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (θ : Circ) :
    lineM ((Plane.target α Λ ρ τ).map Prod.swap) θ =
      Measure.sum fun i : Sp Λ => (vnum α i.1 θ : ℝ≥0∞) • Plane.dens (spd ρ τ i.1) := by
  classical
  refine Measure.ext fun s hs => ?_
  have hS : MeasurableSet {p : Circ × ℝ | p.1 = θ} := measurable_fst (measurableSet_singleton θ)
  have hE : MeasurableSet (Prod.snd ⁻¹' s ∩ {p : Circ × ℝ | p.1 = θ}) := (measurable_snd hs).inter hS
  unfold lineM
  rw [Measure.map_apply measurable_snd hs, Measure.restrict_apply (measurable_snd hs), Measure.map_apply measurable_swap hE]
  unfold Plane.target strT
  rw [Measure.sum_apply _ (measurable_swap hE), Measure.sum_apply _ hs]
  refine tsum_congr fun i => ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  have h1 : ∀ r ∈ Finset.Icc 1 (i.1.len α), ((volume.withDensity fun x => ENNReal.ofReal (spd ρ τ i.1 x)).map
      fun x : ℝ => (x, ((angle α i.1 r : ℝ) : Circ))) (Prod.swap ⁻¹' (Prod.snd ⁻¹' s ∩ {p : Circ × ℝ | p.1 = θ})) =
      if ((angle α i.1 r : ℝ) : Circ) = θ then Plane.dens (spd ρ τ i.1) s else 0 := by
    intro r _
    rw [Measure.map_apply (by fun_prop) (measurable_swap hE)]
    split_ifs with h
    · have e : (fun x : ℝ => (x, ((angle α i.1 r : ℝ) : Circ))) ⁻¹'
          (Prod.swap ⁻¹' (Prod.snd ⁻¹' s ∩ {p : Circ × ℝ | p.1 = θ})) = s := by
        ext x
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, h⟩⟩
      rw [e]; rfl
    · have e : (fun x : ℝ => (x, ((angle α i.1 r : ℝ) : Circ))) ⁻¹'
          (Prod.swap ⁻¹' (Prod.snd ⁻¹' s ∩ {p : Circ × ℝ | p.1 = θ})) = ∅ := by
        ext x
        exact ⟨fun hx => h hx.2, fun hx => hx.elim⟩
      rw [e, measure_empty]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold vnum
  rfl

open Classical in
/-- Σ_i ρ_i dx over the types i of the table with the exit height ϑ. -/
def exitM (α : ℝ) (Λ : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (ϑ : Circ) : Measure ℝ :=
  Measure.sum fun i : Sp Λ => (if ((exitH α i.1 : ℝ) : Circ) = ϑ then (1:ℝ≥0∞) else 0) • Plane.dens (spd ρ τ i.1)

/-- **Only the entrance and the exit of a string contribute to the difference of two lines** (13_matching.tex:72-77): for the
string measure and every height ϑ, μ_{ϑ-a} + Σ_{-t_i=ϑ} ρ_i dx = μ_{ϑ+a} + Σ_{t_i=ϑ} ρ_i dx. -/
theorem str_step (α : ℝ) (Λ : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (ϑ : Circ) :
    lineM ((Plane.target α Λ ρ τ).map Prod.swap) (ϑ - ((π*α : ℝ) : Circ)) + exitM α Λ ρ τ (-ϑ) =
      lineM ((Plane.target α Λ ρ τ).map Prod.swap) (ϑ + ((π*α : ℝ) : Circ)) + exitM α Λ ρ τ ϑ := by
  classical
  refine Measure.ext fun s hs => ?_
  rw [lineM_strings, lineM_strings]
  unfold exitM
  rw [add_apply, add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
    ← tsum_add, ← tsum_add]
  refine tsum_congr fun i => ?_
  have h := vnum_step α i.1 ϑ
  have e : (((exitH α i.1 : ℝ) : Circ) = -ϑ) ↔ ((-exitH α i.1 : ℝ) : Circ) = ϑ := by
    rw [AddCircle.coe_neg, neg_eq_iff_eq_neg]
  simp only [smul_apply, smul_eq_mul, e]
  rw [← add_mul, ← add_mul]
  congr 1
  have h1 := congrArg (fun n : ℕ => (n : ℝ≥0∞)) h
  beta_reduce at h1
  push_cast at h1
  convert h1 using 2

/-! ### Exits and entrances -/

/-- No type of the table has the exit height ϑ: the sum is zero. -/
theorem exitM_zero (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) {ϑ : Circ} (h : ∀ i : Species, i.mem Λ → ((exitH α i : ℝ) : Circ) ≠ ϑ) :
    exitM α Λ ρ τ ϑ = 0 := by
  classical
  unfold exitM
  have h1 : ∀ i : Sp Λ, (if ((exitH α i.1 : ℝ) : Circ) = ϑ then (1:ℝ≥0∞) else 0) • Plane.dens (spd ρ τ i.1) = 0 := fun i => by
    rw [ite_eq_right (h i.1 i.2), zero_smul]
  simp only [h1]
  exact Measure.sum_zero

/-- Exactly one type of the table has the exit height t_i. -/
theorem exitM_self (hL : IsLen α Λ) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) {i : Species} (hi : i.mem Λ) :
    exitM α Λ ρ τ ((exitH α i : ℝ) : Circ) = Plane.dens (spd ρ τ i) := by
  classical
  unfold exitM
  refine Measure.ext fun s hs => ?_
  rw [Measure.sum_apply _ hs, tsum_eq_single ⟨i, hi⟩ fun i' hi' => ?_]
  · rw [ite_eq_left rfl, one_smul]
  · rw [ite_eq_right fun h => hi' (Subtype.ext (exit_inj hL i'.2 hi h)), zero_smul]
    rfl

/-- At the exit height t_j of a type j with a successor the type j is the only one that ends, and no string starts. -/
theorem exitM_row (hL : IsLen α Λ) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) < Λ) :
    exitM α Λ ρ τ ((exitH α (.U j) : ℝ) : Circ) = Plane.dens (ρ j) ∧ exitM α Λ ρ τ (-((exitH α (.U j) : ℝ) : Circ)) = 0 := by
  refine ⟨exitM_self hL ρ τ (i := .U j) ⟨h1, h2.le⟩, exitM_zero ρ τ fun i hi h => ?_⟩
  rw [← AddCircle.coe_neg] at h
  obtain ⟨k, hk, ⟨_, h3⟩ | ⟨_, h3⟩⟩ := exit_entrance hL hi (i' := .U j) ⟨h1, h2.le⟩ h
  · exact absurd h3 (by simp)
  · obtain rfl : j = k := by injection h3
    exact absurd hk h2.ne

/-- At the exit height t_J of the first type of the terminal pair, α = p/s, the second type starts. -/
theorem exitM_last (hJ : Complete α J) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) :
    exitM α J ρ τ ((exitH α (.U J) : ℝ) : Circ) = Plane.dens (ρ J) ∧
      exitM α J ρ τ (-((exitH α (.U J) : ℝ) : Circ)) = Plane.dens τ := by
  have hL := hJ.isLen
  have m1 : (Species.U J).mem (J:ℕ∞) := ⟨hJ.one_le, le_rfl⟩
  have m2 : (Species.V J).mem (J:ℕ∞) := ⟨hJ.one_le, rfl⟩
  refine ⟨exitM_self hL ρ τ m1, ?_⟩
  have e : -((exitH α (.U J) : ℝ) : Circ) = ((exitH α (.V J) : ℝ) : Circ) := by
    rw [← AddCircle.coe_neg]
    refine coe_eq (-1) ?_
    unfold exitH
    change -(π * (1 - (row α J).σ * (row α J).A)) = π * (1 - -(row α J).σ * (row α J).c) + _
    rw [last_wid hL m2]
    push_cast; ring
  rw [e]
  exact exitM_self hL ρ τ m2

/-- **(5.29) for the string measure**, and its reflection: μ_{t-a} = μ_{t+a} + ρ_j dx at the exit height t = t_j of a type with a
successor, and μ_{-t+a} = μ_{-t-a} + ρ_j dx at the entrance. -/
theorem str_jump (hL : IsLen α Λ) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) < Λ) :
    lineM ((Plane.target α Λ ρ τ).map Prod.swap) (((exitH α (.U j) : ℝ) : Circ) - ((π*α : ℝ) : Circ)) =
      lineM ((Plane.target α Λ ρ τ).map Prod.swap) (((exitH α (.U j) : ℝ) : Circ) + ((π*α : ℝ) : Circ)) + Plane.dens (ρ j) ∧
    lineM ((Plane.target α Λ ρ τ).map Prod.swap) (-((exitH α (.U j) : ℝ) : Circ) + ((π*α : ℝ) : Circ)) =
      lineM ((Plane.target α Λ ρ τ).map Prod.swap) (-((exitH α (.U j) : ℝ) : Circ) - ((π*α : ℝ) : Circ)) + Plane.dens (ρ j) := by
  obtain ⟨e1, e2⟩ := exitM_row hL ρ τ h1 h2
  constructor
  · have h := str_step α Λ ρ τ ((exitH α (.U j) : ℝ) : Circ)
    rw [e1, e2, add_zero] at h
    exact h
  · have h := str_step α Λ ρ τ (-((exitH α (.U j) : ℝ) : Circ))
    rw [neg_neg, e1, e2, add_zero] at h
    exact h.symm

/-- The lines at ϑ - a and ϑ + a agree if ϑ is neither an exit nor an entrance (13_matching.tex:76-77). -/
theorem str_flat (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) {ϑ : Circ} (h1 : ∀ i : Species, i.mem Λ → ((exitH α i : ℝ) : Circ) ≠ ϑ)
    (h2 : ∀ i : Species, i.mem Λ → ((-exitH α i : ℝ) : Circ) ≠ ϑ) :
    lineM ((Plane.target α Λ ρ τ).map Prod.swap) (ϑ - ((π*α : ℝ) : Circ)) =
      lineM ((Plane.target α Λ ρ τ).map Prod.swap) (ϑ + ((π*α : ℝ) : Circ)) := by
  have h := str_step α Λ ρ τ ϑ
  rwa [exitM_zero ρ τ h1, exitM_zero ρ τ fun i hi h3 => h2 i hi (by rw [AddCircle.coe_neg, h3, neg_neg]), add_zero, add_zero] at h

/-! ### The edge π -/

/-- No string has the edge π: no vertex lies at π ± a, for every table (13_matching.tex:85). -/
theorem vnum_pi (hL : IsLen α Λ) {i : Species} (hi : i.mem Λ) :
    vnum α i (((π : ℝ) : Circ) - ((π*α : ℝ) : Circ)) = 0 ∧ vnum α i (((π : ℝ) : Circ) + ((π*α : ℝ) : Circ)) = 0 := by
  classical
  have hπ := Real.pi_pos
  have hd := Species.data hL i (Species.idx_mem hi)
  have ht := hd.tiedArc 0
  rw [Int.cast_zero, mul_zero, add_zero] at ht
  have h0 : dpi (-(π * (1 - i.sg α * i.wid α))) = π * i.wid α := by
    rw [dpi_neg, dpi_tie hd.wid_pos.le hd.wid_lt.le i.sg_cases]
  have hw := mul_pos hπ hd.wid_pos
  have h1 : vnum α i (((π : ℝ) : Circ) - ((π*α : ℝ) : Circ)) = 0 := by
    unfold vnum
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr he
    rw [Finset.mem_Icc] at hr
    rw [← AddCircle.coe_sub] at he
    obtain ⟨n, hn⟩ := coe_iff.1 he
    have h2 : dpi (-(π * (1 - i.sg α * i.wid α)) + 2 * r * (π*α)) = 0 := by
      have h3 : -(π * (1 - i.sg α * i.wid α)) + 2 * r * (π*α) = π * 1 + 2 * π * n := by
        unfold angle at hn; linear_combination hn
      rw [h3, dpi_eq (by norm_num)]
      norm_num
    rcases hr.2.lt_or_eq with h4 | h4
    · have := ht.inside r (by omega) h4
      rw [h0, h2] at this
      linarith
    · have := ht.tied
      rw [← h4, h2, h0] at this
      linarith
  refine ⟨h1, ?_⟩
  have h2 := vnum_step α i ((π : ℝ) : Circ)
  have h3 := exit_ne hL hi
  have h4 : ((-exitH α i : ℝ) : Circ) ≠ ((π : ℝ) : Circ) := fun h => h3.2 (by
    rw [AddCircle.coe_neg, neg_eq_iff_eq_neg, ← AddCircle.coe_neg] at h
    rw [h]; exact coe_eq (-1) (by push_cast; ring))
  rw [h1, ite_eq_right h3.2, ite_eq_right h4] at h2
  omega

/-- The string measure has no mass on the lines at the heights π ± a. -/
theorem str_pi (hL : IsLen α Λ) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) :
    lineM ((Plane.target α Λ ρ τ).map Prod.swap) (((π : ℝ) : Circ) - ((π*α : ℝ) : Circ)) = 0 ∧
      lineM ((Plane.target α Λ ρ τ).map Prod.swap) (((π : ℝ) : Circ) + ((π*α : ℝ) : Circ)) = 0 := by
  have h : ∀ θ : Circ, (∀ i : Species, i.mem Λ → vnum α i θ = 0) → lineM ((Plane.target α Λ ρ τ).map Prod.swap) θ = 0 := by
    intro θ h
    rw [lineM_strings]
    have h1 : ∀ i : Sp Λ, (vnum α i.1 θ : ℝ≥0∞) • Plane.dens (spd ρ τ i.1) = 0 := fun i => by
      rw [h i.1 i.2, Nat.cast_zero, zero_smul]
    simp only [h1]
    exact Measure.sum_zero
  exact ⟨h _ fun i hi => (vnum_pi hL hi).1, h _ fun i hi => (vnum_pi hL hi).2⟩

#print axioms vnum_step
#print axioms lineM_strings
#print axioms str_step
#print axioms exitM_last
#print axioms str_jump
#print axioms str_flat
#print axioms str_pi
end XXZ.AnnalsGibbs.TBA.Ang
end
