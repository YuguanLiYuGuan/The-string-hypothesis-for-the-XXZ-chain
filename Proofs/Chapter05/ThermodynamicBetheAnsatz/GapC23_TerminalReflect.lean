import AnnalsGibbs.ClaudeTBAGapC22

/-!
The two orbits at rational angles (13_matching.tex:79-87).

Let α = p/s in lowest terms, with the table of J rows, s = u_J + v_J.  The heights are multiples of π/s.

* `orbit_period`, `orbits_disjoint`, `grid_cover`: modulo 2π the grid πℤ/s is the union of two disjoint orbits of length s under
  the translation by 2a, those of π + π/s + a and of π - a.
* `last_arcs`: the arcs of the two types of the terminal pair are complementary: together they meet every height of the orbit of
  π + π/s + a exactly once, and no height of the orbit of π - a.
* `ordinary_edge`: no ordinary string has one of the edges ±t_J closest to π on this orbit.
* `terminal_reflect`: (5.30) at the heights t_J ± a and, by reflection, at -t_J ∓ a.
* `lines_rational`: the lines at π ± a are empty, and at every height of the grid the line measure is that of the strings.

Premises of the last two items: μ is finite and invariant under conjugation, its potential satisfies (5.3) in all J rows (`DRow`)
and (5.27), differentiated in the height, near the phase π - a (`EdgeV`), and the hole densities are regular (`Reg`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg Species Raw

variable {α : ℝ} {J : ℕ} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {μ : Measure Cyl}

/-! ### The orbits of the translation by 2a -/

/-- The length s = u_J + v_J of the period is at least one. -/
theorem period_pos (hJ : Complete α J) : 1 ≤ (row α J).u + (row α J).v := by
  have := (hJ.inv J le_rfl).v_pos
  omega

/-- Every orbit of the translation by 2a has exactly s = u_J + v_J points. -/
theorem orbit_period (hJ : Complete α J) (θ : Circ) (k l : ℤ) :
    θ + ((k * (2 * (π*α)) : ℝ) : Circ) = θ + ((l * (2 * (π*α)) : ℝ) : Circ) ↔ (((row α J).u + (row α J).v : ℕ) : ℤ) ∣ k - l := by
  have hπ := Real.pi_pos
  obtain ⟨-, p, hp, hcop, -⟩ := hJ.rational
  have hs1 := period_pos hJ
  set s := (row α J).u + (row α J).v with hs
  have hs0 : (s:ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  rw [add_right_inj, coe_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : ((k - l : ℤ) : ℝ) * p = n * s := by
      have h2 : (2 * π) * (((k - l : ℤ) : ℝ) * p) = (2 * π) * (n * s) := by
        rw [hp] at hn
        field_simp at hn
        push_cast
        linear_combination (2 * π) * hn
      exact mul_left_cancel₀ (by positivity) h2
    have h3 : (k - l) * p = n * (s:ℤ) := by exact_mod_cast h1
    exact hcop.symm.dvd_of_dvd_mul_right ⟨n, by linear_combination h3⟩
  · rintro ⟨n, hn⟩
    refine ⟨n * p, ?_⟩
    have h1 : (k:ℝ) = l + s * n := by
      have : (k:ℤ) = l + s * n := by linear_combination hn
      exact_mod_cast this
    rw [h1, hp]
    push_cast
    field_simp

/-- The orbits of π - a and of π + π/s + a are disjoint. -/
theorem orbits_disjoint (hJ : Complete α J) (k l : ℤ) :
    ((π - π*α : ℝ) : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ) ≠
      ((π + (π * (row α J).c + π*α) : ℝ) : Circ) + ((l * (2 * (π*α)) : ℝ) : Circ) := by
  have hπ := Real.pi_pos
  obtain ⟨hc, p, hp, -, -⟩ := hJ.rational
  have hs1 := period_pos hJ
  set s := (row α J).u + (row α J).v with hs
  have hs0 : (s:ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  rw [← AddCircle.coe_add, ← AddCircle.coe_add]
  intro h
  obtain ⟨n, hn⟩ := coe_iff.1 h
  rw [hc, hp] at hn
  have h1 : ((-p + k * (2 * p) : ℤ) : ℝ) = ((1 + p + l * (2 * p) + n * (2 * s) : ℤ) : ℝ) := by
    have h2 : π * ((-p + k * (2 * p) : ℤ) : ℝ) = π * ((1 + p + l * (2 * p) + n * (2 * s) : ℤ) : ℝ) := by
      field_simp at hn
      push_cast
      linear_combination π * hn
    exact mul_left_cancel₀ hπ.ne' h2
  have h3 : -p + k * (2 * p) = 1 + p + l * (2 * p) + n * (2 * s) := by exact_mod_cast h1
  have h4 : 2 * (k * p - p - l * p - n * s) = 1 := by linear_combination h3
  omega

/-- Every multiple of π/s lies on one of the two orbits. -/
theorem grid_cover (hJ : Complete α J) (n : ℤ) : ∃ k : ℤ,
    ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) = ((π - π*α : ℝ) : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ) ∨
      ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) =
        ((π + (π * (row α J).c + π*α) : ℝ) : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ) := by
  have hπ := Real.pi_pos
  obtain ⟨hc, p, hp, hcop, -⟩ := hJ.rational
  have hs1 := period_pos hJ
  set s := (row α J).u + (row α J).v with hs
  have hs0 : (s:ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  obtain ⟨k, l, hkl⟩ := grid hcop (n - s)
  refine ⟨k, hkl.imp (fun h1 => ?_) fun h1 => ?_⟩
  · rw [← AddCircle.coe_add]
    refine coe_iff.2 ⟨l, ?_⟩
    have h2 : (n:ℝ) = s + (-p + 2*k*p + 2*s*l) := by
      have : n = s + (-p + 2*k*p + 2*s*l) := by linear_combination h1
      exact_mod_cast this
    rw [h2, hp]
    field_simp
    ring
  · rw [← AddCircle.coe_add]
    refine coe_iff.2 ⟨l, ?_⟩
    have h2 : (n:ℝ) = s + (1 + p + 2*k*p + 2*s*l) := by
      have : n = s + (1 + p + 2*k*p + 2*s*l) := by linear_combination h1
      exact_mod_cast this
    rw [h2, hc, hp]
    field_simp
    ring

/-! ### The terminal pair -/

/-- The strings of the second terminal type start where those of the first end: t_V = -t_U modulo 2π. -/
theorem exit_pair (hJ : Complete α J) : ((exitH α (.V J) : ℝ) : Circ) = ((-exitH α (.U J) : ℝ) : Circ) := by
  refine coe_eq 1 ?_
  unfold exitH
  change π * (1 - -(row α J).σ * (row α J).c) = -(π * (1 - (row α J).σ * (row α J).A)) + _
  rw [hJ.c_eq]
  push_cast; ring

theorem pair_shift (hJ : Complete α J) (θ : Circ) (k : ℤ) :
    vnum α (.U J) (θ + ((k * (2 * (π*α)) : ℝ) : Circ)) + vnum α (.V J) (θ + ((k * (2 * (π*α)) : ℝ) : Circ)) =
      vnum α (.U J) θ + vnum α (.V J) θ := by
  classical
  have step : ∀ ϑ : Circ, vnum α (.U J) (ϑ - ((π*α : ℝ) : Circ)) + vnum α (.V J) (ϑ - ((π*α : ℝ) : Circ)) =
      vnum α (.U J) (ϑ + ((π*α : ℝ) : Circ)) + vnum α (.V J) (ϑ + ((π*α : ℝ) : Circ)) := fun ϑ => by
    have h1 := vnum_step α (.U J) ϑ
    have h2 := vnum_step α (.V J) ϑ
    have h3 : ((-exitH α (.V J) : ℝ) : Circ) = ((exitH α (.U J) : ℝ) : Circ) := by
      rw [AddCircle.coe_neg, exit_pair hJ, AddCircle.coe_neg, neg_neg]
    rw [exit_pair hJ, h3] at h2
    omega
  have step' : ∀ (θ : Circ), vnum α (.U J) (θ + ((2 * (π*α) : ℝ) : Circ)) + vnum α (.V J) (θ + ((2 * (π*α) : ℝ) : Circ)) =
      vnum α (.U J) θ + vnum α (.V J) θ := fun θ => by
    have h := step (θ + ((π*α : ℝ) : Circ))
    rw [add_sub_cancel_right, add_assoc, ← AddCircle.coe_add, ← two_mul] at h
    exact h.symm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, show θ + ((((k:ℤ) + 1 : ℤ) : ℝ) * (2 * (π*α)) : ℝ) =
      θ + (((k:ℤ):ℝ) * (2 * (π*α)) : ℝ) + ((2 * (π*α) : ℝ) : Circ) by
        rw [add_assoc, ← AddCircle.coe_add]; congr 2; push_cast; ring]
    exact step' _
  | pred k ih =>
    rw [← ih, show θ + (((-(k:ℤ) : ℤ) : ℝ) * (2 * (π*α)) : ℝ) =
      θ + (((-(k:ℤ) - 1 : ℤ) : ℝ) * (2 * (π*α)) : ℝ) + ((2 * (π*α) : ℝ) : Circ) by
        rw [add_assoc, ← AddCircle.coe_add]; congr 2; push_cast; ring]
    exact (step' _).symm

/-- **The last two arcs are complementary** (13_matching.tex:82-83): the strings of the two terminal types together have exactly
one vertex at every height of the orbit of π + π/s + a and no vertex on the orbit of π - a. -/
theorem last_arcs (hJ : Complete α J) (k : ℤ) :
    vnum α (.U J) (((π + (π * (row α J).c + π*α) : ℝ) : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ)) +
      vnum α (.V J) (((π + (π * (row α J).c + π*α) : ℝ) : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ)) = 1 ∧
    vnum α (.U J) (((π - π*α : ℝ) : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ)) = 0 ∧
      vnum α (.V J) (((π - π*α : ℝ) : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ)) = 0 := by
  classical
  have hL := hJ.isLen
  have m1 : (Species.U J).mem (J:ℕ∞) := ⟨hJ.one_le, le_rfl⟩
  have m2 : (Species.V J).mem (J:ℕ∞) := ⟨hJ.one_le, rfl⟩
  constructor
  · rw [pair_shift hJ]
    have key : ∀ i : Species, i.mem (J:ℕ∞) → i.wid α = (row α J).c →
        vnum α i ((π + (π * (row α J).c + π*α) : ℝ) : Circ) = if i.sg α = 1 then 1 else 0 := fun i hi hw => by
      have hd := Species.data hL i (Species.idx_mem hi)
      have e : {r ∈ Finset.Icc 1 (i.len α) | ((angle α i r : ℝ) : Circ) = ((π + (π * (row α J).c + π*α) : ℝ) : Circ)} =
          if i.sg α = 1 then {1} else ∅ := by
        ext r
        rw [Finset.mem_filter]
        split_ifs with hσ
        · rw [Finset.mem_singleton]
          exact ⟨fun h => ((one_vertex hJ hi h.1).1 h.2).1, fun h => by
            have h1 : r ∈ Finset.Icc 1 (i.len α) := by rw [h, Finset.mem_Icc]; exact ⟨le_rfl, hd.len_pos⟩
            exact ⟨h1, (one_vertex hJ hi h1).2 ⟨h, hσ, hw⟩⟩⟩
        · simp only [Finset.notMem_empty, iff_false]
          exact fun h => hσ ((one_vertex hJ hi h.1).1 h.2).2.1
      unfold vnum
      rw [show (Finset.filter (fun r => ((angle α i r : ℝ) : Circ) = ((π + (π * (row α J).c + π*α) : ℝ) : Circ))
        (Finset.Icc 1 (i.len α))) = if i.sg α = 1 then {1} else ∅ from by convert e]
      split_ifs <;> simp
    rw [key _ m1 hJ.c_eq.symm, key _ m2 rfl]
    change (if (row α J).σ = 1 then 1 else 0) + (if -(row α J).σ = 1 then 1 else 0) = 1
    rcases Plane.sg_cases α J with h | h <;> rw [h] <;> norm_num
  · have h1 := pair_shift hJ ((π - π*α : ℝ) : Circ) k
    rw [show vnum α (.U J) ((π - π*α : ℝ) : Circ) = 0 by rw [AddCircle.coe_sub]; exact (vnum_pi hL m1).1,
      show vnum α (.V J) ((π - π*α : ℝ) : Circ) = 0 by rw [AddCircle.coe_sub]; exact (vnum_pi hL m2).1] at h1
    omega

/-- **No ordinary arc meets either closest edge ±t_J** (13_matching.tex:82-83): the edges -t_j + 2ra, 0 ≤ r ≤ u_j, of a string of
type j < J are different from ±t_J, and it has no vertex at the heights ±t_J ± a. -/
theorem ordinary_edge (hJ : Complete α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j < J) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) :
    (∀ r : ℕ, r ≤ (row α j).u → ((-exitH α (.U j) + 2 * r * (π*α) : ℝ) : Circ) ≠ ((ς * exitH α (.U J) : ℝ) : Circ)) ∧
      vnum α (.U j) (((ς * exitH α (.U J) : ℝ) : Circ) - ((π*α : ℝ) : Circ)) = 0 ∧
        vnum α (.U j) (((ς * exitH α (.U J) : ℝ) : Circ) + ((π*α : ℝ) : Circ)) = 0 := by
  classical
  have hπ := Real.pi_pos
  have hL := hJ.isLen
  have m1 : (Species.U j).mem (J:ℕ∞) := ⟨h1, by exact_mod_cast h2.le⟩
  have m2 : (Species.U J).mem (J:ℕ∞) := ⟨hJ.one_le, le_rfl⟩
  have hd := Species.data hL (.U j) (Species.idx_mem m1)
  have hd' := Species.data hL (.U J) (Species.idx_mem m2)
  have ht := hd.tiedArc 0
  rw [Int.cast_zero, mul_zero, add_zero] at ht
  have e0 : dpi (-exitH α (.U j)) = π * (row α j).A := by
    unfold exitH; rw [dpi_neg]; exact dpi_tie hd.wid_pos.le hd.wid_lt.le (Species.sg_cases (.U j))
  have e1 : dpi (ς * exitH α (.U J)) = π * (row α J).A := by
    have h3 : dpi (exitH α (.U J)) = π * (row α J).A := dpi_tie hd'.wid_pos.le hd'.wid_lt.le (Species.sg_cases (.U J))
    rcases hς with rfl | rfl
    · rw [one_mul, h3]
    · rw [neg_one_mul, dpi_neg, h3]
  have hA := mul_lt_mul_of_pos_left (hL.A_strict h1 h2 le_rfl) hπ
  have key : ∀ r : ℕ, r ≤ (row α j).u → ((-exitH α (.U j) + 2 * r * (π*α) : ℝ) : Circ) ≠ ((ς * exitH α (.U J) : ℝ) : Circ) := by
    intro r hr h
    obtain ⟨n, hn⟩ := coe_iff.1 h
    have h3 : dpi (-exitH α (.U j) + 2 * r * (π*α)) = π * (row α J).A := by
      rw [hn, show ς * exitH α (.U J) + n * (2*π) = ς * exitH α (.U J) + 2 * π * n by ring, dpi_shift, e1]
    have h4 : dpi (-exitH α (.U j)) ≤ dpi (-exitH α (.U j) + 2 * r * (π*α)) := by
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · rw [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      · rcases hr.lt_or_eq with hr1 | hr1
        · exact (ht.inside r hr0 hr1).le
        · rw [hr1]; exact ht.tied.ge
    rw [h3, e0] at h4
    exact absurd h4 (not_le.2 hA)
  refine ⟨key, ?_, ?_⟩
  · unfold vnum
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr h
    have hr := Finset.mem_Icc.1 hr
    refine key r hr.2 ?_
    rw [eq_sub_iff_add_eq, ← AddCircle.coe_add] at h
    rw [← h]
    congr 1
    unfold angle exitH; ring
  · unfold vnum
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr h
    have hr := Finset.mem_Icc.1 hr
    refine key (r-1) ((Nat.sub_le _ _).trans hr.2) ?_
    rw [← sub_eq_iff_eq_add, ← AddCircle.coe_sub] at h
    rw [← h, Nat.cast_sub hr.1]
    congr 1
    unfold angle exitH; push_cast; ring

/-! ### The line measures of μ on the grid -/

section Rat
variable (hJ : Complete α J) (C : Plane.Competitor α J T ρ τ) (hr : Reg (J:ℕ∞) (Plane.holes (J:ℕ∞) T ρ τ))
  (hD : ∀ r : ℕ, 1 ≤ r → r ≤ J → DRow α (Plane.holes (J:ℕ∞) T ρ τ) μ r) (hE : EdgeV α J T ρ τ μ) (hμ : μ.map reflCyl = μ)
include hJ C hr hD hE hμ

/-- **(5.30) and its reflection** (13_matching.tex:64-67,80-82): μ_{t-a} = ρ₊ dx and μ_{t+a} = ρ₋ dx at the exit height t = t_J,
and μ_{-t+a} = ρ₊ dx and μ_{-t-a} = ρ₋ dx. -/
theorem terminal_reflect [IsFiniteMeasure μ] :
    lineM (mC μ) (((exitH α (.U J) : ℝ) : Circ) - ((π*α : ℝ) : Circ)) = Plane.dens (ρ J) ∧
    lineM (mC μ) (((exitH α (.U J) : ℝ) : Circ) + ((π*α : ℝ) : Circ)) = Plane.dens τ ∧
    lineM (mC μ) (-((exitH α (.U J) : ℝ) : Circ) + ((π*α : ℝ) : Circ)) = Plane.dens (ρ J) ∧
    lineM (mC μ) (-((exitH α (.U J) : ℝ) : Circ) - ((π*α : ℝ) : Circ)) = Plane.dens τ := by
  obtain ⟨h1, h2⟩ := line_terminal hJ C hr hD hE hμ
  have e : exitH α (.U J) = π * (1 - (row α J).σ * (row α J).c) := by rw [hJ.c_eq]; rfl
  rw [AddCircle.coe_sub, ← e] at h1
  rw [AddCircle.coe_add, ← e] at h2
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [show -((exitH α (.U J) : ℝ) : Circ) + ((π*α : ℝ) : Circ) = -(((exitH α (.U J) : ℝ) : Circ) - ((π*α : ℝ) : Circ)) by abel,
      line_neg hμ, h1]
  · rw [show -((exitH α (.U J) : ℝ) : Circ) - ((π*α : ℝ) : Circ) = -(((exitH α (.U J) : ℝ) : Circ) + ((π*α : ℝ) : Circ)) by abel,
      line_neg hμ, h2]

/-- **The lines at π ± a are empty** (13_matching.tex:84-85). -/
theorem lines_pi [IsFiniteMeasure μ] : lineM (mC μ) (((π : ℝ) : Circ) - ((π*α : ℝ) : Circ)) = 0 ∧
    lineM (mC μ) (((π : ℝ) : Circ) + ((π*α : ℝ) : Circ)) = 0 := by
  have h1 : lineM (mC μ) (((π : ℝ) : Circ) - ((π*α : ℝ) : Circ)) = 0 := by
    have h2 : Plane.dens (fun _ : ℝ => (0:ℝ)) = 0 := by unfold Plane.dens; simp
    rw [← h2, ← AddCircle.coe_sub]
    refine lineM_of_ML (integrable_zero _ _ _) (Eventually.of_forall fun _ => le_rfl) fun q hq => ?_
    rw [ML_zero hJ C hr hD hE hq]
    unfold ft; simp
  refine ⟨h1, ?_⟩
  have e : (((π : ℝ) : Circ) + ((π*α : ℝ) : Circ)) = -(((π : ℝ) : Circ) - ((π*α : ℝ) : Circ)) := by
    rw [← AddCircle.coe_add, ← AddCircle.coe_sub, ← AddCircle.coe_neg]
    exact coe_eq 1 (by push_cast; ring)
  rw [e, line_neg hμ, h1]

/-- **The line measures at rational angles** (13_matching.tex:79-87): at every height πn/s of the grid the restriction of μ is
that of the strings, zero if no string has a vertex there. -/
theorem lines_rational [IsFiniteMeasure μ] (n : ℤ) :
    lineM (mC μ) ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) =
      lineM (strJ α J ρ τ) ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) := by
  haveI := strJ_fin hJ C
  refine lineM_eq fun q hq => ?_
  obtain ⟨k, hk | hk⟩ := grid_cover hJ n
  · have h2 := ML_orbit hJ C hD hμ hq k ((π - π*α : ℝ) : Circ)
    rw [ML_zero hJ C hr hD hE hq, ML_strJ_zero hJ C, ← hk] at h2
    linear_combination h2
  · have h2 := ML_orbit hJ C hD hμ hq k ((π + (π * (row α J).c + π*α) : ℝ) : Circ)
    rw [ML_one hJ C hr hD hE hq, ML_strJ_one hJ C, ← hk] at h2
    linear_combination h2

end Rat

#print axioms orbit_period
#print axioms orbits_disjoint
#print axioms grid_cover
#print axioms last_arcs
#print axioms ordinary_edge
#print axioms terminal_reflect
#print axioms lines_pi
#print axioms lines_rational

end XXZ.AnnalsGibbs.TBA.Ang
end
