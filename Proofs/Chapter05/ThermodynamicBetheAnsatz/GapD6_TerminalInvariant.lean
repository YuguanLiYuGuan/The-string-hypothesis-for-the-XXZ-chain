import AnnalsGibbs.ClaudeTBALarge
import AnnalsGibbs.ClaudeTBAAll
import AnnalsGibbs.ClaudeTBAStrJ
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
The heights of the ideal strings for 0 < α < 1 (01_introduction.tex, l. 216-221).

For irrational α the angles of all strings are dense in ℝ/2πℤ.  A string of length u and phase φ ∈ πℤ contains the points φ +
mπα with |m| ≤ u - 1 and m ≡ u - 1 mod 2, and the lengths are unbounded.  In each of the four classes of (φ mod 2π, u mod 2) the
points φ + mπα, m ∈ p + 2ℤ, form a dense orbit of the rotation by 2πα.

For rational α there are finitely many heights.  A string + and a string - of the last row with the same centre form one complete
orbit of the rotation by 2πα.  Equal densities of the two terminal types therefore add a measure that is invariant under this
rotation, and it cancels in all differences of the potential with respect to shifts by 2πiα.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Raw
open Plane.Species

variable {α : ℝ}

/-- The orbit of a point under the rotation by 2πα is dense for irrational α. -/
theorem orbit_dense (hi : Irrational α) (c : ℝ) : DenseRange fun k : ℤ => ((c + 2*k*(π*α) : ℝ) : Circ) := by
  have h1 : DenseRange (· • (2*(π*α) : ℝ) : ℤ → Circ) := by
    refine AddCircle.denseRange_zsmul_coe_iff.2 ?_
    rwa [show 2*(π*α)/(2*π) = α by field_simp]
  have h2 : DenseRange fun k : ℤ => ((c : ℝ) : Circ) + k • ((2*(π*α) : ℝ) : Circ) :=
    (Homeomorph.addLeft ((c : ℝ) : Circ)).surjective.denseRange.comp h1 (Homeomorph.addLeft ((c : ℝ) : Circ)).continuous
  convert h2 using 2 with k
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add, zsmul_eq_mul]
  congr 1; ring

/-- For irrational α the table has rows of every length. -/
theorem long_row (h0 : 0 < α) (h1 : α < 1) (hi : Irrational α) (M : ℕ) : ∃ j, 1 ≤ j ∧ M ≤ lenR α (U j) := by
  unfold lenR
  rcases le_or_gt α (1/2) with h | h
  · obtain ⟨t, ht⟩ := (inf_of_irrational h0 h hi).isInf.large h0 h M
    refine ⟨t+1, by omega, ?_⟩
    rw [ite_eq_left h]
    exact (ht (t+1) (by omega)).1
  · have hi' : Irrational (1-α) := by
      have := hi.ratCast_sub 1
      simpa using this
    obtain ⟨t, ht⟩ := (inf_of_irrational (by linarith) (by linarith) hi').isInf.large (by linarith) (by linarith) M
    refine ⟨t+1, by omega, ?_⟩
    rw [ite_eq_right (not_le.2 h)]
    exact (ht (t+1) (by omega)).1

/-- The angles modulo 2π of all members of the strings of Definition 1.1, over the rows j ≥ 1 of the infinite table. -/
def heights (α : ℝ) : Set Circ := {θ | ∃ j r : ℕ, 1 ≤ j ∧ 1 ≤ r ∧ r ≤ lenR α (U j) ∧ θ = ((angleR α (U j) r : ℝ) : Circ)}

/-- **The possible heights are dense modulo 2π for irrational α** (01_introduction.tex, l. 216-217), for all 0 < α < 1. -/
theorem heights_dense (h0 : 0 < α) (h1 : α < 1) (hi : Irrational α) : Dense (heights α) := by
  rw [dense_iff_inter_open]
  intro W hW hne
  have h2 : ∀ e p : Fin 2, ∃ k : ℤ, (((e:ℕ) * π + (p:ℕ) * (π*α) + 2*k*(π*α) : ℝ) : Circ) ∈ W := fun e p => by
    obtain ⟨k, hk⟩ := (orbit_dense hi ((e:ℕ) * π + (p:ℕ) * (π*α))).exists_mem_open hW hne
    exact ⟨k, hk⟩
  choose k hk using h2
  set K : ℕ := ∑ e, ∑ p, (k e p).natAbs with hK
  have h3 : ∀ e p, (k e p).natAbs ≤ K := fun e p =>
    (Finset.single_le_sum (f := fun p => (k e p).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans
      (Finset.single_le_sum (f := fun e => ∑ p, (k e p).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
  obtain ⟨j, hj, hu⟩ := long_row h0 h1 hi (2*K+2)
  obtain ⟨m, hm⟩ := phaseR_int α (U j)
  set u := lenR α (U j) with hudef
  let e : Fin 2 := ⟨(m % 2).toNat, by omega⟩
  let p : Fin 2 := ⟨(u - 1) % 2, by omega⟩
  have he : (((e:ℕ) : ℤ)) = m % 2 := by change (((m % 2).toNat : ℕ) : ℤ) = _; omega
  have hp : (p:ℕ) = (u - 1) % 2 := rfl
  have h4 := h3 e p
  let r : ℕ := ((2 * k e p + (p:ℕ) + 1 + u) / 2).toNat
  have hr : 2 * (r:ℤ) = 2 * k e p + (p:ℕ) + 1 + u := by
    change 2 * ((((2 * k e p + (p:ℕ) + 1 + u) / 2).toNat : ℕ) : ℤ) = _
    omega
  have hr1 : 1 ≤ r := by omega
  have hr2 : r ≤ u := by omega
  refine ⟨((angleR α (U j) r : ℝ) : Circ), ?_, j, r, hj, hr1, hr2, rfl⟩
  have h5 : ((angleR α (U j) r : ℝ) : Circ) = (((e:ℕ) * π + (p:ℕ) * (π*α) + 2*(k e p)*(π*α) : ℝ) : Circ) := by
    rw [angleR_eq (U j) hr1 hr2, hm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨m / 2, ?_⟩
    have a1 : (2:ℝ) * r = 2 * (k e p : ℝ) + (p:ℕ) + 1 + u := by exact_mod_cast hr
    have a2 : (m:ℝ) = 2 * ((m / 2 : ℤ) : ℝ) + (e:ℕ) := by
      have : m = 2 * (m / 2) + ((e:ℕ) : ℤ) := by omega
      exact_mod_cast this
    have a3 : ((m / 2 : ℤ) : ℝ) = ((m:ℝ) - (e:ℕ)) / 2 := by rw [a2]; ring
    rw [zsmul_eq_mul, a1, a3, ← hudef]
    ring
  rw [h5]
  exact hk e p

/-- For rational α there are finitely many heights: the table has finitely many rows, of finite length. -/
theorem heights_finite {N : ℕ} : {θ : Circ | ∃ (i : Species) (r : ℕ), i.mem N ∧ 1 ≤ r ∧ r ≤ lenR α i ∧
    θ = ((angleR α i r : ℝ) : Circ)}.Finite := by
  have h1 : ∀ c : ℕ → Species, (⋃ j ∈ Finset.Icc 1 N, (fun r : ℕ => ((angleR α (c j) r : ℝ) : Circ)) ''
      (Finset.Icc 1 (lenR α (c j)) : Set ℕ)).Finite := fun c =>
    Set.Finite.biUnion (Finset.finite_toSet _) fun i _ => (Finset.finite_toSet _).image _
  refine ((h1 U).union (h1 V)).subset ?_
  rintro θ ⟨i, r, hi, hr1, hr2, rfl⟩
  have h2 : ∀ (c : ℕ → Species) (j : ℕ), c j = i → 1 ≤ j → j ≤ N →
      ((angleR α i r : ℝ) : Circ) ∈ ⋃ j ∈ Finset.Icc 1 N, (fun r : ℕ => ((angleR α (c j) r : ℝ) : Circ)) ''
        (Finset.Icc 1 (lenR α (c j)) : Set ℕ) := fun c j hc hj hN => by
    subst hc
    exact mem_biUnion (Finset.mem_Icc.2 ⟨hj, hN⟩) ⟨r, by rw [Finset.mem_coe, Finset.mem_Icc]; exact ⟨hr1, hr2⟩, rfl⟩
  cases i with
  | U j => exact Or.inl (h2 U j rfl hi.1 (by exact_mod_cast hi.2))
  | V j => exact Or.inr (h2 V j rfl hi.1 (by exact_mod_cast hi.2.le))

/-! ### The two terminal types at a rational angle -/

variable {J : ℕ}

/-- **The two terminal strings with a common centre form a complete orbit** of the rotation by 2πα (01_introduction.tex, l.
218-220): the angles θ_{+,r}, 1 ≤ r ≤ u, followed by θ_{-,r}, 1 ≤ r ≤ v, are θ_{+,1} + 2kπα, 0 ≤ k < u + v, modulo 2π. -/
theorem terminal_orbit {E : Type*} [AddCommMonoid E] (h : Complete α J) (f : Circ → E) :
    ∑ r ∈ Finset.Icc 1 ((U J).len α), f ((angle α (U J) r : ℝ) : Circ) +
      ∑ r ∈ Finset.Icc 1 ((V J).len α), f ((angle α (V J) r : ℝ) : Circ) =
        ∑ k ∈ Finset.range ((U J).len α + (V J).len α), f ((angle α (U J) 1 + 2*k*(π*α) : ℝ) : Circ) := by
  have h1 : ∀ (n : ℕ) (g : ℕ → E), ∑ r ∈ Finset.Icc 1 n, g r = ∑ k ∈ Finset.range n, g (k+1) := fun n g => by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' g 0 n 1]
    rfl
  have hA : (row α J).A = (row α J).c := sub_eq_zero.1 h.d_last
  obtain ⟨m, hm⟩ := (U J).phase_int (α := α)
  rw [h1, h1, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => congrArg f ?_
    refine coe_eq 0 ?_
    unfold angle
    push_cast; ring
  · refine Finset.sum_congr rfl fun k _ => congrArg f ?_
    refine coe_eq (m - 1) ?_
    unfold phase at hm
    unfold angle
    have e1 : (V J).sg α * (V J).wid α = -((U J).sg α * (U J).wid α) := by
      change -(row α J).σ * (row α J).c = -((row α J).σ * (row α J).A)
      rw [hA]; ring
    rw [e1]
    push_cast
    linear_combination 2 * hm

/-- (u+v)·2πα is a multiple of 2π at termination, so a complete orbit is invariant under the rotation by 2πα. -/
theorem terminal_invariant {E : Type*} [AddCommMonoid E] (h : Complete α J) (f : Circ → E) (θ : ℝ) :
    ∑ k ∈ Finset.range ((U J).len α + (V J).len α), f ((θ + 2*k*(π*α) : ℝ) + ((2*(π*α) : ℝ) : Circ)) =
      ∑ k ∈ Finset.range ((U J).len α + (V J).len α), f ((θ + 2*k*(π*α) : ℝ) : Circ) := by
  obtain ⟨-, p, hp, -, -⟩ := h.rational
  have hs : 1 ≤ (U J).len α + (V J).len α := by
    have := (h.inv J le_rfl).v_pos
    change 1 ≤ (row α J).u + (row α J).v
    omega
  have hs0 : (((row α J).u + (row α J).v : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by change 1 ≤ (row α J).u + (row α J).v at hs; omega)
  obtain ⟨n, hn⟩ : ∃ n, (U J).len α + (V J).len α = n + 1 := ⟨(U J).len α + (V J).len α - 1, by omega⟩
  have hn' : ((n:ℝ) + 1) * α = p := by
    have h2 : ((n:ℝ) + 1) = (((row α J).u + (row α J).v : ℕ) : ℝ) := by
      change (row α J).u + (row α J).v = n + 1 at hn
      rw [hn]; push_cast; ring
    rw [h2, mul_comm]
    exact (eq_div_iff hs0).1 hp
  rw [hn, Finset.sum_range_succ, Finset.sum_range_succ' (fun k : ℕ => f ((θ + 2*k*(π*α) : ℝ) : Circ))]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => congrArg f ?_
    rw [← AddCircle.coe_add]
    congr 1; push_cast; ring
  · refine congrArg f ?_
    rw [← AddCircle.coe_add]
    refine coe_eq p ?_
    push_cast
    linear_combination 2 * π * hn'

/-- The measure of the two terminal types with a common density f. -/
def pairM (α : ℝ) (J : ℕ) (f : ℝ → ℝ) : Measure (ℝ × Circ) :=
  ∑ r ∈ Finset.Icc 1 ((U J).len α), (volume.withDensity fun x => ENNReal.ofReal (f x)).map
      (fun x => (x, ((angle α (U J) r : ℝ) : Circ))) +
    ∑ r ∈ Finset.Icc 1 ((V J).len α), (volume.withDensity fun x => ENNReal.ofReal (f x)).map
      (fun x => (x, ((angle α (V J) r : ℝ) : Circ)))

/-- The measure of the two terminal types with a common density is invariant under the rotation by 2πα. -/
theorem pairM_invariant (h : Complete α J) (f : ℝ → ℝ) :
    (pairM α J f).map (fun p : ℝ × Circ => (p.1, p.2 + ((2*(π*α) : ℝ) : Circ))) = pairM α J f := by
  set F : Circ → Measure (ℝ × Circ) := fun θ => (volume.withDensity fun x => ENNReal.ofReal (f x)).map fun x => (x, θ) with hF
  have e1 : pairM α J f = ∑ k ∈ Finset.range ((U J).len α + (V J).len α), F ((angle α (U J) 1 + 2*k*(π*α) : ℝ) : Circ) :=
    terminal_orbit h F
  have hm : Measurable fun p : ℝ × Circ => (p.1, p.2 + ((2*(π*α) : ℝ) : Circ)) := by fun_prop
  rw [e1]
  conv_rhs => rw [← terminal_invariant h F]
  rw [Measure.map_finset_sum hm.aemeasurable]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hF]
  beta_reduce
  rw [Measure.map_map hm (by fun_prop)]
  rfl

/-- **The densities of the two terminal types are not determined by the rotation differences** (01_introduction.tex, l.
218-221): adding the same density f ≥ 0 to ρ_+ and ρ_- adds a measure to the right side of (1.6) that is invariant under the
rotation by 2πα. -/
theorem target_add_pair (h : Complete α J) {ρ : ℕ → ℝ → ℝ} {τ f : ℝ → ℝ} (hρ : ∀ x, 0 ≤ ρ J x) (hτ : ∀ x, 0 ≤ τ x)
    (hf : ∀ x, 0 ≤ f x) (hfm : Measurable f) :
    Plane.target α J (fun j x => ρ j x + if j = J then f x else 0) (fun x => τ x + f x) = Plane.target α J ρ τ + pairM α J f := by
  have hsplit : ∀ g : ℝ → ℝ, (∀ x, 0 ≤ g x) → (volume.withDensity fun x => ENNReal.ofReal (g x + f x)) =
      volume.withDensity (fun x => ENNReal.ofReal (g x)) + volume.withDensity fun x => ENNReal.ofReal (f x) := fun g hg => by
    rw [← withDensity_add_right _ hfm.ennreal_ofReal]
    congr 1; funext x
    exact ENNReal.ofReal_add (hg x) (hf x)
  have hsum : ∀ (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) {s : Set (ℝ × Circ)}, MeasurableSet s → Plane.target α J ρ τ s =
      (∑ j ∈ Finset.range J, (∑ r ∈ Finset.Icc 1 ((U (j+1)).len α), (volume.withDensity fun x => ENNReal.ofReal (ρ (j+1) x)).map
        (fun x => (x, ((angle α (U (j+1)) r : ℝ) : Circ)))) s) + (∑ r ∈ Finset.Icc 1 ((V J).len α),
          (volume.withDensity fun x => ENNReal.ofReal (τ x)).map (fun x => (x, ((angle α (V J) r : ℝ) : Circ)))) s :=
    fun ρ τ s hs => by
      unfold Plane.target strT
      rw [Measure.sum_apply _ hs]
      exact (hasSum_spJ h.one_le fun i => (∑ r ∈ Finset.Icc 1 (i.len α), (volume.withDensity fun x => ENNReal.ofReal
        (spd ρ τ i x)).map (fun x => (x, ((angle α i r : ℝ) : Circ)))) s).tsum_eq
  obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := ⟨J - 1, by have := h.one_le; omega⟩
  ext s hs
  rw [add_apply, hsum _ _ hs, hsum _ _ hs, Finset.sum_range_succ, Finset.sum_range_succ]
  have e1 : ∀ (i : Species) (g : ℝ → ℝ), (∀ x, 0 ≤ g x) → (∑ r ∈ Finset.Icc 1 (i.len α),
      (volume.withDensity fun x => ENNReal.ofReal (g x + f x)).map (fun x => (x, ((angle α i r : ℝ) : Circ)))) s =
      (∑ r ∈ Finset.Icc 1 (i.len α), (volume.withDensity fun x => ENNReal.ofReal (g x)).map
        (fun x => (x, ((angle α i r : ℝ) : Circ)))) s + (∑ r ∈ Finset.Icc 1 (i.len α),
          (volume.withDensity fun x => ENNReal.ofReal (f x)).map (fun x => (x, ((angle α i r : ℝ) : Circ)))) s := fun i g hg => by
    rw [hsplit g hg, ← add_apply, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun r _ => Measure.map_add _ _ (by fun_prop)
  have e2 : ∀ j ∈ Finset.range n, (∑ r ∈ Finset.Icc 1 ((U (j+1)).len α), (volume.withDensity fun x => ENNReal.ofReal
      (ρ (j+1) x + if j + 1 = n + 1 then f x else 0)).map (fun x => (x, ((angle α (U (j+1)) r : ℝ) : Circ)))) s =
      (∑ r ∈ Finset.Icc 1 ((U (j+1)).len α), (volume.withDensity fun x => ENNReal.ofReal (ρ (j+1) x)).map
        (fun x => (x, ((angle α (U (j+1)) r : ℝ) : Circ)))) s := fun j hj => by
    have h3 : j + 1 ≠ n + 1 := by have := Finset.mem_range.1 hj; omega
    simp only [ite_eq_right h3, add_zero]
  rw [Finset.sum_congr rfl e2, e1 (V (n+1)) τ hτ]
  have e3 : (fun x => ENNReal.ofReal (ρ (n+1) x + if n + 1 = n + 1 then f x else 0)) =
      fun x => ENNReal.ofReal (ρ (n+1) x + f x) :=
    funext fun x => by rw [ite_eq_left rfl]
  rw [e3, e1 (U (n+1)) (ρ (n+1)) hρ]
  unfold pairM
  rw [add_apply]
  ring

#print axioms orbit_dense
#print axioms heights_dense
#print axioms heights_finite
#print axioms terminal_orbit
#print axioms terminal_invariant
#print axioms pairM_invariant
#print axioms target_add_pair
end XXZ.AnnalsGibbs.TBA.Ang
end
