import Original56.TieArc

/-!
The uniform margin at the ties for Δ = cos πα, 0 < α ≤ 1/2 (13b_precision.tex:187-188).

* `arc_margin`: for finitely many rows, x in a compact set without zero and |y| ≤ ε every interior edge is at least ε
  below both ends.
* `between_margin`: the same for the edges strictly between t' and g', which are at least ε below t'
  (13b_precision.tex:168-170).
* `margin_easyPlane`: both for the potentials 𝓛 themselves, if α is rational or z ≠ 0; it contains B(x,y) ≥ ε.
* `margin_irrational`: both for the differences of 𝓛 along the segments, for irrational α and every z.

The strict comparisons at y ≠ 0 are the hypothesis `OffArc`; `EdgeOffB` proves them.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Ang.Tie Har
open Axis (Cyl VC mC)

variable {α : ℝ} {Λ : ℕ∞}

section Arcs
variable (hL : IsLen α Λ) (b z : ℝ) {μ : Measure Cyl} (hμ : μ.map reflCyl = μ)
  (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Ang.hE Λ α b z) μ r)
  {U : ℕ → Set ℝ} {G : ℝ → ℝ → Prop} {D : ℝ → ℕ → ℝ → ℝ} (hD : ∀ n, DV α μ (U n) G n D)
  (hU : ∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ Λ → offG α r ∈ U ((row α r).u + 2 * (row α r).v))
  (hU' : ∀ r : ℕ, 1 ≤ r → ((r+1:ℕ):ℕ∞) ≤ Λ → -((row α r).σ * (row α r).A) ∈ U (row α r).v)
include hL hμ hR hD hU hU'

/-- **The uniform margin** (13b_precision.tex:187-188). -/
theorem arc_margin {K : Set ℝ} (hK : IsCompact K) (h0 : (0:ℝ) ∉ K) (hoff : ∀ x₀ ∈ K, OffArc α Λ D x₀) {R : ℕ}
    (hR' : ((R+1:ℕ):ℕ∞) ≤ Λ) : ∃ ε : ℝ, 0 < ε ∧ ∀ r ≤ R, ∀ k : ℕ, 0 < k → k < (row α r).u + 2 * (row α r).v → ∀ x ∈ K,
      ∀ y : ℝ, |y| ≤ ε → ε ≤ min (D (offG α r + y/π) 0 x) (D (offG α r + y/π) ((row α r).u + 2 * (row α r).v) x) -
        D (offG α r + y/π) k x := by
  have one : ∀ r ≤ R, ∀ k : ℕ, k < (row α r).u + 2 * (row α r).v → ∃ ε : ℝ, 0 < ε ∧ (0 < k → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
      ε ≤ min (D (offG α r + y/π) 0 x) (D (offG α r + y/π) ((row α r).u + 2 * (row α r).v) x) - D (offG α r + y/π) k x) :=
      fun r hr k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨1, one_pos, fun h => absurd h (lt_irrefl _)⟩
    have h : ((r+1:ℕ):ℕ∞) ≤ Λ := (Nat.cast_le.2 (by omega)).trans hR'
    have hx : ∀ x ∈ K, x ≠ 0 := fun x hx e => h0 (e ▸ hx)
    have hc : ∀ x ∈ K, ∀ i ≤ (row α r).u + 2 * (row α r).v, ContinuousAt (fun q : ℝ × ℝ => D q.1 i q.2) (offG α r, x) :=
      fun x hxK i hi =>
        (hD _).cont _ (hU r h) i hi x ((hD ((row α r).u + 2 * (row α r).v)).good _ _ (good_of_ne (hx x hxK) _))
          (good_of_ne (hx x hxK) _)
    obtain ⟨ε, hε, hm⟩ := unif (g := fun q : ℝ × ℝ => min (D q.1 0 q.2) (D q.1 ((row α r).u + 2 * (row α r).v) q.2) - D q.1 k q.2)
      (p := offG α r) hK (fun x hxK => ((hc x hxK 0 (Nat.zero_le _)).min (hc x hxK _ le_rfl)).sub (hc x hxK k hk.le))
      (fun x hxK => sub_pos.2 (arc_dom hL b z hμ hR hD hU hU' (hx x hxK) (hoff x hxK) h hk0 hk))
    refine ⟨ε, hε, fun _ x hxK y hy => hm x hxK (y/π) (le_trans ?_ hy)⟩
    rw [abs_div, abs_of_pos Real.pi_pos]
    exact div_le_self (abs_nonneg y) (by linarith [Real.pi_gt_three])
  obtain ⟨ε, hε, h⟩ := fin_unif (Finset.range (R+1))
    (P := fun r ε => ∀ k ∈ Finset.range ((row α r).u + 2 * (row α r).v), 0 < k → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
      ε ≤ min (D (offG α r + y/π) 0 x) (D (offG α r + y/π) ((row α r).u + 2 * (row α r).v) x) - D (offG α r + y/π) k x)
    (fun r ε ε' hle h k hk h1 x hx y hy => hle.trans (h k hk h1 x hx y (hy.trans hle)))
    (fun r hr => fin_unif (Finset.range ((row α r).u + 2 * (row α r).v))
      (P := fun k ε => 0 < k → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
        ε ≤ min (D (offG α r + y/π) 0 x) (D (offG α r + y/π) ((row α r).u + 2 * (row α r).v) x) - D (offG α r + y/π) k x)
      (fun k ε ε' hle h h1 x hx y hy => hle.trans (h h1 x hx y (hy.trans hle)))
      (fun k hk => one r (by have := Finset.mem_range.1 hr; omega) k (Finset.mem_range.1 hk)))
  exact ⟨ε, hε, fun r hr k h1 h2 => h r (Finset.mem_range.2 (by omega)) k (Finset.mem_range.2 h2) h1⟩

/-- **The uniform margin for the edges between t' and g'** (13b_precision.tex:168-170, 187-188). -/
theorem between_margin {K : Set ℝ} (hK : IsCompact K) (h0 : (0:ℝ) ∉ K) (hoff : ∀ x₀ ∈ K, OffArc α Λ D x₀) {R : ℕ}
    (hR' : ((R+1:ℕ):ℕ∞) ≤ Λ) : ∃ ε : ℝ, 0 < ε ∧ ∀ r ≤ R, ∀ k : ℕ, 1 ≤ r → 0 < k → k < (row α r).v → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
      ε ≤ D (-((row α r).σ * (row α r).A) + y/π) 0 x - D (-((row α r).σ * (row α r).A) + y/π) k x := by
  have hx : ∀ x ∈ K, x ≠ 0 := fun x hx e => h0 (e ▸ hx)
  have one : ∀ r ≤ R, ∀ k : ℕ, k < (row α r).v → ∃ ε : ℝ, 0 < ε ∧ (1 ≤ r → 0 < k → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
      ε ≤ D (-((row α r).σ * (row α r).A) + y/π) 0 x - D (-((row α r).σ * (row α r).A) + y/π) k x) := fun r hr k hk => by
    by_cases h1 : 1 ≤ r ∧ 0 < k
    · obtain ⟨h1, hk0⟩ := h1
      have h : ((r+1:ℕ):ℕ∞) ≤ Λ := (Nat.cast_le.2 (by omega)).trans hR'
      have hc : ∀ x ∈ K, ∀ i ≤ (row α r).v, ContinuousAt (fun q : ℝ × ℝ => D q.1 i q.2) (-((row α r).σ * (row α r).A), x) :=
        fun x hxK i hi => (hD _).cont _ (hU' r h1 h) i hi x ((hD (row α r).v).good _ _ (good_of_ne (hx x hxK) _))
          (good_of_ne (hx x hxK) _)
      obtain ⟨ε, hε, hm⟩ := unif (g := fun q : ℝ × ℝ => D q.1 0 q.2 - D q.1 k q.2) (p := -((row α r).σ * (row α r).A)) hK
        (fun x hxK => (hc x hxK 0 (Nat.zero_le _)).sub (hc x hxK k hk.le))
        (fun x hxK => sub_pos.2 (between_pos hL b z hμ hR (hD _) h1 h hk0 hk hk.le (hU' r h1 h) (hx x hxK)
          ((hoff x hxK).2 r h1 h k hk0 hk)))
      refine ⟨ε, hε, fun _ _ x hxK y hy => hm x hxK (y/π) (le_trans ?_ hy)⟩
      rw [abs_div, abs_of_pos Real.pi_pos]
      exact div_le_self (abs_nonneg y) (by linarith [Real.pi_gt_three])
    · exact ⟨1, one_pos, fun a c => absurd ⟨a, c⟩ h1⟩
  obtain ⟨ε, hε, h⟩ := fin_unif (Finset.range (R+1))
    (P := fun r ε => ∀ k ∈ Finset.range (row α r).v, 1 ≤ r → 0 < k → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
      ε ≤ D (-((row α r).σ * (row α r).A) + y/π) 0 x - D (-((row α r).σ * (row α r).A) + y/π) k x)
    (fun r ε ε' hle h k hk h1 h2 x hx y hy => hle.trans (h k hk h1 h2 x hx y (hy.trans hle)))
    (fun r hr => fin_unif (Finset.range (row α r).v)
      (P := fun k ε => 1 ≤ r → 0 < k → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
        ε ≤ D (-((row α r).σ * (row α r).A) + y/π) 0 x - D (-((row α r).σ * (row α r).A) + y/π) k x)
      (fun k ε ε' hle h h1 h2 x hx y hy => hle.trans (h h1 h2 x hx y (hy.trans hle)))
      (fun k hk => one r (by have := Finset.mem_range.1 hr; omega) k (Finset.mem_range.1 hk)))
  exact ⟨ε, hε, fun r hr k h1 h2 h3 => h r (Finset.mem_range.2 (by omega)) k (Finset.mem_range.2 h3) h1 h2⟩
end Arcs

/-- The heights t'+2ka+y in the units of the segments. -/
theorem hgt_tU (α : ℝ) (r k : ℕ) (y : ℝ) :
    π * (-((row α r).σ * (row α r).A) + y/π + 2 * k * α) = tU α r + 2 * k * (π*α) + y - π := by
  unfold tU; field_simp; ring

/-! ### The two instances -/

/-- Rational α, or z ≠ 0: the potential itself. -/
theorem margin_easyPlane (hL : IsLen α Λ) (b z : ℝ) (h : Λ ≠ ⊤ ∨ z ≠ 0)
    {K : Set ℝ} (hK : IsCompact K) (h0 : (0:ℝ) ∉ K)
    (hoff : ∀ x₀ ∈ K, OffArc α Λ (fun p k x => LP α (cylE α b z) (π * (p + 2 * k * α)) x) x₀) {R : ℕ}
    (hR : ((R+1:ℕ):ℕ∞) ≤ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ≤ R, ∀ g : ℝ, g = tU α r + 2 * (row α r).v * (π*α) → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
      ε ≤ edgeB α (VC (cylE α b z)) r x y ∧ (∀ k : ℕ, 0 < k → k < (row α r).u + 2 * (row α r).v →
        ε ≤ min (edgePl α (VC (cylE α b z)) (g + y) x) (edgePl α (VC (cylE α b z)) (-g + y) x) -
          edgePl α (VC (cylE α b z)) (-g + 2 * k * (π*α) + y) x) ∧ ∀ k : ℕ, 1 ≤ r → 0 < k → k < (row α r).v →
        ε ≤ edgePl α (VC (cylE α b z)) (tU α r + y) x - edgePl α (VC (cylE α b z)) (tU α r + 2 * k * (π*α) + y) x := by
  have hμ : (cylE α b z).map reflCyl = cylE α b z := by rw [cylE_eq hL b z]; exact cylT_refl _ _ _ _
  obtain ⟨hr, hp⟩ := string_potential hL b z
  have hD := dV_pot (α := α) (hp h).1
  have hU : ∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ Λ → offG α r ∈ (univ : Set ℝ) := fun _ _ => mem_univ _
  have hU' : ∀ r : ℕ, 1 ≤ r → ((r+1:ℕ):ℕ∞) ≤ Λ → -((row α r).σ * (row α r).A) ∈ (univ : Set ℝ) := fun _ _ _ => mem_univ _
  obtain ⟨ε₁, hε₁, hm⟩ := arc_margin hL b z hμ hr hD hU hU' hK h0 hoff hR
  obtain ⟨ε₂, hε₂, hb⟩ := between_margin hL b z hμ hr hD hU hU' hK h0 hoff hR
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun r hrR g hg x hx y hy => ?_⟩
  set ε := min ε₁ ε₂ with hε
  have h1 : ((r+1:ℕ):ℕ∞) ≤ Λ := (Nat.cast_le.2 (by omega)).trans hR
  have hv := (inv_of_le hL (lt_of_succ h1).le).v_pos
  have e : ∀ k : ℕ, LP α (cylE α b z) (π * (offG α r + y/π + 2 * k * α)) x =
      edgePl α (VC (cylE α b z)) (-g + 2 * k * (π*α) + y) x := fun k => by
    rw [edgePl_LP, ← hgt_g, hgt_pk, hg]; congr 1; ring
  obtain ⟨m₂, m₃, a1, a2, a3⟩ := heights_tie hL h1 hg
  have e0 : edgePl α (VC (cylE α b z)) (-g + 2 * (0:ℕ) * (π*α) + y) x = edgePl α (VC (cylE α b z)) (-g + y) x := by
    congr 1; push_cast; ring
  have e1 : edgePl α (VC (cylE α b z)) (-g + 2 * ((row α r).v : ℕ) * (π*α) + y) x =
      edgePl α (VC (cylE α b z)) (-tU α r + y) x := by
    rw [a1]
  have e2 : edgePl α (VC (cylE α b z)) (-g + 2 * ((row α r).u + (row α r).v : ℕ) * (π*α) + y) x =
      edgePl α (VC (cylE α b z)) (tU α r + y) x := by
    rw [a2, add_right_comm, edgePl_per]
  have e3 : edgePl α (VC (cylE α b z)) (-g + 2 * ((row α r).u + 2 * (row α r).v : ℕ) * (π*α) + y) x =
      edgePl α (VC (cylE α b z)) (g + y) x := by
    rw [a3, add_right_comm, edgePl_per]
  have key : ∀ k : ℕ, 0 < k → k < (row α r).u + 2 * (row α r).v →
      ε ≤ min (edgePl α (VC (cylE α b z)) (g + y) x) (edgePl α (VC (cylE α b z)) (-g + y) x) -
        edgePl α (VC (cylE α b z)) (-g + 2 * k * (π*α) + y) x := fun k k0 k1 => by
    have t := hm r hrR k k0 k1 x hx y (hy.trans (min_le_left _ _))
    simp only [e] at t
    rw [e0, e3, min_comm] at t
    exact (min_le_left _ _).trans t
  refine ⟨?_, key, fun k r1 k0 k1 => ?_⟩
  swap
  · have t := hb r hrR k r1 k0 k1 x hx y (hy.trans (min_le_right _ _))
    simp only [hgt_tU] at t
    rw [← edgePl_LP, ← edgePl_LP, show tU α r + 2 * ((0:ℕ):ℝ) * (π*α) + y = tU α r + y by push_cast; ring] at t
    exact (min_le_right _ _).trans t
  have t1 := key (row α r).v (by omega) (by omega)
  have t2 := key ((row α r).u + (row α r).v) (by omega) (by omega)
  rw [e1] at t1
  rw [e2] at t2
  unfold edgeB
  rw [← hg]
  have := max_le (le_sub_comm.1 t2) (le_sub_comm.1 t1)
  linarith

/-- The edges -g', …, g' of a tie at an irrational angle avoid the height π (13b_precision.tex:101-102). -/
theorem offG_mem (hL : IsLen α ⊤) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ ⊤) : offG α r ∈ Off α ((row α r).u + 2 * (row α r).v) := by
  have t := off_tie hL h (η := 0) (by rw [abs_zero]; exact (row_data hL (by omega) h).1)
    (by rw [abs_zero]; exact (hL.d_pos (r+1) (by omega) (ENat.natCast_lt_top _)).ne)
  rwa [add_zero] at t

/-- The same for the edges t', …, g'. -/
theorem tU_mem (hL : IsLen α ⊤) {r : ℕ} (h2 : 1 ≤ r) (h : ((r+1:ℕ):ℕ∞) ≤ ⊤) :
    -((row α r).σ * (row α r).A) ∈ Off α (row α r).v := off_iff.2 fun j hj => by
  have hd : 0 < (row α (r+1)).d := hL.d_pos (r+1) (by omega) (ENat.natCast_lt_top _)
  have a := next_d_lt hL h
  have c := (row_data hL h2 le_top).1
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [Nat.cast_zero, mul_zero, zero_mul, add_zero, nd_offA hL h]
    exact (hd.trans a).ne'
  · rcases hj.lt_or_eq with hj' | rfl
    · have := nd_between hL h2 h hj0 hj'
      have := hd.trans a
      exact ne_of_gt (by linarith)
    · obtain ⟨n₀, n₁, n₂, n₃, -, -, e2, e3⟩ := steps_tie hL h
      have e : -((row α r).σ * (row α r).A) + 2 * ((row α r).v : ℕ) * α = -(dG α r + 2 * (n₂ - n₃ : ℤ)) := by
        push_cast at e2 e3 ⊢; linear_combination e3 - e2
      rw [e, nd_neg, nd_dG hL h]
      exact hd.ne'

/-- Irrational α and every z, also z = 0: the differences only; the edges of these arcs avoid the height π. -/
theorem margin_irrational (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) (b z : ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hK0 : (0:ℝ) ∉ K) (hoff : ∀ x₀ ∈ K, OffArc α ⊤ (LD α (rhoE ⊤ α b z)) x₀) (R : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ≤ R, ∀ g : ℝ, g = tU α r + 2 * (row α r).v * (π*α) → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
      ε ≤ diffB α (edgeDiff α (rhoE ⊤ α b z)) r x y ∧ (∀ k : ℕ, 0 < k → k < (row α r).u + 2 * (row α r).v →
        ε ≤ min 0 (edgeDiff α (rhoE ⊤ α b z) (-g + y) ((row α r).u + 2 * (row α r).v) x) -
          edgeDiff α (rhoE ⊤ α b z) (-g + y) k x) ∧ ∀ k : ℕ, 1 ≤ r → 0 < k → k < (row α r).v →
        ε ≤ -edgeDiff α (rhoE ⊤ α b z) (tU α r + y) k x := by
  have hL : IsLen α ⊤ := inf_of_irrational h0 h1 hi
  have hμ : (cylT α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map reflCyl = cylT α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z) := cylT_refl _ _ _ _
  have hr := (string_potential hL b z).1
  rw [cylE_eq hL b z] at hr
  have hD := dV_irr hL b z
  have hU := fun (r : ℕ) (h : ((r+1:ℕ):ℕ∞) ≤ ⊤) => offG_mem hL h
  have hU' := fun (r : ℕ) (h2 : 1 ≤ r) (h : ((r+1:ℕ):ℕ∞) ≤ ⊤) => tU_mem hL h2 h
  obtain ⟨ε₁, hε₁, hm⟩ := arc_margin hL b z hμ hr hD hU hU' hK hK0 hoff (R := R) le_top
  obtain ⟨ε₂, hε₂, hb⟩ := between_margin hL b z hμ hr hD hU hU' hK hK0 hoff (R := R) le_top
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun r hrR g hg x hx y hy => ?_⟩
  set ε := min ε₁ ε₂ with hε
  have hv := (inv_of_le hL (le_top : (r:ℕ∞) ≤ ⊤)).v_pos
  have e : ∀ k : ℕ, LD α (rhoE ⊤ α b z) (offG α r + y/π) k x = edgeDiff α (rhoE ⊤ α b z) (-g + y) k x := fun k => by
    rw [edgeDiff_eq, hg, hgt_g]
  have e0 : LD α (rhoE ⊤ α b z) (offG α r + y/π) 0 x = 0 := by simp [LD]
  have key : ∀ k : ℕ, 0 < k → k < (row α r).u + 2 * (row α r).v →
      ε ≤ min 0 (edgeDiff α (rhoE ⊤ α b z) (-g + y) ((row α r).u + 2 * (row α r).v) x) -
        edgeDiff α (rhoE ⊤ α b z) (-g + y) k x := fun k k0 k1 => by
    have t := hm r hrR k k0 k1 x hx y (hy.trans (min_le_left _ _))
    rw [e0, e, e] at t
    exact (min_le_left _ _).trans t
  refine ⟨?_, key, fun k r1 k0 k1 => ?_⟩
  swap
  · have t := hb r hrR k r1 k0 k1 x hx y (hy.trans (min_le_right _ _))
    have e4 : LD α (rhoE ⊤ α b z) (-((row α r).σ * (row α r).A) + y/π) 0 x = 0 := by simp [LD]
    rw [e4, zero_sub] at t
    rw [edgeDiff_eq, show (tU α r + y)/π - 1 = -((row α r).σ * (row α r).A) + y/π by unfold tU; field_simp; ring]
    exact (min_le_right _ _).trans t
  have t1 := key (row α r).v (by omega) (by omega)
  have t2 := key ((row α r).u + (row α r).v) (by omega) (by omega)
  unfold diffB
  rw [← hg, min_comm]
  have := max_le (le_sub_comm.1 t1) (le_sub_comm.1 t2)
  linarith

end XXZ.AnnalsGibbs.TBA.Original

#print axioms XXZ.AnnalsGibbs.TBA.Original.arc_margin
#print axioms XXZ.AnnalsGibbs.TBA.Original.between_margin
#print axioms XXZ.AnnalsGibbs.TBA.Original.margin_easyPlane
#print axioms XXZ.AnnalsGibbs.TBA.Original.margin_irrational
