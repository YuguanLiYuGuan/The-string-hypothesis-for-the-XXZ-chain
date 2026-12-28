import AnnalsGibbs.ClaudeTBAGapD13
import AnnalsGibbs.ClaudeTBAScatX

/-!
The boundary terms of the truncated identity vanish along the run ends (14o_scattering.tex, l. 214-221).

At a run end n, that is at an interchange of the two triples, A_n ≤ 1/v_n and A_{n+1} = c_n ≤ 1/u_n.  For the hole densities the
masses ‖H_n‖₁ and ‖H_{n+1}‖₁ tend to zero, and for y = h + zU one has ‖y_{n+1}‖_∞ = O(1), ‖y_n‖_∞ = O(1 + log(1+u_n)).  Hence
C_i(A_n ‖f_{n+1}‖ + A_{n+1} ‖f_n‖) → 0 in both cases, and the truncated sums converge to f_i along the run ends.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Plane
open Species
variable {α : ℝ}

/-- At an interchange n one has A_n ≤ 1/v_n and A_{n+1} = c_n ≤ 1/u_n. -/
theorem run_end (hL : IsLen α ⊤) {n : ℕ} (h1 : 1 ≤ n) (hs : (row α n).sw) :
    (0 ≤ (row α n).A ∧ (row α n).A ≤ ((row α n).v : ℝ)⁻¹) ∧
      0 ≤ (row α (n+1)).A ∧ (row α (n+1)).A ≤ ((row α n).u : ℝ)⁻¹ := by
  have e : (row α (n+1)).A = (row α n).c := by rw [row_succ hL.le_half, Step.next_sw _ hs.2]
  have hI := (hL.adm h1 le_top).inv n le_rfl
  have h := A_le_inv hL h1 le_top
  exact ⟨⟨hI.c_pos.le.trans hI.c_le, h.1⟩, e ▸ hI.c_pos.le, e ▸ h.2⟩

/-- **The errors vanish for the densities** (14o_scattering.tex, l. 214-220): for an infinite table and a fixed row i, the
boundary terms of the truncated identity for the holes H_j of every competitor tend to zero in L¹ along the run ends n → ∞. -/
theorem crossing_vanish_D (hL : IsLen α ⊤) {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} (C : Competitor α ⊤ T ρ τ) {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun n => ∫ x, |SM α i n (IKt α ⊤ n (n+1) (holes ⊤ T ρ τ (n+1))) x -
      SM α i (n+1) (IKt α ⊤ (n+1) n (holes ⊤ T ρ τ n)) x|) (swf α) (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := crossing_bound hL hi
  obtain ⟨m1, m2⟩ := C.mass_tendsto hL
  have m3 := (m2.add m1).const_mul K
  rw [add_zero, mul_zero] at m3
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x => abs_nonneg _) ?_ m3
  filter_upwards [swf_ge (i+1)] with n hn
  have iH : ∀ j : ℕ, 1 ≤ j → Integrable (holes ⊤ T ρ τ j) := fun j hj => C.int_H hj le_top
  have eH : ∀ j : ℕ, 1 ≤ j → ∫ x, |holes ⊤ T ρ τ j x| = ∫ x, holes ⊤ T ρ τ j x := fun j hj =>
    integral_congr_ae ((C.H_nonneg hj le_top).mono fun x hx => abs_of_nonneg hx)
  refine ((hK n (by omega) le_top).1 _ _ (iH n (by omega)) (iH (n+1) (by omega))).trans ?_
  rw [eH n (by omega), eH (n+1) (by omega)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hK0
  · exact mul_le_of_le_one_left (C.H_mass_nonneg (by omega) le_top) (hL.A_lt (show 1 ≤ n by omega) le_top).le
  · exact mul_le_of_le_one_left (C.H_mass_nonneg (by omega) le_top) (hL.A_lt (show 1 ≤ n+1 by omega) le_top).le

/-- **The errors vanish for the potentials** (14o_scattering.tex, l. 214-220): for an infinite table, z ≤ 0 and a fixed row i, the
boundary terms of the truncated identity for y_j = h_j + z u_j tend to zero uniformly in x along the run ends n → ∞. -/
theorem crossing_vanish_L (hL : IsLen α ⊤) (b : ℝ) {z : ℝ} (hz : z ≤ 0) {i : ℕ} (hi : 1 ≤ i) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in swf α, ∀ x, |MS α i n (IK α ⊤ n (n+1) (yE α b z (n+1))) x -
      MS α i (n+1) (IK α ⊤ (n+1) n (yE α b z n)) x| ≤ ε := by
  obtain ⟨K, hK0, hK⟩ := crossing_bound hL hi
  obtain ⟨D, -, -, hD⟩ := rates hL b hz
  have h0 := hL.pos
  have h := hL.le_half
  have hv := (hL.isInf.tendsto_v h0 h).inv_tendsto_atTop.mono_left (swf_le (α := α))
  have hu := (hL.isInf.tendsto_u h0 h).inv_tendsto_atTop.mono_left (swf_le (α := α))
  have hlog := (Competitor.tendsto_log_div hL).mono_left (swf_le (α := α))
  have hlim : Tendsto (fun n => K * (((row α n).v : ℝ)⁻¹ * |D| +
      (((row α n).u : ℝ)⁻¹ * |D| + |D| * (Real.log (1 + (row α n).u) * ((row α n).u : ℝ)⁻¹)))) (swf α) (𝓝 0) := by
    have := ((hv.mul_const |D|).add ((hu.mul_const |D|).add (hlog.const_mul |D|))).const_mul K
    simpa using this
  intro ε hε
  filter_upwards [hlim.eventually (ge_mem_nhds hε), swf_sw, swf_ge (i+1)] with n h1 hs hn x
  refine ((hK n (by omega) le_top).2 _ _ x).trans (le_trans ?_ h1)
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := run_end hL (show 1 ≤ n by omega) hs
  obtain ⟨d1, d2⟩ := hD n (by omega) (ENat.natCast_lt_top n) hs
  have hl : 0 ≤ 1 + Real.log (1 + (row α n).u) := by
    have : (0:ℝ) ≤ (row α n).u := Nat.cast_nonneg _
    have := Real.log_nonneg (show (1:ℝ) ≤ 1 + (row α n).u by linarith)
    linarith
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hK0
  · exact mul_le_mul a2 (d1.trans (le_abs_self D)) (norm_nonneg _) (a1.trans a2)
  · refine (mul_le_mul a4 (d2.trans (mul_le_mul_of_nonneg_right (le_abs_self D) hl)) (norm_nonneg _) (a3.trans a4)).trans
      (le_of_eq ?_)
    ring

/-- **The truncated sums converge along the run ends** (14o_scattering.tex, l. 205-221): for an infinite table and every i ≥ 1,
Σ_{j≤n}(ΣM)_ij((I - 𝒦ᵀ)H)_j → H_i in L¹ for every competitor, and Σ_{j≤n}(MΣ)_ij((I - 𝒦)y)_j → y_i uniformly for z ≤ 0. -/
theorem truncated_limit (hL : IsLen α ⊤) {i : ℕ} (hi : 1 ≤ i) :
    (∀ (T ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ), Competitor α ⊤ T ρ τ →
      Tendsto (fun n => ∫ x, |∑ j ∈ Finset.Icc 1 n, SM α i j (fun y => holes ⊤ T ρ τ j y - KPt α ⊤ (holes ⊤ T ρ τ) j y) x -
        holes ⊤ T ρ τ i x|) (swf α) (𝓝 0)) ∧
    ∀ b z : ℝ, z ≤ 0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in swf α, ∀ x,
      |∑ j ∈ Finset.Icc 1 n, MS α i j (fun y => yE α b z j y - KP α ⊤ (fun l => yE α b z l) j y) x - yE α b z i x| ≤ ε := by
  constructor
  · intro T ρ τ C
    refine (crossing_vanish_D hL C hi).congr' ?_
    filter_upwards [swf_ge (i+1)] with n hn
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [truncated_D hL hi (show i ≤ n by omega) le_top (fun j hj _ => C.int_H hj le_top) x]
    congr 1
    ring
  · intro b z hz ε hε
    filter_upwards [crossing_vanish_L hL b hz hi ε hε, swf_ge (i+1)] with n h1 hn x
    rw [truncated_L hL hi (show i ≤ n by omega) le_top (yE α b z) x]
    refine le_of_eq_of_le ?_ (h1 x)
    congr 1
    ring

#print axioms run_end
#print axioms crossing_vanish_D
#print axioms crossing_vanish_L
#print axioms truncated_limit
end XXZ.AnnalsGibbs.TBA.Plane
end
