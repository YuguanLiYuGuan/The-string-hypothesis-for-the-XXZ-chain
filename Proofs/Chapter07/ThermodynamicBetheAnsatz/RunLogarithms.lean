import AnnalsGibbs.ClaudeTBAScatX

/-!
# Consecutive logarithms in the proof of Theorem 7.3

The length u increases by v until the next interchange. We retain the
initial length in the bound on the sum, even when the run starts at a
large u. The row estimate and the run argument use the ingredients of
Plane.rates in ScatX.
-/

open MeasureTheory Set Filter
open scoped Topology Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Plane
open Raw Axis Species

/-- A convenient form of the logarithm when the next length is u + v. -/
theorem logarithm_difference {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log (1 + v^2 / (u * (u+2*v))) =
      Real.log (1 + v/u) - Real.log (1 + v/(u+v)) := by
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- The bound on a single row and the sharper sum C log(1 + v/u₀)
on any finite interval of rows with no intervening interchange. -/
theorem consecutive_logarithm_bounds {α : ℝ} {N : ℕ∞} (hL : IsLen α N) (b z : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    (∀ j : ℕ, 1 ≤ j → (j:ℕ∞) < N → eLpNorm (RU N α b z j) ∞ volume ≤
      ENNReal.ofReal (C * (Real.log (1 + ((row α j).v : ℝ) / (row α j).u) -
        Real.log (1 + ((row α j).v : ℝ) / ((row α j).u + (row α j).v))))) ∧
    ∀ r n : ℕ, 1 ≤ r → ((r+n : ℕ) : ℕ∞) ≤ N →
      (∀ i, r ≤ i → i + 1 < r + n → ¬ (row α i).sw) →
      ∑ i ∈ Finset.range n, eLpNorm (RU N α b z (r+i)) ∞ volume ≤
        ENNReal.ofReal (C * Real.log (1 + ((row α r).v : ℝ) / (row α r).u)) := by
  have h0 := hL.pos
  have h := hL.le_half
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * π * Real.sin (π * α) * |b| * bdC α := ⟨_, rfl⟩
  have hexp := Real.exp_pos D
  have hrat : ∀ u v : ℕ, 0 ≤ rat u v := fun u v => by unfold rat; positivity
  have hlog : ∀ u v : ℕ, 0 ≤ Real.log (1 + rat u v) := fun u v => Real.log_nonneg (by linarith [hrat u v])
  have hR : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) < N → eLpNorm (RU N α b z j) ∞ volume ≤
      ENNReal.ofReal (Real.exp D * Real.log (1 + rat (row α j).u (row α j).v)) := fun j h1 h2 => by
    rw [eLpNorm_exponent_top (continuous_RU N α b z j).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ RU N α b z j x from (soft_pos _).le), hD]
    exact RU_log hL b z h1 h2 x
  refine ⟨Real.exp D, hexp, ?_, ?_⟩
  · intro j h1 h2
    have hu : (0:ℝ) < (row α j).u := by exact_mod_cast u_pos α j h1
    have hv : (0:ℝ) < (row α j).v := by exact_mod_cast v_pos α j
    rw [← logarithm_difference hu hv]
    exact hR j h1 h2
  · intro r n h1 h2 hr
    have hu : (0:ℝ) < (row α r).u := by exact_mod_cast u_pos α r h1
    have hv : (0:ℝ) < (row α r).v := by exact_mod_cast v_pos α r
    have hlt : ∀ i, i < n → ((r + i : ℕ) : ℕ∞) < N := fun i hi =>
      lt_of_lt_of_le (by exact_mod_cast (by omega : r + i < r + n)) h2
    refine (Finset.sum_le_sum fun i hi => hR (r+i) (by omega) (hlt i (Finset.mem_range.1 hi))).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hexp.le (hlog _ _), ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∀ i ∈ Finset.range n, Real.log (1 + rat (row α (r+i)).u (row α (r+i)).v) =
        Real.log (1 + ((row α r).v : ℝ)^2 / (((row α r).u + i * (row α r).v) *
          ((row α r).u + i * (row α r).v + 2 * (row α r).v))) := fun i hi => by
      have hi' := Finset.mem_range.1 hi
      obtain ⟨q1, q2⟩ := run_rows h r i fun k a b hk => hr k a (by omega)
        ⟨hL.d_pos k (by omega) (by
          have := hlt (k - r) (by omega)
          rwa [show r + (k - r) = k by omega] at this), hk⟩
      rw [q1, q2]
      unfold rat
      push_cast
      rfl
    rw [Finset.sum_congr rfl e, sum_log_run hu hv]
    have a2 : 0 ≤ Real.log (((row α r).u + n * (row α r).v + (row α r).v) /
        ((row α r).u + n * (row α r).v)) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ (by positivity)]; linarith
    apply mul_le_mul_of_nonneg_left _ hexp.le
    rw [add_div, div_self hu.ne']
    exact sub_le_self _ a2

end XXZ.AnnalsGibbs.TBA.Plane
