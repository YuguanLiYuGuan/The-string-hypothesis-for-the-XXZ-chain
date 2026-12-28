import LocalRefresh
import AnnalsGibbs.ShiftRate

/-! The compact-parameter estimate in AnnalsGibbs.ShiftRate, with
the actual normalized trace and the identity restored on each block.
This allows the magnetic field to depend on chain length. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Matrix Finset Filter Product Gibbs Gibbs.Bond Gibbs.Centered
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder

def refreshError (b z Δ : ℝ) (r : Bool) (d n : ℕ) : ℝ :=
  let ρ := state (freeExponent b z Δ n)
  traceNorm ((((n-d+1 : ℕ):ℂ))⁻¹ • (∑ i : Site d n, refreshOn r d i ρ) - ρ)

theorem gibbs_refresh_uniform {T : Type} [TopologicalSpace T] [CompactSpace T]
    {b z Δ : T → ℝ} (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t n, d ≤ n → ∀ r,
      refreshError (b t) (z t) (Δ t) r d n ^ 2 ≤ C / ((n-d+1 : ℕ):ℝ) := by
  obtain ⟨C,hC,h⟩ := compact_refresh hb hz hΔ d
  refine ⟨C,hC,?_⟩
  intro t n hn r
  have hm := h t n hn r
  have hh := free_self (b t) (z t) (Δ t) n
  unfold refreshError
  dsimp only
  simp_rw [refreshOn_eq hh]
  rw [Gibbs.difference,root_eq _ hh,average,traceNorm,← CFC.abs_neg,neg_sub] at hm
  exact hm

theorem gibbs_refresh_moving {T : Type} [TopologicalSpace T] [CompactSpace T]
    {b z Δ : T → ℝ} (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (d : ℕ) (t : ℕ → T) (r : ℕ → Bool) :
    Tendsto (fun n => refreshError (b (t n)) (z (t n)) (Δ (t n)) (r n) d n)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := gibbs_refresh_uniform hb hz hΔ d
  have ht : Tendsto (fun n : ℕ => ((n-d+1 : ℕ):ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop.2 fun a => (eventually_ge_atTop (a+d)).mono fun n hn => by omega
  have hw := (tendsto_const_nhds (x:=C)).div_atTop ht
  have hs := hw.sqrt
  rw [Real.sqrt_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
  · exact .of_forall fun _ => traceNorm_nonneg _
  filter_upwards [eventually_ge_atTop d] with n hn
  exact Real.le_sqrt_of_sq_le (h (t n) n hn (r n))

#print axioms gibbs_refresh_uniform
#print axioms gibbs_refresh_moving
end XXZ.AnnalsGibbs.Original
end
