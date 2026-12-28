import Gap
import Forward
import Delete

/-! Actual spectral statements for the integral operator at nonzero b.
The final theorem states the precise finite-volume trace input needed
to identify the path pressure with the Gibbs pressure. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

open XXZ.AnnalsGibbs.Gibbs XXZ.AnnalsGibbs.Gibbs.Bond Filter
open scoped Topology
variable {b : ℝ}

theorem access (hb : b ≠ 0) (Δ z : ℝ) : Access (realStep b Δ z) :=
  access_of_deletion hb Δ z delete_record

theorem twist_gap_nonzero (hb : b ≠ 0) (Δ z : ℝ) {θ : ℝ}
    (hθ : 0 < |θ|) (ht : |θ| ≤ Real.pi) :
    spectralRadius ℂ (oneStep b Δ (z + θ * Complex.I)) <
      ENNReal.ofReal (lambda b Δ z) :=
  twist_gap_of_access (access hb Δ z) hθ ht

theorem perron_gap_nonzero (hb : b ≠ 0) (Δ z : ℝ) :
    ∃ (u : H) (ψ : StrongDual ℂ H), PerronData b Δ z u ψ ∧
      spectralRadius ℂ (reduced (oneStep b Δ z) (lambda b Δ z) u ψ) <
        ENNReal.ofReal (lambda b Δ z) ∧
      (∀ μ : ℂ, ∀ x : H, x ≠ 0 → oneStep b Δ z x = μ • x → lambda b Δ z ≤ ‖μ‖ →
        μ = (lambda b Δ z : ℂ) ∧ x = ψ x • u) ∧
      ∀ x y : H, x ≠ 0 → oneStep b Δ z x = (lambda b Δ z : ℂ) • x →
        oneStep b Δ z y ≠ (lambda b Δ z : ℂ) • y + x := by
  obtain ⟨u,ψ,h⟩ := data_of_access (access hb Δ z)
  obtain ⟨hu,hl,hn,hp,_,_⟩ := id h
  exact ⟨u,ψ,h,reduced_gap (lambda_pos _ _ _) hu hl hn (compact_oneStep_sq _ _ _) hp,
    fun _ _ hx he hm => transfer_eigenline hu hl hn hp hx he hm,
    fun _ _ hx he hy => transfer_no_chain hl hp hx he hy⟩

/-- At fixed real parameters the one remaining input concerns the original matrix trace.
There are no abstract spectral, boundary, accessibility or compactness inputs. -/
theorem gibbs_of_trace (hb : b ≠ 0) (Δ z : ℝ)
    (hZ : FreeTrace b Δ z (oneStep b Δ z) (leftEnd b z) rightEnd) :
    pressure b Δ z = Real.log (lambda b Δ z) - z/2 ∧
    (∃ A C γ : ℝ, 0 < A ∧ 0 < C ∧ 0 < γ ∧
      ∀ L : ℕ, 0 < L → |scaledPartition b Δ z (lambda b Δ z) L - A| ≤ C * Real.exp (-γ * L)) ∧
    ∀ (gL gR θ : ℝ) (periodic : Bool),
      Tendsto (fun L : ℕ => Real.log (partition (exponent b z Δ gL gR θ periodic L)) / L)
        atTop (𝓝 (Real.log (lambda b Δ z) - z/2)) := by
  obtain ⟨u,ψ,hu,hl,hn,hp,hℓ,hφ⟩ := data_of_access (access hb Δ z)
  obtain ⟨he,⟨A,C,γ,hA,_,hc,hγ,hd⟩,ht⟩ :=
    pressure_of_transfer hZ (lambda_pos _ _ _) hu hl hn (compact_oneStep_sq _ _ _) hp hℓ hφ
  exact ⟨he,⟨A,C,γ,hA,hc,hγ,hd⟩,ht⟩

/-- The path partition function, with the factor exp(−zL/2) restored.
This is defined separately from the finite matrix trace. -/
def pathPartition (b Δ z : ℝ) (L : ℕ) : ℂ :=
  (Real.exp (-z * (L : ℝ) / 2) : ℂ) *
    leftEnd b z ((oneStep b Δ z ^ (L-1)) rightEnd)

theorem path_asymptotic (hb : b ≠ 0) (Δ z : ℝ) :
    ∃ A : ℂ, A ≠ 0 ∧ ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ L : ℕ, 0 < L →
      ‖pathPartition b Δ z L / (Real.exp (L * (Real.log (lambda b Δ z) - z/2)) : ℂ) - A‖
        ≤ C * q ^ L := by
  obtain ⟨u,ψ,⟨hu,hl,hn,_,hℓ,hφ⟩,hg,_⟩ := perron_gap_nonzero hb Δ z
  have hΛ := lambda_pos b Δ z
  have hp := Complex.ofReal_ne_zero.mpr hΛ.ne'
  obtain ⟨C,q,hC,hq,hq',h⟩ := boundary_decay _ (leftEnd b z)
    (rightEnd - ψ rightEnd • u) hΛ hg
  refine ⟨ψ rightEnd * leftEnd b z u / lambda b Δ z,
    div_ne_zero (mul_ne_zero hφ hℓ) hp,C,q,hC,hq,hq',?_⟩
  rintro (_|n) hL
  · exact (lt_irrefl _ hL).elim
  have he := Complex.ofReal_ne_zero.mpr (Real.exp_pos (-z * ((n+1 : ℕ) : ℝ) / 2)).ne'
  let Λ := lambda b Δ z
  have heq : pathPartition b Δ z (n+1) / (Real.exp (((n+1 : ℕ) : ℝ) * (Real.log Λ - z/2)) : ℂ)
      - ψ rightEnd * leftEnd b z u / Λ =
      leftEnd b z ((reduced (oneStep b Δ z) Λ u ψ ^ n)
        (rightEnd - ψ rightEnd • u)) / (Λ : ℂ) ^ (n+1) := by
    change 0 < Λ at hΛ
    change (Λ : ℂ) ≠ 0 at hp
    rw [pathPartition, Nat.add_sub_cancel,
      show ((n+1 : ℕ) : ℝ) * (Real.log Λ - z/2) = -z * ((n+1 : ℕ) : ℝ) / 2 +
        ((n+1 : ℕ) : ℝ) * Real.log Λ by ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_log hΛ, Complex.ofReal_mul, Complex.ofReal_pow,
      transfer_power_split hu hl hn, map_add, map_smul, map_smul,smul_eq_mul,smul_eq_mul,pow_succ]
    dsimp [Λ] at *
    field_simp
    ring
  dsimp [Λ] at heq
  rw [heq,norm_div,norm_pow,Complex.norm_real, Real.norm_of_nonneg hΛ.le]
  exact h n

end XXZ.AnnalsGibbs.Original
