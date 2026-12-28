import StringsIX.CumulIXSupport
import StringsIX.CumulIXScale

/-! The short-time estimate of Wild and Alhambra restricted to the
imaginary axis. Here S indexes distinct two-site supports of degree at
most two. Unit operator norms and real coefficients bounded by one are
verified separately. The published estimate is an explicit premise. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}
open Bethe Gibbs.Bond Matrix
open scoped Matrix.Norms.L2Operator
variable {W : Q.Weights} {Δ : ℝ}

def shortTime : ℝ := 1 / (12 * Real.exp 1 ^ 2)

theorem shortTime_pos : 0 < shortTime := by unfold shortTime; positivity

def productMoment (ν : Bool → ℝ) (A : Fin R → Product.Physical R)
    (c : Fin R → ℝ) (x : ℝ) :=
  Matrix.trace (diagonal (fun s : Spins R => ((∏ k, ν (s k) : ℝ) : ℂ)) *
    evolution (∑ i, c i • A i) x)

/-- Product-state case of the logarithmic Loschmidt echo estimate in
Wild and Alhambra, arXiv:2210.11490. The argument x corresponds to t=ix.
The Hamiltonian is the indicated sum cᵢ Aᵢ. -/
def WildAlhambra : Prop :=
  ∀ (L : ℕ) (S : Fin L → Finset (Fin L)) (A : Fin L → Product.Physical L)
    (c : Fin L → ℝ) (ν : Bool → ℝ),
    3 ≤ L → Function.Injective S → (∀ i, (S i).card = 2) →
    (∀ i, (touching S i).card ≤ 2) →
    (∀ i k, ¬ Gibbs.Bond.Away (A i) k.val ↔ k ∈ S i) →
    (∀ i, IsSelfAdjoint (A i)) → (∀ i, ‖A i‖ = 1) →
    (∀ i, |c i| ≤ 1) → (∀ s, 0 ≤ ν s) → (∑ s, ν s) = 1 →
    (∀ x, ∃ u : ℝ, 0 < u ∧ productMoment ν A c x = u) →
    Truncates (fun x => log (productMoment ν A c x)) shortTime L

def coupling (Δ : ℝ) (i : Fin R) : ℝ := ‖unitTerm Δ i‖

def normalized (Δ : ℝ) (i : Fin R) := (coupling Δ i)⁻¹ • unitTerm Δ i

theorem coupling_pos (Δ : ℝ) (hR : 2 ≤ R) (i : Fin R) : 0 < coupling Δ i :=
  norm_pos_iff.mpr (unitTerm_ne Δ hR i)

theorem coupling_le (Δ : ℝ) (i : Fin R) : |coupling Δ i| ≤ 1 := by
  rw [coupling,abs_of_nonneg (norm_nonneg _)]
  exact unitTerm_norm Δ i

theorem normalized_norm (Δ : ℝ) (hR : 2 ≤ R) (i : Fin R) : ‖normalized Δ i‖ = 1 := by
  rw [normalized,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (coupling_pos Δ hR i)]
  exact inv_mul_cancel₀ (coupling_pos Δ hR i).ne'

theorem normalized_self (Δ : ℝ) (hR : 2 ≤ R) (i : Fin R) :
    IsSelfAdjoint (normalized Δ i) := by
  rw [IsSelfAdjoint,normalized,star_smul,star_trivial,(unitTerm_self Δ hR i).star_eq]

theorem normalized_recover (Δ : ℝ) (hR : 2 ≤ R) (i : Fin R) :
    coupling Δ i • normalized Δ i = unitTerm Δ i :=
  smul_inv_smul₀ (coupling_pos Δ hR i).ne' _

theorem normalized_support (Δ : ℝ) (hR : 2 ≤ R) (i k : Fin R) :
    ¬ Gibbs.Bond.Away (normalized Δ i) k.val ↔ k ∈ sites i := by
  rw [← unitTerm_support Δ hR i k]
  apply not_congr
  constructor
  · intro h a b
    have hc := (h a b).smul_left (coupling Δ i)
    rwa [normalized_recover Δ hR i] at hc
  exact fun h a b => (h a b).smul_left _

theorem normalized_moment (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (hR : 2 ≤ R) (x : ℝ) :
    productMoment (probability z) (normalized Δ (R:=R)) (coupling Δ) x =
      moment W z R ((scale Δ)⁻¹*x) := by
  have he : (scale Δ)⁻¹ • (ordinaryJ W : Product.Physical R) =
      (((scale Δ)⁻¹:ℝ):ℂ) • ordinaryJ W := by
    ext i j
    simp [Complex.real_smul]
  simp only [productMoment,normalized_recover Δ hR,unitTerm_sum hW hw hΔ hR,
    he,moment,evolution,smul_smul,Complex.ofReal_mul,mul_comm (x:ℂ),law]

theorem physical_remainder (h : WildAlhambra) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) : UniformRemainder (echo W z) := by
  refine remainder_of_scaled hW hw hΔ z (scale_pos Δ) shortTime_pos fun L hL => ?_
  have hl : 2 ≤ L := by omega
  have hu := h L sites (normalized Δ) (coupling Δ) (probability z) hL
    (distinct_bonds hL) (two_sites_per_bond hl) degree (normalized_support Δ hl)
    (normalized_self Δ hl) (normalized_norm Δ hl) (coupling_le Δ)
    (fun s => (probability_pos z s).le) (probability_sum z) (fun x => by
      rw [normalized_moment hW hw hΔ z hl]
      exact moment_positive hW hw hΔ z hl _)
  simpa only [normalized_moment hW hw hΔ z hl,echo] using hu

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.shortTime_pos
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.coupling_pos
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.coupling_le
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.normalized_norm
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.normalized_self
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.normalized_recover
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.normalized_support
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.normalized_moment
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.physical_remainder
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end
