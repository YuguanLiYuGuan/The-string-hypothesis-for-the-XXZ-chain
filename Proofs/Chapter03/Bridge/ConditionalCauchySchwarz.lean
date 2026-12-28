import Bridge.StepsLocalLimit
import StringsIX.FourthTransfer
import StringsIX.OppMean
import StringsIX.OppCosts

/-!
**(3.5)**, 03_gibbs.tex:163-174: the canonical means of the sector N = M in terms of the norm ‖A‖_{2,0} of the free Gibbs state at
the field z_L with p_z(b,z_L) = M/L - 1/2.

Let e be an orthonormal basis of the sector N = M that consists of eigenvectors of the Hamiltonian with the eigenvalues E_i, and
𝔼_M the mean with the weights e^{-bE_i}/Σ_j e^{-bE_j}.  Then 𝔼_M‖Aψ‖ ≤ CL^{1/4}‖A‖_{2,0} (`mean_vector`) and
𝔼_M|⟨ψ, ABψ⟩| ≤ CL^{1/4} min(‖A†‖_{2,0}‖B‖, ‖A‖‖B‖_{2,0}) (`cauchy_schwarz`), for both kinds of ends, with constants that are
uniform for bounded parameters and M/L in a compact subinterval of (0,1).  The factor L^{1/4} is the square root of 1/ω(N = M)
in (3.2).  `freeNorm (rootAt b z Δ) A` is ‖A‖_{2,0}.

`mean_insert` is the estimate for a sum of terms with one small factor, as they occur in the derivative of a double row.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered StringsIX.SlopeIX
open Inversion.Reorder (op density single_trace norm_op)
open StringsIX.Resonance.Model (rootAt)
open StringsIX.Resonance.Opp (Both)

variable {I : Type} [Fintype I] {L M : ℕ}

theorem inner_op (x : Inversion.Reorder.State L) (A B : Physical L) :
    ‖⟪x, op (A*B) x⟫_ℂ‖ ≤ ‖op Aᴴ x‖ * ‖op B x‖ := by
  have h1 : op Aᴴ = ContinuousLinearMap.adjoint (op A) := by
    unfold op
    rw [← star_eq_conjTranspose, map_star]
    rfl
  have h2 : op (A*B) x = op A (op B x) := by
    unfold op
    rw [map_mul]
    rfl
  rw [h2, h1, ← ContinuousLinearMap.adjoint_inner_left]
  exact norm_inner_le_norm _ _

theorem op_le (B : Physical L) {x : Inversion.Reorder.State L} (hx : ‖x‖ = 1) : ‖op B x‖ ≤ ‖B‖ := by
  have h := (op B).le_opNorm x
  rwa [hx, mul_one, norm_op] at h

/-- The eigenvectors of the Hamiltonian in the sector N = M: the equation of `sector_gibbs_action`. -/
def Eigen (Δ gL gR φ : ℝ) (periodic : Bool) (e : SectorBasis I L M) (E : I → ℝ) : Prop :=
  ∀ i, reduced Δ gL gR φ periodic L *ᵥ (liftVector (e i)).ofLp = (E i : ℂ) • (liftVector (e i)).ofLp

/-- 𝔼_M‖Aψ‖ ≤ CL^{1/4}‖A‖_{2,0}. -/
theorem mean_vector (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (C : ℝ) (L₀ : ℕ), 0 < C ∧ ∀ b Δ gL gR φ : ℝ,
    |b| ≤ R → |Δ| ≤ R → |gL| ≤ R → |gR| ≤ R → ∀ (periodic : Bool) (L : ℕ), L₀ ≤ L →
    ∀ M : ℕ, ε * L ≤ M → (M:ℝ) ≤ (1-ε) * L → ∀ z : ℝ, HasDerivAt (pressure b Δ) ((M:ℝ)/L - 1/2) z →
    ∀ {I : Type} [Fintype I] [Nonempty I] (e : SectorBasis I L M) (E : I → ℝ), Eigen Δ gL gR φ periodic e E →
    ∀ A : Physical L, ∑ i, boltzmann (fun i => -b * E i) i * ‖op A (liftVector (e i))‖ ≤
      C * (L:ℝ)^(1/4 : ℝ) * freeNorm (rootAt b z Δ) A := by
  obtain ⟨c, C, Z, L₀, hc, -, H⟩ := limit_free (pairBound_nonneg R R) hε
  obtain ⟨P, hP⟩ : ∃ P, cutPrice (16*(Z + pairBound R R) + (2*R*R + 2*R*R)) = P := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [← hP]; unfold cutPrice; positivity
  refine ⟨Real.sqrt (P*P/c), L₀+1, by positivity,
    fun b Δ gL gR φ hb hΔ hgL hgR periodic L hL M hM hM' z hz I _ _ e E he A => ?_⟩
  have hR : 0 ≤ R := (abs_nonneg b).trans hb
  have hbΔ := pairBound_mono hb hΔ
  obtain ⟨hz1, h1, -⟩ := H b Δ hbΔ L (by omega) (by omega) M hM hM' z (subgradient_of_hasDerivAt (pressure_convex b Δ) hz)
  have hbd : bound b z Δ gL gR ≤ 16*(Z + pairBound R R) + (2*R*R + 2*R*R) := by
    have h3 : ∀ g : ℝ, |g| ≤ R → |2*b*g| ≤ 2*R*R := fun g hg => by
      rw [abs_mul, abs_mul, abs_two]
      gcongr
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hz1 hbΔ) (by norm_num)) (add_le_add (h3 gL hgL) (h3 gR hgR))
  have hk := exponent_self b z Δ gL gR φ periodic L
  have hf := free_self b z Δ L
  have h2 := relative_bound (half_sq hk) (half_sq hf) (partition_pos hk) (partition_pos hf)
    (relative_single (boundary_local b z Δ gL gR φ periodic L hbd))
  have h3 := conditional hk (basis_projection e)
    (fun i => sector_gibbs_action b z Δ gL gR φ periodic e i (E i) (he i)) (lift_unit e)
  rw [boltzmann_shift] at h3
  have h4 : ((P:ℂ) • (rootAt b z Δ L * (rootAt b z Δ L)ᴴ) - (mass M (exponent b z Δ gL gR φ periodic L) : ℂ) •
      density (boltzmann fun i => -b * E i) fun i => liftVector (e i)).PosSemidef := by
    rw [rootAt, root_eq _ hf]
    have h5 := h2.1
    rw [show ((Real.exp (uniformCost (16*(Z + pairBound R R) + (2*R*R + 2*R*R))/2)^2)^2 : ℝ) = P from hP] at h5
    exact Matrix.le_iff.mp (h3.trans h5)
  have hq := mass_nonneg hk M
  have h5 := single_trace (A := A) (boltzmann_nonneg _) (sum_boltzmann _) hq h4
  generalize hS : ∑ i, boltzmann (fun i => -b * E i) i * ‖op A (liftVector (e i))‖ = S at h5 ⊢
  have hS0 : 0 ≤ S := hS ▸ sum_nonneg fun i _ => mul_nonneg (boltzmann_nonneg _ i) (norm_nonneg _)
  have hL' : (0:ℝ) < L := Nat.cast_pos.2 (by omega)
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.2 hL'
  have h6 := h1.trans (mass_free hbd φ periodic L M).2
  rw [hP] at h6
  have hw : 0 ≤ weighted (rootAt b z Δ L) A := weighted_nonneg _ _
  have h7 : S^2 ≤ P*P/c * Real.sqrt L * weighted (rootAt b z Δ L) A := by
    have h8 : c / Real.sqrt L * S^2 ≤ P * (P * weighted (rootAt b z Δ L) A) := by
      calc _ ≤ P * mass M (exponent b z Δ gL gR φ periodic L) * S^2 := mul_le_mul_of_nonneg_right h6 (sq_nonneg S)
        _ = P * (mass M (exponent b z Δ gL gR φ periodic L) * S^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 hP0.le
    calc S^2 = Real.sqrt L / c * (c / Real.sqrt L * S^2) := by field_simp
      _ ≤ Real.sqrt L / c * (P * (P * weighted (rootAt b z Δ L) A)) := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = _ := by ring
  have h9 := Real.sqrt_le_sqrt h7
  rw [Real.sqrt_sq hS0, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h9
  have h10 : Real.sqrt (Real.sqrt L) = (L:ℝ)^(1/4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL'.le]; norm_num
  rw [h10] at h9
  exact h9

/-- **(3.5)** -/
theorem cauchy_schwarz (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (C : ℝ) (L₀ : ℕ), 0 < C ∧ ∀ b Δ gL gR φ : ℝ,
    |b| ≤ R → |Δ| ≤ R → |gL| ≤ R → |gR| ≤ R → ∀ (periodic : Bool) (L : ℕ), L₀ ≤ L →
    ∀ M : ℕ, ε * L ≤ M → (M:ℝ) ≤ (1-ε) * L → ∀ z : ℝ, HasDerivAt (pressure b Δ) ((M:ℝ)/L - 1/2) z →
    ∀ {I : Type} [Fintype I] [Nonempty I] (e : SectorBasis I L M) (E : I → ℝ), Eigen Δ gL gR φ periodic e E →
    ∀ A B : Physical L, ∑ i, boltzmann (fun i => -b * E i) i * ‖⟪liftVector (e i), op (A*B) (liftVector (e i))⟫_ℂ‖ ≤
      C * (L:ℝ)^(1/4 : ℝ) * min (freeNorm (rootAt b z Δ) Aᴴ * ‖B‖) (‖A‖ * freeNorm (rootAt b z Δ) B) := by
  obtain ⟨C, L₀, hC, H⟩ := mean_vector R hε
  refine ⟨C, L₀, hC, fun b Δ gL gR φ hb hΔ hgL hgR periodic L hL M hM hM' z hz I _ _ e E he A B => ?_⟩
  have h1 := H b Δ gL gR φ hb hΔ hgL hgR periodic L hL M hM hM' z hz e E he
  have hp := boltzmann_nonneg fun i => -b * E i
  have hu := lift_unit e
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · calc _ ≤ ∑ i, boltzmann (fun i => -b * E i) i * ‖op Aᴴ (liftVector (e i))‖ * ‖B‖ := sum_le_sum fun i _ => by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((inner_op _ A B).trans
            (mul_le_mul_of_nonneg_left (op_le B (hu i)) (norm_nonneg _))) (hp i)
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h1 Aᴴ) (norm_nonneg _)
  · calc _ ≤ ∑ i, ‖A‖ * (boltzmann (fun i => -b * E i) i * ‖op B (liftVector (e i))‖) := sum_le_sum fun i _ => by
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ((inner_op _ A B).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) (hp i)
          exact (op_le Aᴴ (hu i)).trans (Matrix.l2_opNorm_conjTranspose A).le
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (h1 B) (norm_nonneg _)

/-! ### Sums of terms with one small factor -/

/-- The mean of |⟨ψ, Dψ⟩| for D = Σ_t (k'XY + k(X'Y + XY')), if X, Y are bounded and X', Y' are small in ‖·‖_{2,0}. -/
theorem mean_insert {S : Product.State} {p : I → ℝ} {x : I → Inversion.Reorder.State L} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hx : ∀ i, ‖x i‖ = 1) {Q B W δ : ℝ} (hQ0 : 0 ≤ Q) (hQ : ∀ A : Physical L, ∑ i, p i * ‖op A (x i)‖ ≤ Q * freeNorm S A)
    {T : Type} [Fintype T] {k k' : T → ℂ} {X X' Y Y' : T → Physical L} (hk : ∀ t, ‖k t‖ + ‖k' t‖ ≤ W) (hX : ∀ t, ‖X t‖ ≤ B)
    (hY : ∀ t, ‖Y t‖ ≤ B) (hX' : ∀ t, Both S (X' t) δ) (hY' : ∀ t, Both S (Y' t) δ) :
    ∑ i, p i * ‖⟪x i, op (∑ t, (k' t • (X t * Y t) + k t • (X' t * Y t + X t * Y' t))) (x i)⟫_ℂ‖ ≤
      Fintype.card T * (W * (B*B + 2*B*(Q*δ))) := by
  have h1 : ∀ i, ‖⟪x i, op (∑ t, (k' t • (X t * Y t) + k t • (X' t * Y t + X t * Y' t))) (x i)⟫_ℂ‖ ≤
      ∑ t, (‖k' t‖ * (B*B) + ‖k t‖ * (B * ‖op (X' t)ᴴ (x i)‖ + B * ‖op (Y' t) (x i)‖)) := fun i => by
    have h2 : op (∑ t, (k' t • (X t * Y t) + k t • (X' t * Y t + X t * Y' t))) (x i) =
        ∑ t, (k' t • op (X t * Y t) (x i) + k t • (op (X' t * Y t) (x i) + op (X t * Y' t) (x i))) := by
      unfold op
      simp only [map_sum, map_add, map_smul, _root_.sum_apply, _root_.add_apply, _root_.smul_apply]
    rw [h2, inner_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_add_right]
    have hB : 0 ≤ B := (norm_nonneg _).trans (hX t)
    have a1 : ‖⟪x i, op (X t * Y t) (x i)⟫_ℂ‖ ≤ B*B := (inner_op _ _ _).trans (mul_le_mul
      ((op_le _ (hx i)).trans ((Matrix.l2_opNorm_conjTranspose (X t)).le.trans (hX t))) ((op_le _ (hx i)).trans (hY t))
      (norm_nonneg _) hB)
    have a2 : ‖⟪x i, op (X' t * Y t) (x i)⟫_ℂ‖ ≤ B * ‖op (X' t)ᴴ (x i)‖ := (inner_op _ _ _).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((op_le _ (hx i)).trans (hY t)) (norm_nonneg _))
    have a3 : ‖⟪x i, op (X t * Y' t) (x i)⟫_ℂ‖ ≤ B * ‖op (Y' t) (x i)‖ := (inner_op _ _ _).trans
      (mul_le_mul_of_nonneg_right ((op_le _ (hx i)).trans ((Matrix.l2_opNorm_conjTranspose (X t)).le.trans (hX t)))
        (norm_nonneg _))
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left a1 (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add a2 a3)) (norm_nonneg _)
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hp i)).trans ?_
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ fun t _ => ?_).trans (by rw [card_univ, nsmul_eq_mul])
  have hB : 0 ≤ B := (norm_nonneg _).trans (hX t)
  have h2 : ∑ i, p i * (‖k' t‖ * (B*B) + ‖k t‖ * (B * ‖op (X' t)ᴴ (x i)‖ + B * ‖op (Y' t) (x i)‖)) =
      ‖k' t‖ * (B*B) * ∑ i, p i + ‖k t‖ * (B * ∑ i, p i * ‖op (X' t)ᴴ (x i)‖ + B * ∑ i, p i * ‖op (Y' t) (x i)‖) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hδ : 0 ≤ δ := (hX' t).nonneg
  have h3 := (hQ (X' t)ᴴ).trans (mul_le_mul_of_nonneg_left (hX' t).adj hQ0)
  have h4 := (hQ (Y' t)).trans (mul_le_mul_of_nonneg_left (hY' t).fwd hQ0)
  have hk0 : ‖k t‖ ≤ W := (le_add_of_nonneg_right (norm_nonneg _)).trans (hk t)
  have hk1 : ‖k' t‖ ≤ W := (le_add_of_nonneg_left (norm_nonneg _)).trans (hk t)
  have hW : 0 ≤ W := (norm_nonneg _).trans hk0
  rw [h2, ht, mul_one, mul_add W]
  have hs : ∀ A : Physical L, 0 ≤ ∑ i, p i * ‖op A (x i)‖ := fun A => sum_nonneg fun i _ => mul_nonneg (hp i) (norm_nonneg _)
  refine add_le_add (mul_le_mul_of_nonneg_right hk1 (by positivity))
    (mul_le_mul hk0 ?_ (add_nonneg (mul_nonneg hB (hs _)) (mul_nonneg hB (hs _))) hW)
  calc _ ≤ B * (Q*δ) + B * (Q*δ) := add_le_add (mul_le_mul_of_nonneg_left h3 hB) (mul_le_mul_of_nonneg_left h4 hB)
    _ = _ := by ring

/-- L^{1/4}·√(log L/L) = L^{-1/4}√(log L), and 1/L is not larger for L ≥ 3. -/
theorem rate_arith {L : ℕ} (hL : 3 ≤ L) :
    (L:ℝ)^(1/4 : ℝ) * Real.sqrt (Real.log L / L) = (L:ℝ)^(-(1/4) : ℝ) * Real.sqrt (Real.log L) ∧
      1/(L:ℝ) ≤ (L:ℝ)^(-(1/4) : ℝ) * Real.sqrt (Real.log L) := by
  have hL' : (0:ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1 : (1:ℝ) ≤ L := Nat.one_le_cast.2 (by omega)
  constructor
  · rw [Real.sqrt_div' _ hL'.le, Real.sqrt_eq_rpow (L:ℝ), mul_div_assoc', mul_div_right_comm, ← Real.rpow_sub hL']
    norm_num
  · have h1 : 1 ≤ Real.sqrt (Real.log L) := by
      rw [Real.one_le_sqrt, Real.le_log_iff_exp_le hL']
      exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hL)
    have h2 : 1/(L:ℝ) ≤ (L:ℝ)^(-(1/4) : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    exact h2.trans (le_mul_of_one_le_right (by positivity) h1)

#print axioms mean_vector
#print axioms cauchy_schwarz
#print axioms mean_insert
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
