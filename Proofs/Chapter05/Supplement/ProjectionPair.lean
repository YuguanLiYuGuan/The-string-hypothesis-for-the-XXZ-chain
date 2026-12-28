import StringsIX.SwActual
import Bridge.StepsLocalLimit

/-! The two-pass estimate at the matching field, including its finite-size factor. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
variable {I : Type} [Fintype I] {L : ℕ} {p : I → ℝ} {x : I → State L}
    {S : Product.Physical L} {q C : ℝ}
set_option maxHeartbeats 950000

theorem pair_cs (hp : ∀ i, 0 ≤ p i) (A B : Product.Physical L) :
    (∑ i, p i * ‖⟪x i,op (A*B) (x i)⟫_ℂ‖) ≤
      Real.sqrt (∑ i, p i * ‖op Aᴴ (x i)‖^2) *
      Real.sqrt (∑ i, p i * ‖op B (x i)‖^2) := by
  have he : op Aᴴ = ContinuousLinearMap.adjoint (op A) := by
    unfold op
    rw [← star_eq_conjTranspose,map_star]
    rfl
  have hc := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun i => Real.sqrt (p i) * ‖op Aᴴ (x i)‖)
    (fun i => Real.sqrt (p i) * ‖op B (x i)‖)
  simp only [mul_pow,Real.sq_sqrt (hp _)] at hc
  refine le_trans (sum_le_sum fun i _ => ?_) hc
  have ha : op (A*B) (x i) = op A (op B (x i)) := by
    unfold op
    rw [map_mul]
    rfl
  rw [ha,he,← ContinuousLinearMap.adjoint_inner_left,mul_mul_mul_comm (Real.sqrt _),
    ← sq,Real.sq_sqrt (hp _)]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (hp i)

theorem paired_product (hp : ∀ i, 0 ≤ p i) (hq : 0 < q) (hC : 0 ≤ C)
    (h : ((C:ℂ) • (S*Sᴴ) - (q:ℂ) • density p x).PosSemidef)
    (A B : Product.Physical L) :
    (∑ i, p i * ‖⟪x i,op (A*B) (x i)⟫_ℂ‖) ≤ C / q *
      Real.sqrt (Product.weighted S Aᴴ) * Real.sqrt (Product.weighted S B) := by
  have key (T : Product.Physical L) :
      Real.sqrt (∑ i, p i * ‖op T (x i)‖^2) ≤
        Real.sqrt (C/q) * Real.sqrt (Product.weighted S T) := by
    rw [← Real.sqrt_mul (div_nonneg hC hq.le),div_mul_eq_mul_div]
    exact Real.sqrt_le_sqrt ((le_div_iff₀' hq).mpr (compare_trace h T))
  refine (pair_cs hp A B).trans ((mul_le_mul (key Aᴴ) (key B) (Real.sqrt_nonneg _)
    (by positivity)).trans_eq ?_)
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (div_nonneg hC hq.le),mul_assoc]

#print axioms paired_product
end XXZ.AnnalsGibbs.Inversion.Reorder

namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open WithLp Inversion Inversion.Reorder
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm ScalarQuotient
open TBA.Bridge.Steps Gibbs.Centered StringsIX.SlopeIX
set_option maxHeartbeats 1700000

/-- Simultaneously for all matrices and diagonalizing sector bases. -/
theorem paired_matching (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧ ∀ b Δ gL gR φ : ℝ,
    |b| ≤ R → |Δ| ≤ R → |gL| ≤ R → |gR| ≤ R → ∀ (periodic : Bool) (L : ℕ), N ≤ L →
    ∀ M : ℕ, ε * L ≤ M → (M:ℝ) ≤ (1-ε) * L → ∀ z : ℝ,
    HasDerivAt (pressure b Δ) ((M:ℝ)/L - 1/2) z →
    ∀ {I : Type} [Fintype I] [Nonempty I] (e : SectorBasis I L M) (E : I → ℝ),
    (∀ i, reduced Δ gL gR φ periodic L *ᵥ ofLp (liftVector (e i)) =
        ((E i:ℝ):ℂ) • ofLp (liftVector (e i))) →
    ∀ A B : Product.Physical L,
    (∑ i, boltzmann (fun k => -b*E k) i *
      ‖⟪liftVector (e i),op (A * B) (liftVector (e i))⟫_ℂ‖) ≤ K * Real.sqrt L *
      Real.sqrt (weighted (root (freeExponent b z Δ) L) Aᴴ) *
      Real.sqrt (weighted (root (freeExponent b z Δ) L) B) := by
  obtain ⟨c,_,N,hc,_,H⟩ := local_limit R hε
  obtain ⟨_,_,Z,N',_,_,H'⟩ := limit_free (pairBound_nonneg R R) hε
  let D := 16*(Z + pairBound R R) + (2*R*R + 2*R*R)
  have hD : 0 < cutPrice D := by unfold cutPrice; positivity
  refine ⟨cutPrice D / c,N+N'+1,div_pos hD hc,?_⟩
  intro b Δ gL gR φ hb hΔ hgL hgR periodic L hL M hM hM' z hz I _ _ e E he A B
  have hR : 0 ≤ R := (abs_nonneg b).trans hb
  have hL' : 0 < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hbΔ := pairBound_mono hb hΔ
  have hz' := (H' b Δ hbΔ L (by omega) (by omega) M hM hM' z
    (subgradient_of_hasDerivAt (pressure_convex b Δ) hz)).1
  have hbd : bound b z Δ gL gR ≤ D := by
    have h3 : ∀ g : ℝ, |g| ≤ R → |2*b*g| ≤ 2*R*R := fun g hg => by
      rw [abs_mul, abs_mul, abs_two]
      gcongr
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hz' hbΔ) (by norm_num))
      (add_le_add (h3 gL hgL) (h3 gR hgR))
  let J := exponent b z Δ gL gR φ periodic L
  have hm : c / Real.sqrt L ≤ mass M J :=
    (H b Δ gL gR φ hb hΔ hgL hgR periodic L (by omega) M hM hM' z hz).1
  have hq := (div_pos hc hL').trans_le hm
  have hk : IsSelfAdjoint J := exponent_self _ _ _ _ _ _ _ _
  have hh := free_self b z Δ L
  have h := relative_bound (half_sq hk) (half_sq hh) (partition_pos hk) (partition_pos hh)
    (relative_single (boundary_local b z Δ gL gR φ periodic L hbd))
  have hyp : ∀ i, J *ᵥ ofLp (liftVector (e i)) =
      ((-b*E i + z*((M:ℝ)-L/2) : ℝ):ℂ) • ofLp (liftVector (e i)) :=
    fun i => sector_gibbs_action _ _ _ _ _ _ _ e i _ (he i)
  have hcond := conditional hk (basis_projection e) hyp (lift_unit e)
  rw [boltzmann_shift] at hcond
  have hle := hcond.trans h.1
  change _ ≤ (cutPrice D : ℂ) • state (freeExponent b z Δ L) at hle
  rw [← root_eq _ hh] at hle
  refine (paired_product (boltzmann_nonneg _) hq hD.le (Matrix.le_iff.mp hle) A B).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [show cutPrice D / c * Real.sqrt L = cutPrice D / (c / Real.sqrt L) by
    rw [div_div_eq_mul_div]; ring]
  exact div_le_div_of_nonneg_left hD.le (div_pos hc hL') hm

#print axioms paired_matching
end XXZ.AnnalsGibbs.Gibbs.Bond
end
