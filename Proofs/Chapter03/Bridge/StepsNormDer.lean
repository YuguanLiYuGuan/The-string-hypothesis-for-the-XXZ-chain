import Bridge.StepsNorm
import AnnalsGibbs.ClaudeTBASplitC8

/-!
The norm bound after (3.14), 04_inversion.tex:345-348: "Multiplied by p_D, the left sides converge also in absolute mean.  Their
matrices have bounded norms."  This file contains the parts that are common to all Δ.  The bounds for the chains are in
`StepsNormDerPlane.lean` and `StepsNormDerAxis.lean`, the convergence in absolute mean is `split_mean_*`.

With A = F_{0D}, B = F_{1,D+1} and p_D = AB/(h_0h_D) the matrices of p_DB'/(rLB) and p_DA'/(rLA) have the eigenvalues
AB'/(rLh_0h_D) and A'B/(rLh_0h_D) at the joint eigenvectors of the transfer matrices.  Their difference is 2 times the quantity
before (3.14), and their sum is p_D'/(rL) + p_D(h_0h_D)'/(rLh_0h_D).

* `halves`, `norm_row`: the two families of eigenvalues are bounded on compact sets, uniformly in L and in the eigenvectors, if
  p_D and (AB' - A'B)/(2rLh_0h_D) are.  The derivative of p_D is estimated by Cauchy's inequality.
* `sector_basis`: orthonormal bases of the sectors N = 0, ..., L form an orthonormal basis of the space of the chain.
* `exists_matrix`: there is exactly one matrix with prescribed eigenvalues at these vectors (`HasEigen`).
* `norm_of_sectors`: its operator norm is at most C if all eigenvalues have modulus at most C.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv

/-! ### The two halves of the derivative -/

/-- |g_L(ω; ζ)| ≤ C for ζ in a compact subset of U, with one C for all lengths L and all ω. -/
def BddOn {Ω : ℕ → Type*} (U : Set ℂ) (g : ∀ L, Ω L → ℂ → ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, ∀ ζ ∈ K, ∀ L ω, ‖g L ω ζ‖ ≤ C

theorem BddOn.congr {Ω : ℕ → Type*} {U : Set ℂ} {g g' : ∀ L, Ω L → ℂ → ℂ} (h : BddOn U g)
    (hh : ∀ L ω ζ, g L ω ζ = g' L ω ζ) : BddOn U g' := by
  obtain rfl : g = g' := funext fun L => funext fun ω => funext fun ζ => hh L ω ζ
  exact h

section Core
variable {Ω : ℕ → Type*} {U : Set ℂ} {c G : ℂ → ℂ} {A B : ∀ L, Ω L → ℂ → ℂ} {n : ℕ → ℕ}

/-- Let p = AB/H with H = cG^n, and let p and (AB' - A'B)/(2nH) be bounded on compact sets, uniformly in all parameters.  Then
AB'/(nH) and A'B/(nH) are bounded in the same way: their sum is p'/n + p(c'/(nc) + G'/G). -/
theorem halves (hU : IsOpen U) (hc : DifferentiableOn ℂ c U) (hc0 : ∀ ζ ∈ U, c ζ ≠ 0) (hG : DifferentiableOn ℂ G U)
    (hG0 : ∀ ζ ∈ U, G ζ ≠ 0) (hA : ∀ L ω, DifferentiableOn ℂ (A L ω) U) (hB : ∀ L ω, DifferentiableOn ℂ (B L ω) U)
    (h1 : BddOn U fun L ω => Inv.quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω))
    (h2 : BddOn U fun L ω ζ => Inv.wron (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ / (2 * (n L : ℂ))) :
    (BddOn U fun L ω ζ => A L ω ζ * deriv (B L ω) ζ / (c ζ * G ζ ^ n L) / (n L : ℂ)) ∧
      BddOn U fun L ω ζ => deriv (A L ω) ζ * B L ω ζ / (c ζ * G ζ ^ n L) / (n L : ℂ) := by
  have key : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, ∀ ζ ∈ K, ∀ L ω,
      ‖A L ω ζ * deriv (B L ω) ζ / (c ζ * G ζ ^ n L) / (n L : ℂ)‖ ≤ C ∧
      ‖deriv (A L ω) ζ * B L ω ζ / (c ζ * G ζ ^ n L) / (n L : ℂ)‖ ≤ C := by
    intro K hKU hK
    obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
    obtain ⟨C₁, h1'⟩ := h1 _ hrU hK.cthickening
    obtain ⟨C₂, h2'⟩ := h2 K hKU hK
    have l1 : ContinuousOn (logDeriv c) K := ((hc.deriv hU).continuousOn.div hc.continuousOn hc0).mono hKU
    have l2 : ContinuousOn (logDeriv G) K := ((hG.deriv hU).continuousOn.div hG.continuousOn hG0).mono hKU
    obtain ⟨C₃, h3⟩ := hK.exists_bound_of_continuousOn l1
    obtain ⟨C₄, h4⟩ := hK.exists_bound_of_continuousOn l2
    refine ⟨|C₂| + (|C₁| / r + |C₁| * (|C₃| + |C₄|)) / 2, fun ζ hζ L ω => ?_⟩
    have hζU := hKU hζ
    have hsub : Metric.closedBall ζ r ⊆ Metric.cthickening r K := Metric.closedBall_subset_cthickening hζ r
    rcases Nat.eq_zero_or_pos (n L) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero, div_zero, norm_zero]
      exact ⟨by positivity, by positivity⟩
    have dp : DifferentiableOn ℂ (Inv.quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω)) U :=
      ((hA L ω).mul (hB L ω)).div (hc.mul (hG.pow _)) fun ζ hζ => mul_ne_zero (hc0 ζ hζ) (pow_ne_zero _ (hG0 ζ hζ))
    have b1 : ‖deriv (Inv.quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω)) ζ‖ ≤ |C₁| / r :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (dp.diffContOnCl_ball (hsub.trans hrU)) fun w hw =>
        (h1' w (hsub (Metric.sphere_subset_closedBall hw)) L ω).trans (le_abs_self _)
    have b2 : ‖Inv.quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ‖ ≤ |C₁| :=
      (h1' ζ (Metric.self_subset_cthickening K hζ) L ω).trans (le_abs_self _)
    have b3 := (h2' ζ hζ L ω).trans (le_abs_self C₂)
    have e := quot_deriv_all hU hc hc0 hG hG0 (n L) (hA L ω) (hB L ω) hζU
    have b4 := (h3 ζ hζ).trans (le_abs_self C₃)
    have b5 := (h4 ζ hζ).trans (le_abs_self C₄)
    have hN : (1:ℝ) ≤ ‖(n L : ℂ)‖ := by rw [Complex.norm_natCast]; exact_mod_cast h0
    have hN0 : (n L : ℂ) ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hN)
    have c0 := hc0 ζ hζU
    have G0 := pow_ne_zero (n L) (hG0 ζ hζU)
    have s1 : ∀ x : ℂ, ‖x / (n L : ℂ)‖ ≤ ‖x‖ := fun x => by rw [norm_div]; exact div_le_self (norm_nonneg _) hN
    beta_reduce at b3
    unfold Inv.wron at b3
    unfold Inv.quot at b1 b2 e
    beta_reduce at b1 b2 b3 e
    generalize deriv (fun ζ => A L ω ζ * B L ω ζ / (c ζ * G ζ ^ n L)) ζ = P at b1 e
    generalize logDeriv c ζ = x at b4 e
    generalize logDeriv G ζ = y at b5 e
    generalize G ζ ^ n L = u at *
    generalize (n L : ℂ) = N at *
    have t1 : ‖(P / N + A L ω ζ * B L ω ζ / (c ζ * u) * (x / N + y)) / 2‖ ≤ (|C₁| / r + |C₁| * (|C₃| + |C₄|)) / 2 := by
      rw [norm_div, Complex.norm_two]
      gcongr
      refine (norm_add_le _ _).trans (add_le_add ((s1 _).trans b1) ((norm_mul_le _ _).trans ?_))
      exact mul_le_mul b2 ((norm_add_le _ _).trans (add_le_add ((s1 _).trans b4) b5)) (norm_nonneg _) (abs_nonneg _)
    constructor
    · rw [show A L ω ζ * deriv (B L ω) ζ / (c ζ * u) / N = (A L ω ζ * deriv (B L ω) ζ - deriv (A L ω) ζ * B L ω ζ) / (c ζ * u) /
          (2 * N) + (P / N + A L ω ζ * B L ω ζ / (c ζ * u) * (x / N + y)) / 2 by rw [e]; field_simp; ring]
      exact (norm_add_le _ _).trans (add_le_add b3 t1)
    · rw [show deriv (A L ω) ζ * B L ω ζ / (c ζ * u) / N = (P / N + A L ω ζ * B L ω ζ / (c ζ * u) * (x / N + y)) / 2 -
          (A L ω ζ * deriv (B L ω) ζ - deriv (A L ω) ζ * B L ω ζ) / (c ζ * u) / (2 * N) by rw [e]; field_simp; ring]
      exact (norm_sub_le _ _).trans ((add_le_add t1 b3).trans (add_comm _ _).le)
  refine ⟨fun K hKU hK => ?_, fun K hKU hK => ?_⟩ <;> obtain ⟨C, hC⟩ := key K hKU hK
  · exact ⟨C, fun ζ hζ L ω => (hC ζ hζ L ω).1⟩
  · exact ⟨C, fun ζ hζ L ω => (hC ζ hζ L ω).2⟩

variable {s d : ℂ → ℂ} {t φ T : ℝ} {ε : ℂ} {E : Set ℝ} {Q : ∀ L, Ω L → ℂ → ℂ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {D : ℕ}

/-- `halves` for the fused eigenvalues A = F_{0D}, B = F_{1,D+1} at w = ζ + iφ - Dη. -/
theorem norm_row (hs : Differentiable ℂ s) (hd : Differentiable ℂ d) (e : Ends) {Q₀ : ℂ → ℂ} (G : MidGeo s d t φ ε E Q₀)
    (hsT : ∀ ζ ∈ Smooth.strip T, s (shiftD t φ D ζ / 2) ≠ 0)
    (hF : ∀ L ω, HolExt (e.h s d (t * Complex.I) L) (Q L ω) t E (F L ω)) (hD : 0 < D)
    (h1 : BddOn (offLines T E) fun L ω ζ => Inv.quot (fun w => e.h s d (t * Complex.I) L 0 w * e.h s d (t * Complex.I) L D w)
      (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ))
    (h2 : BddOn (offLines T E) fun L ω ζ => Inv.wron (fun w => e.h s d (t * Complex.I) L 0 w * e.h s d (t * Complex.I) L D w)
      (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ) / (2 * ((e.r * L : ℕ) : ℂ))) :
    (BddOn (offLines T E) fun L ω ζ => F L ω 0 D (shiftD t φ D ζ) * deriv (F L ω 1 (D+1)) (shiftD t φ D ζ) /
      (e.h s d (t * Complex.I) L 0 (shiftD t φ D ζ) * e.h s d (t * Complex.I) L D (shiftD t φ D ζ)) / ((e.r * L : ℕ) : ℂ)) ∧
    BddOn (offLines T E) fun L ω ζ => deriv (F L ω 0 D) (shiftD t φ D ζ) * F L ω 1 (D+1) (shiftD t φ D ζ) /
      (e.h s d (t * Complex.I) L 0 (shiftD t φ D ζ) * e.h s d (t * Complex.I) L D (shiftD t φ D ζ)) / ((e.r * L : ℕ) : ℂ) := by
  let _ : ∀ L, MeasurableSpace (Ω L) := fun _ => ⊤
  have : ∀ L, DiscreteMeasurableSpace (Ω L) := fun _ => ⟨fun _ => trivial⟩
  obtain ⟨b1, b2, b3, b4⟩ := hol_row (T := T) hs hd e G hF hD
  obtain ⟨a1, a2, a3, a4, -⟩ := edges_row hs G hsT
  have hsub := offLines_sub T E
  have key := halves (n := fun L => e.r * L) (offLines_open T G.closed) b1 b2 (a1.mul a2).differentiableOn
    (fun ζ hζ => mul_ne_zero (a3 ζ (hsub hζ)) (a4 ζ (hsub hζ))) b3 b4
    (h1.congr fun L ω ζ => by rw [quot_row]; rfl)
    (h2.congr fun L ω ζ => by
      unfold Inv.wron; beta_reduce
      rw [edge_row, deriv_shiftD, deriv_shiftD]; rfl)
  refine ⟨key.1.congr fun L ω ζ => ?_, key.2.congr fun L ω ζ => ?_⟩
  · rw [edge_row, deriv_shiftD]; rfl
  · rw [edge_row, deriv_shiftD]; rfl
end Core

/-! ### The norm of a matrix from its eigenvalues in the sectors -/

section Sectors
open Inversion.Reorder.Fusion.Selection (Frame)
open Inversion.Reorder (op norm_op State)
open Gibbs.Bond (liftVector lift_unit SectorWords)
open Q.Generic (spinBasis)
open scoped InnerProductSpace

/-- Vectors of one sector have the scalar product of their coordinates. -/
theorem lift_inner {L N : ℕ} (x y : EuclideanSpace ℂ (SectorWords L N)) : ⟪liftVector x, liftVector y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Fintype.sum_subtype_add_sum_subtype (fun w => Bethe.numberDown w = N), add_comm,
    Finset.sum_eq_zero (fun w _ => by simp [liftVector, w.property]), zero_add]
  exact Finset.sum_congr rfl fun w _ => by simp [liftVector, w.property]

/-- Vectors of different sectors are orthogonal. -/
theorem lift_inner_ne {L N N' : ℕ} (hN : N ≠ N') (x : EuclideanSpace ℂ (SectorWords L N))
    (y : EuclideanSpace ℂ (SectorWords L N')) : ⟪liftVector x, liftVector y⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases h : Bethe.numberDown w = N
  · have h' : ¬ Bethe.numberDown w = N' := fun h1 => hN (h.symm.trans h1)
    simp [liftVector, h']
  · simp [liftVector, h]

variable {L : ℕ} (V : ∀ N, Frame L N)

/-- Orthonormal bases V_N of the sectors N = 0, ..., L together form an orthonormal basis of the space ℂ^(2^L) of the chain. -/
theorem sector_basis : ∃ b : OrthonormalBasis (Finset (Fin L)) ℂ (State L),
    ∀ N (i : Sector L N), b i.1 = liftVector (spinBasis (V N) i) := by
  classical
  let v : Finset (Fin L) → State L := fun s => liftVector (spinBasis (V s.card) ⟨s, rfl⟩)
  have hv : ∀ N (i : Sector L N), v i.1 = liftVector (spinBasis (V N) i) := by rintro _ ⟨s, rfl⟩; rfl
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro s s'
    by_cases hs : s'.card = s.card
    · have e1 : v s = liftVector (spinBasis (V s.card) ⟨s, rfl⟩) := rfl
      have e2 : v s' = liftVector (spinBasis (V s.card) ⟨s', hs⟩) := hv _ ⟨s', hs⟩
      rw [e1, e2, lift_inner, orthonormal_iff_ite.1 (spinBasis (V s.card)).orthonormal]
      simp only [Subtype.mk.injEq]
    · rw [ite_eq_right fun h1 => hs (by rw [h1])]
      exact lift_inner_ne (Ne.symm hs) _ _
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by
    rw [show Module.finrank ℂ (State L) = _ from finrank_euclideanSpace]; simp [Fintype.card_finset])
  exact ⟨OrthonormalBasis.mk ho hs.ge, fun N i => (congrFun (OrthonormalBasis.coe_mk ho hs.ge) i.1).trans (hv N i)⟩

/-- X has the eigenvalue c_{N,i} at the vector i of the basis V_N of the sector N, for all N and i. -/
def HasEigen (c : ∀ N, Sector L N → ℂ) (X : Product.Physical L) : Prop :=
  ∀ N i, op X (liftVector (spinBasis (V N) i)) = c N i • liftVector (spinBasis (V N) i)

variable {V}

/-- **The operator norm from the eigenvalues in all sectors**: a matrix on the 2^L spin configurations with the eigenvalues
c_{N,i} has the operator norm at most C if |c_{N,i}| ≤ C. -/
theorem norm_of_sectors {X : Product.Physical L} {c : ∀ N, Sector L N → ℂ} {C : ℝ} (hC : ∀ N i, ‖c N i‖ ≤ C)
    (h : HasEigen V c X) : ‖X‖ ≤ C := by
  classical
  obtain ⟨b, hb⟩ := sector_basis V
  have h1 : ∀ s, op X (b s) = c s.card ⟨s, rfl⟩ • b s := fun s => by rw [hb _ ⟨s, rfl⟩]; exact h _ _
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨∅, rfl⟩)
  rw [← norm_op]
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun x => ?_
  have h2 : ∀ s, b.repr (op X x) s = c s.card ⟨s, rfl⟩ * b.repr x s := fun s => by
    conv_lhs => rw [← b.sum_repr x, map_sum, map_sum]
    simp only [map_smul, h1, OrthonormalBasis.repr_self]
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single s (fun t _ ht => by simp [Ne.symm ht])
      (fun h3 => absurd (Finset.mem_univ s) h3)]
    simp [mul_comm]
  rw [← b.repr.norm_map (op X x), ← b.repr.norm_map x]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [h2, norm_mul, mul_pow]
  gcongr
  exact hC _ _

variable (V)

/-- There is exactly one matrix with the eigenvalues c_{N,i} at the vectors of the bases V_N. -/
theorem exists_matrix (c : ∀ N, Sector L N → ℂ) : ∃! X : Product.Physical L, HasEigen V c X := by
  obtain ⟨b, hb⟩ := sector_basis V
  let Y : State L →L[ℂ] State L := (b.toBasis.constr ℂ fun s => c s.card ⟨s, rfl⟩ • b s).toContinuousLinearMap
  have hY : ∀ s, Y (b s) = c s.card ⟨s, rfl⟩ • b s := fun s => by
    have h1 := b.toBasis.constr_basis ℂ (fun s => c s.card ⟨s, rfl⟩ • b s) s
    rwa [b.coe_toBasis] at h1
  have h0 : HasEigen V c ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm Y) := by
    rintro _ ⟨s, rfl⟩
    rw [← hb _ ⟨s, rfl⟩, op, StarAlgEquiv.apply_symm_apply]
    exact hY s
  refine ⟨_, h0, fun X h => ?_⟩
  have h2 : HasEigen V (fun _ _ => 0) (X - (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm Y) := fun N i => by
    rw [op, map_sub, sub_apply]
    exact (sub_eq_zero.2 ((h N i).trans (h0 N i).symm)).trans (zero_smul _ _).symm
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (norm_of_sectors (C := 0) (fun _ _ => norm_zero.le) h2))
end Sectors

#print axioms norm_row
#print axioms norm_of_sectors
#print axioms exists_matrix
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
