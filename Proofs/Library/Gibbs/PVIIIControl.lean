import AnnalsGibbs.PVIIITrace

/-! One pass suffices on the periodic chain. Use the same sector basis
for the matrix elements, the energy and the conditional probability.
The comparison needs no spectral assumption on the measured operator. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm.Line
open Product.PassNorm Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000
open scoped MatrixOrder ComplexOrder InnerProductSpace InnerProduct
open WithLp

variable {J : Type} [Fintype J] {c : J → ℂ} {V : ∀ L, ℂ → J → Product.Physical L}
  {I : ℕ → Type} [∀ L, Fintype (I L)] [∀ L, Nonempty (I L)]
  {m : ℕ → ℕ} {U : Set ℂ} {B : ∀ L, SectorBasis (I L) L (m L)}
  {Δ φ : ℝ} {E : ∀ L, I L → ℝ} {f : ∀ L, I L → ℂ → ℂ}

def diagValue {L : ℕ} (x : State L) (A : Product.Physical L) := ⟪x, op A x⟫_ℂ

theorem diag_eigen {L : ℕ} {x : State L} {A : Product.Physical L} {a : ℂ}
    (hx : ‖x‖ = 1) (he : op A x = a • x) : diagValue x A = a := by
  rw [diagValue,he,inner_smul_right,inner_self_eq_norm_sq_to_K,hx]
  simp

theorem one_pass (coupling : ℝ) (hint : Gibbs.Bond.Interior m)
    (he : ∀ᶠ L in atTop, ∀ i, reduced Δ 0 0 φ true L *ᵥ ofLp (liftVector (B L i)) =
        ((E L i:ℝ):ℂ) • ofLp (liftVector (B L i)))
    (ho : IsOpen U) (hc : ∀ j, ‖c j‖ = 1)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (f L i) U)
    (hdiag : ∀ᶠ L in atTop, ∀ v ∈ U, ∀ i,
      f L i v = diagValue (liftVector (B L i)) (∑ j, c j • V L v j))
    (hdec : ∀ Z C : ℝ, Free (fun t : Set.Icc (-Z) Z => root (freeExponent coupling t.val Δ)) C →
      ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ v ∈ U, ∀ (t : Set.Icc (-Z) Z) L j,
        Product.freeNorm (root (freeExponent coupling t.val Δ)) (V L v j) ≤
          A * Real.exp (-γ*L)) :
    ∃ γ : ℝ, Control (fun L => boltzmann (fun i => -coupling*E L i)) f U γ := by
  obtain ⟨Z,_,s,hpoly⟩ := bounded_field coupling Δ hint
  have hb : Continuous (fun _ : Set.Icc (-Z) Z => coupling) := continuous_const
  have hz : Continuous (fun t : Set.Icc (-Z) Z => t.val) := continuous_subtype_val
  have hΔ : Continuous (fun _ : Set.Icc (-Z) Z => Δ) := continuous_const
  obtain ⟨C,hC⟩ := compact_bound hb hz hΔ (continuous_const (y:=(0:ℝ))) (continuous_const (y:=(0:ℝ)))
  let H := fun t : Set.Icc (-Z) Z => freeExponent coupling t.val Δ
  let K := fun L => exponent coupling (s L).val Δ 0 0 φ true L
  have hρ := free_chain (H:=H) (C:=C) (free_continuous hb hz hΔ)
    (fun _ => free_self _ _ _) (fun t o n k => free_cut _ _ _ o n k
      ((le_bound _ _ _ _ _).trans (hC t))) (fun _ o k _ => xxz_decay _ _ _ o k)
  obtain ⟨A,γ,hA,hγ,hr⟩ := hdec Z _ hρ
  let D := (Real.exp (uniformCost C/2)^2)^2
  have hD : 0 < D := by unfold D; positivity
  have hk (L : ℕ) : IsSelfAdjoint (K L) := exponent_self _ _ _ _ _ _ _ _
  have hh (L : ℕ) : IsSelfAdjoint (H (s L) L) := free_self _ _ _ _
  have hcomp (L : ℕ) : state (K L) ≤ (D:ℂ) • state (H (s L) L) ∧
      state (H (s L) L) ≤ (D:ℂ) • state (K L) := by
    have hl := boundary_local coupling (s L).val Δ 0 0 φ true L (hC (s L))
    have hF := half_comparison _ _ hl.bound
    exact relative_bound (half_sq (hk L)) (half_sq (hh L))
      (partition_pos (hk L)) (partition_pos (hh L)) (relative_boundary _ _ hF.1 hF.2)
  obtain ⟨δ,hδ,hq⟩ := poly_lower_mass (H:=fun L => H (s L) L) (K:=K) hpoly hD
    (Eventually.of_forall fun L => (hcomp L).2)
  refine ⟨γ/2,of_expansion (N:=Fintype.card J) (A:=1) (B:=Real.sqrt (D/δ)*A)
    (v:=fun L i => liftVector (B L i)) ho (fun _ => boltzmann_nonneg _)
    (fun _ => sum_boltzmann _) (fun L => lift_unit (B L)) zero_le_one (by positivity) hγ hf ?_⟩
  filter_upwards [he,hq,hdiag] with L he' hq' hd
  have hcond := conditional (e:=fun i => -coupling*E L i + (s L).val*((m L:ℝ)-L/2))
    (hk L) (basis_projection (B L))
    (fun i => sector_gibbs_action _ _ _ _ _ _ _ (B L) i _ (he' i)) (lift_unit (B L))
  rw [boltzmann_shift] at hcond
  have hpos := Matrix.le_iff.mp (hcond.trans (hcomp L).1)
  rw [← root_eq _ (hh L)] at hpos
  intro v hv
  let e := (Fintype.equivFin J).symm
  refine ⟨fun k => (star (c (e k))) • (1 : State L →L[ℂ] State L),
    fun k => op (V L v (e k)),?_,?_⟩
  · intro i
    dsimp only
    rw [hd v hv i,diagValue,← Equiv.sum_comp e]
    simp only [op,map_sum,map_smul,_root_.sum_apply,
      _root_.smul_apply,one_apply_eq_self,inner_sum,inner_smul_left,
      inner_smul_right,starRingEnd_apply,star_star]
  intro k
  refine Or.inl ⟨by simp [norm_smul,hc],?_⟩
  exact linear_moment hD.le hδ hq'.1 hq'.2 hpos (hr v hv (s L) L (e k))

#print axioms diag_eigen
#print axioms one_pass
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
end
