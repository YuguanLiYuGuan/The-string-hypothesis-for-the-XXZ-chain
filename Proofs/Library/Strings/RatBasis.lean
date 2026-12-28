import StringsIX.RatEigen

/-! The transfer matrix and the Hamiltonian are evaluated in one basis.
Use the actual rational sector eigenvectors and the rational derivative
identity. In Twisted.energy the argument 0 stands for Δ = cos 0 = 1. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion
open Step61.Site.Fusion.Spin (EndSpace)
open Step61.Site.Fusion.Spin.Pass (Bits)
open Product.ScalarQuotient
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open WithLp
variable {φ : ℝ} {m : ℕ → ℕ} {L : ℕ}

/-- The real polynomial Q also belongs to the projective closure in
the coefficient coordinates used in Lemma 2.1. -/
def Lines (φ : ℝ) (B : Ends.Bases m) (τ : Ends.Values m) : Prop :=
  ∀ L i, Eigen φ (liftVector (B L i)) (τ L i) ∧ (∀ v, AnalyticAt ℂ (τ L i) v) ∧
    ∃ q, q ≠ 0 ∧ q ∈ closure (Limit.products (m L) 0) ∧
      (Q.periodic L (m L) id (fun _ => 1) (τ L i) I (Q.twist φ)).RealSolution q

theorem lines (φ : ℝ) (m : ℕ → ℕ) :
    ∃ B : Ends.Bases m, ∃ τ : Ends.Values m, Lines φ B τ := by
  choose B τ h using fun L => Limit.periodic_gibbs (l:=chain L) (m L)
    (List.nodup_reverse.mpr (List.nodup_finRange L)) (by simp [chain])
    (z:=0) (Or.inl (map_zero _)) 1 φ
  refine ⟨B,τ,fun L i => ?_⟩
  have hi := ((h L).2 i).2
  simp only [Limit.s_zero,Limit.c_zero,ofReal_one,mul_one] at hi
  refine ⟨?_,hi.2⟩
  intro v
  rw [basic]
  exact WithLp.ofLp_injective 2 (hi.1 v)

theorem energy_on_basis {B : Ends.Bases m} {τ : Ends.Values m} (h : Lines φ B τ) :
    ∀ᶠ L in atTop, ∀ i, reduced 1 0 0 φ true L *ᵥ ofLp (liftVector (B L i)) =
      ((energy 0 φ (liftVector (B L i)) : ℝ):ℂ) • ofLp (liftVector (B L i)) := by
  filter_upwards [eventually_ge_atTop 2] with L hL i
  let w := liftVector (B L i)
  have hw : ‖w‖ = 1 := lift_unit (B L) i
  have he (u : ℂ) : spinMatrix (Limit.perFull (chain L) 0 I (Q.twist φ) u) *ᵥ w.ofLp =
      τ L i u • w.ofLp := by
    have e := (h L i).1 u
    rw [basic] at e
    exact congrArg (ofLp (p:=2)) e
  obtain ⟨E,hE⟩ := rational_periodic hL hw (φ:=φ) (fun u => ⟨_,he u⟩)
  have hu : star w.ofLp ⬝ᵥ w.ofLp = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K,hw]
    simp
  change reduced _ _ _ _ _ L *ᵥ w.ofLp = (energy 0 φ w : ℂ) • w.ofLp
  rw [energy,Real.cos_zero,hE,dotProduct_smul,hu,smul_eq_mul,mul_one,Complex.ofReal_re]

theorem physical_action {B : Ends.Bases m} {τ : Ends.Values m}
    (hB : Lines φ B τ) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) :
    ∀ᶠ L in atTop, ∀ i,
      hamiltonian J h 0 0 1 φ true L *ᵥ (liftVector (B L i)).ofLp =
        (physicalEnergy 0 φ J h B L i : ℂ) • (liftVector (B L i)).ofLp := by
  filter_upwards [energy_on_basis hB] with L hL i
  exact actual_action J h 0 0 1 φ true hJ (B L) i _ (by simpa using hL i)

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.lines
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.energy_on_basis
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.physical_action
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear
end
