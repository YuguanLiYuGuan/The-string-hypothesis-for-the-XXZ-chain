import AnnalsGibbs.PVIIISpectrum

/-! Use the same orthonormal sector basis for every auxiliary level
and for the reduced Hamiltonian at the prescribed twist. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion.Spin.MetricForm.Line
open WithLp
open Product.PassNorm Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

variable {α φ : ℝ} {m : ℕ → ℕ} {L : ℕ}

def energy (α φ : ℝ) (w : State L) :=
  (star w.ofLp ⬝ᵥ reduced (Real.cos α) 0 0 φ true L *ᵥ w.ofLp).re

def Lines (α φ : ℝ) (B : Ends.Bases m) (τ : Ends.Values m) : Prop :=
  ∀ L i, Eigen α φ (liftVector (B L i)) (τ L i) ∧
    (∀ v, AnalyticAt ℂ (τ L i) v) ∧
    ∃ c, (Q.periodic L (m L) sinh cosh (τ L i) (grid α).η (Q.twist φ)).RealSolution c

theorem lines (α φ : ℝ) (m : ℕ → ℕ) :
    ∃ B : Ends.Bases m, ∃ τ : Ends.Values m, Lines α φ B τ := by
  choose B τ h using fun L => periodic_gibbs_basis (l:=chain L) (m L)
    (List.nodup_reverse.mpr (List.nodup_finRange L)) (by simp [chain]) α φ
  refine ⟨B,τ,fun L i => ⟨?_,((h L).2 i).2.2⟩⟩
  intro v
  rw [basic]
  exact WithLp.ofLp_injective 2 (((h L).2 i).2.1 v)

theorem energy_on_basis {B : Ends.Bases m} {τ : Ends.Values m}
    (hc : sinh (grid α).η ≠ 0) (h : Lines α φ B τ) :
    ∀ᶠ L in atTop, ∀ i, reduced (Real.cos α) 0 0 φ true L *ᵥ ofLp (liftVector (B L i)) =
      ((energy α φ (liftVector (B L i)) : ℝ):ℂ) • ofLp (liftVector (B L i)) := by
  filter_upwards [eventually_ge_atTop 2] with L hL i
  let w := liftVector (B L i)
  have hw : ‖w‖ = 1 := lift_unit (B L) i
  have hz : cosh (grid α).η = (Real.cos α : ℂ) := by
    rw [coordinates,anisotropy,cosh_mul_I,ofReal_cos]
  have he (v : ℂ) : spinMatrix
      ((U (chain L) (grid α).η 0 v).A + Q.twist φ • (U (chain L) (grid α).η 0 v).D) *ᵥ w.ofLp =
      τ L i v • w.ofLp := by
    have e := (h L i).1 v
    rw [basic] at e
    exact congrArg (ofLp (p:=2)) e
  obtain ⟨E,hE⟩ := periodic_line hc hz hL hw (φ:=φ) (fun u => ⟨_,he u⟩)
  have hu : star w.ofLp ⬝ᵥ w.ofLp = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K,hw]
    simp
  change reduced _ _ _ _ _ L *ᵥ w.ofLp = (energy α φ w : ℂ) • w.ofLp
  rw [energy,hE,dotProduct_smul,hu,smul_eq_mul,mul_one,Complex.ofReal_re]

def prob (α φ coupling : ℝ) (B : Ends.Bases m) (L : ℕ) :=
  boltzmann (fun i => -coupling * energy α φ (liftVector (B L i)))

#print axioms lines
#print axioms energy_on_basis
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
end
