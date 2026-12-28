import StringsIX.PerEigen

/-! Pick a single basis for the sine transfer matrices, the Baxter
solutions, the reduced energy and the full Hamiltonian. All levels
of the fused transfer matrices then act on those same vectors. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion.Spin.MetricForm.Line
open WithLp
open scoped Matrix.Norms.L2Operator ComplexConjugate
set_option maxHeartbeats 1200000

variable {α φ : ℝ} {m : ℕ → ℕ} {L : ℕ} {B : Ends.Bases m} {τ : Ends.Values m}

def energy (α φ : ℝ) (w : State L) :=
  (star w.ofLp ⬝ᵥ reduced (Real.cosh α) 0 0 φ true L *ᵥ w.ofLp).re

def Lines (α φ : ℝ) (B : Ends.Bases m) (τ : Ends.Values m) : Prop :=
  ∀ L i, Eigen α φ (liftVector (B L i)) (τ L i) ∧
    (∀ v, AnalyticAt ℂ (τ L i) v) ∧
    ∃ c, c ≠ 0 ∧ c ∈ closure (Limit.products (m L) I) ∧
      (Q.periodic L (m L) sin cos (τ L i) (grid α).η (Q.twist φ)).RealSolution c

theorem lines (α φ : ℝ) (m : ℕ → ℕ) :
    ∃ B : Ends.Bases m, ∃ τ : Ends.Values m, Lines α φ B τ := by
  choose B τ h using fun L => Limit.periodic_gibbs (l:=chain L) (m L)
    (List.nodup_reverse.mpr (List.nodup_finRange L)) (by simp [chain]) (Or.inr conj_I) α φ
  refine ⟨B,τ,fun L i => ⟨?_,?_⟩⟩
  · intro v
    rw [basic]
    exact WithLp.ofLp_injective 2 (((h L).2 i).2.1 v)
  simpa only [Limit.s_I,Limit.c_I,show (grid α).η = I*α from rfl] using ((h L).2 i).2.2

theorem energy_on_basis (ha : 0 < α) (h : Lines α φ B τ) (hL : 2 ≤ L) (i : Sector L (m L)) :
    reduced (Real.cosh α) 0 0 φ true L *ᵥ ofLp (liftVector (B L i)) =
      ((energy α φ (liftVector (B L i)) : ℝ):ℂ) • ofLp (liftVector (B L i)) := by
  let w := liftVector (B L i)
  have hw : ‖w‖ = 1 := lift_unit (B L) i
  have hc : Limit.s I (I*α) ≠ 0 := by
    rw [Limit.s_I,mul_comm I,sin_mul_I,← ofReal_sinh]
    exact mul_ne_zero (ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr ha.ne')) I_ne_zero
  have hz : Limit.c I (I*α) = (Real.cosh α : ℂ) := by
    rw [Limit.c_I,mul_comm I,cos_mul_I,ofReal_cosh]
  have he (v : ℂ) : spinMatrix (Limit.perFull (chain L) I (I*α) (Q.twist φ) v) *ᵥ w.ofLp =
      τ L i v • w.ofLp := by
    have e := (h L i).1 v
    rw [basic] at e
    exact congrArg (ofLp (p:=2)) e
  obtain ⟨E,hE⟩ := periodic_family hL (fun e => (I_ne_zero e).elim) hc hz hw
    (φ:=φ) (fun u => ⟨_,he u⟩)
  have hu : star w.ofLp ⬝ᵥ w.ofLp = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K,hw]
    simp
  change reduced _ _ _ _ _ L *ᵥ w.ofLp = (energy α φ w : ℂ) • w.ofLp
  rw [energy,hE,dotProduct_smul,hu,smul_eq_mul,mul_one,Complex.ofReal_re]

def Realization (α φ : ℝ) {m : ℕ → ℕ} (B : Ends.Bases m) (τ : Ends.Values m) : Prop :=
  Lines α φ B τ ∧ (∀ L, 2 ≤ L → ∀ i,
    reduced (Real.cosh α) 0 0 φ true L *ᵥ ofLp (liftVector (B L i)) =
      ((energy α φ (liftVector (B L i)) : ℝ):ℂ) • ofLp (liftVector (B L i))) ∧
  ∀ L i, ∀ v : ℂ, Real.sin v.re ≠ 0 → ∀ n,
    op (pMatrix L n (anisotropy α) v φ) (liftVector (B L i)) =
      P α φ L (n+1) (τ L i) v • liftVector (B L i)

theorem realization (ha : 0 < α) (φ : ℝ) (m : ℕ → ℕ) :
    ∃ B : Ends.Bases m, ∃ τ : Ends.Values m, Realization α φ B τ := by
  obtain ⟨B,τ,hB⟩ := lines α φ m
  exact ⟨B,τ,hB,fun _ => energy_on_basis ha hB,fun L i _ hv n => p_eigen hv (hB L i).1 n⟩

def prob (α φ coupling : ℝ) (B : Ends.Bases m) (L : ℕ) :=
  boltzmann (fun i => -coupling * energy α φ (liftVector (B L i)))

def physicalEnergy (α φ J h : ℝ) (B : Ends.Bases m) (L : ℕ) (i : Sector L (m L)) :=
  -(J/2) * energy α φ (liftVector (B L i)) + h*((m L:ℝ)-L/2)

def probabilityH (α φ J h β : ℝ) (B : Ends.Bases m) (L : ℕ) :=
  boltzmann (fun i => -β * physicalEnergy α φ J h B L i)

theorem probabilityH_eq (α φ J h β : ℝ) (B : Ends.Bases m) :
    probabilityH α φ J h β B = prob α φ (-J*β/2) B := by
  funext L
  rw [probabilityH,prob,← boltzmann_shift _ (β*h*((m L:ℝ)-L/2))]
  congr 1
  funext i
  unfold physicalEnergy
  ring

theorem physical_action (hr : Realization α φ B τ) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) :
    ∀ L, 2 ≤ L → ∀ i,
      hamiltonian J h 0 0 (Real.cosh α) φ true L *ᵥ (liftVector (B L i)).ofLp =
        (physicalEnergy α φ J h B L i : ℂ) • (liftVector (B L i)).ofLp := by
  intro L hL i
  exact actual_action J h 0 0 (Real.cosh α) φ true hJ (B L) i _ (by simpa using hr.2.1 L hL i)

/-- The original finite sums, for the very same line that receives
the Gibbs weight. The equality is asserted on simultaneous nonzeros. -/
theorem sums (hB : Realization α φ B τ) (L : ℕ) (i : Sector L (m L)) :
    let E := Q.periodic L (m L) sin cos (τ L i) (grid α).η (Q.twist φ)
    ∃ c, c ≠ 0 ∧ c ∈ closure (Limit.products (m L) I) ∧ E.RealSolution c ∧
      ∀ (M : ℕ) (U : Set ℂ), IsOpen U → (∀ v ∈ U, Real.sin v.re ≠ 0) → Dense {v : U |
      let f := (grid α).sample (E.eval c) v
      let h := edge α φ L v
      (∀ j ≤ M+3, f j ≠ 0) ∧
      P α φ L (M+2) (τ L i) v = Inversion.normalized f h (M+2) ∧
      op (pMatrix L (M+1) (anisotropy α) v φ) (liftVector (B L i)) =
        Inversion.normalized f h (M+2) • liftVector (B L i)} := by
  obtain ⟨c,hnz,hcl,hc⟩ := (hB.1 L i).2.2
  refine ⟨c,hnz,hcl,hc,fun M U ho hv => (dense_samples ho (M+2) hc).mono ?_⟩
  intro v hn
  have hr := hv v v.property
  have he := spec_eq hr hc.2.1 hn
  refine ⟨hn,?_,?_⟩
  · rw [P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
    rfl
  rw [hB.2.2 L i v hr,P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
  rfl

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.lines
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.energy_on_basis
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.realization
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.physical_action
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.probabilityH_eq
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.sums
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig
end
