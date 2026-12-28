import AnnalsGibbs.LimitVIIBranch
import AnnalsGibbs.LimitVIIClosure

/-! Lemma 2.1 for homogeneous trigonometric and rational transfer
matrices in every particle sector. Here a denotes the real number
such that η = i a. The rational convention fixes a = 1. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
set_option maxHeartbeats 850000
variable {L M : ℕ} {l : List (Fin L)}
open WithLp

variable {z : ℂ} {τ : ℂ → ℂ} {v : Sector L M → ℂ}

theorem periodic_Q (hl : l.Nodup) (hall : ∀ i, i ∈ l) (hz : conj z = z ∨ conj z = -z)
    (a φ : ℝ) (hv : v ≠ 0) (ht : ∀ u, periodicTransfer M l z a φ u *ᵥ v = τ u • v) :
    ∃ q, q ≠ 0 ∧ q ∈ closure (products M z) ∧
      (Q.periodic L M (s z) (c z) τ (I*a) (twist φ)).RealSolution q := by
  obtain ⟨q,hq⟩ := (per_line hl hall hz a φ hv ht).solution
  refine ⟨q,?_,products_closure z _,hq⟩
  intro he
  apply hq.1
  funext w
  simp [Equation.eval,he]

theorem open_Q (hl : l.Nodup) (hall : ∀ i, i ∈ l) (hz : conj z = z ∨ conj z = -z)
    (a g h : ℝ) (hv : v ≠ 0) (ht : ∀ u, openTransfer M l z a g h u *ᵥ v = τ u • v) :
    ∃ q, (Q.openEnds L M (s z) (c z) τ (I*a) g h).RealSolution q :=
  (op_line hl hall hz a g h hv ht).solution

theorem trig_periodic (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (a φ : ℝ) (hv : v ≠ 0) (ht : ∀ u, periodicTransfer M l I a φ u *ᵥ v = τ u • v) :
    ∃ q, q ≠ 0 ∧ q ∈ closure (products M I) ∧
      (Q.periodic L M sin cos τ (I*a) (twist φ)).RealSolution q := by
  simpa only [s_I,c_I] using periodic_Q hl hall (Or.inr conj_I) a φ hv ht

theorem trig_open (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (a g h : ℝ) (hv : v ≠ 0) (ht : ∀ u, openTransfer M l I a g h u *ᵥ v = τ u • v) :
    ∃ q, (Q.openEnds L M sin cos τ (I*a) g h).RealSolution q := by
  simpa only [s_I,c_I] using open_Q hl hall (Or.inr conj_I) a g h hv ht

theorem rat_periodic (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (φ : ℝ) (hv : v ≠ 0) (ht : ∀ u, periodicTransfer M l 0 1 φ u *ᵥ v = τ u • v) :
    ∃ q, q ≠ 0 ∧ q ∈ closure (products M 0) ∧
      (Q.periodic L M id (fun _ => 1) τ I (twist φ)).RealSolution q := by
  simpa only [s_zero,c_zero,ofReal_one,mul_one] using
    periodic_Q hl hall (z := 0) (Or.inl (map_zero _)) 1 φ hv ht

theorem rat_open (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (g h : ℝ) (hv : v ≠ 0) (ht : ∀ u, openTransfer M l 0 1 g h u *ᵥ v = τ u • v) :
    ∃ q, (Q.openEnds L M id (fun _ => 1) τ I g h).RealSolution q := by
  simpa only [s_zero,c_zero,ofReal_one,mul_one] using
    open_Q hl hall (z := 0) (Or.inl (map_zero _)) 1 g h hv ht

theorem periodic_basis_Q (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : conj z = z ∨ conj z = -z) (a φ : ℝ) :
    ∃ (B : OrthonormalBasis (Sector L M) ℂ (EuclideanSpace ℂ (Sector L M)))
      (τ : Sector L M → ℂ → ℂ), ∀ i,
      (∀ u, periodicTransfer M l z a φ u *ᵥ (B i).ofLp = τ i u • (B i).ofLp) ∧
      (∀ u, AnalyticAt ℂ (τ i) u) ∧
      ∃ q, q ≠ 0 ∧ q ∈ closure (products M z) ∧
        (Q.periodic L M (s z) (c z) (τ i) (I*a) (twist φ)).RealSolution q := by
  have ha (u : ℂ) : ∃ v w,
      (periodicTransfer M l z a φ u)ᴴ = (w : ℂ) • periodicTransfer M l z a φ v := by
    refine ⟨conj u - I*a,(twist φ)⁻¹,?_⟩
    simpa [periodicTransfer] using per_adjoint M hl hz a φ (conj u - I*a)
  obtain ⟨B,f,hf⟩ := Open.joint_adjoint_basis (periodicTransfer M l z a φ)
    (per_commute M hl hall z (I*a) (twist φ)) ha
  refine ⟨B,f,fun i => ?_⟩
  have hn : (B i).ofLp ≠ 0 := (ofLp_eq_zero 2).ne.mpr (B.orthonormal.ne_zero i)
  have he := fun u => hf u i
  exact ⟨he,Open.analytic_joint_eigenvalue hn he (per_u l z (I*a) (twist φ)),
    periodic_Q hl hall hz a φ hn he⟩

theorem open_basis_Q (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : conj z = z ∨ conj z = -z) (a g h : ℝ) :
    ∃ (B : OrthonormalBasis (Sector L M) ℂ (EuclideanSpace ℂ (Sector L M)))
      (τ : Sector L M → ℂ → ℂ), ∀ i,
      (∀ u, openTransfer M l z a g h u *ᵥ (B i).ofLp = τ i u • (B i).ofLp) ∧
      (∀ u, AnalyticAt ℂ (τ i) u) ∧
      ∃ q, (Q.openEnds L M (s z) (c z) (τ i) (I*a) g h).RealSolution q := by
  let p := ratio z a g
  let q := ratio z a h
  have ha (u : ℂ) : ∃ v w,
      (openTransfer M l z a g h u)ᴴ = (w : ℂ) • openTransfer M l z a g h v := by
    refine ⟨conj u - I*a,1,?_⟩
    have he : conj (I*a) = -(I*a) := by simp
    rw [one_smul,openTransfer,
      ← op_adjoint M hl hz he (ratio_conj hz a g) (ratio_conj hz a h) u,
      conjTranspose_conjTranspose]
  obtain ⟨B,f,hf⟩ := Open.joint_adjoint_basis (openTransfer M l z a g h)
    (op_commute M hl hall z (I*a) p q) ha
  refine ⟨B,f,fun i => ?_⟩
  have hn : (B i).ofLp ≠ 0 := (ofLp_eq_zero 2).ne.mpr (B.orthonormal.ne_zero i)
  have he := fun u => hf u i
  exact ⟨he,Open.analytic_joint_eigenvalue hn he (op_u l z (I*a) p q),
    open_Q hl hall hz a g h hn he⟩

#print axioms periodic_Q
#print axioms open_Q
#print axioms trig_periodic
#print axioms trig_open
#print axioms rat_periodic
#print axioms rat_open
#print axioms periodic_basis_Q
#print axioms open_basis_Q
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
end
