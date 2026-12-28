import AnnalsGibbs.OVIIIFinal

/-! At open ends the same nonzero samples identify both finite sums
and the two matrix actions. This works for each real Baxter solution
of a given common eigenline, without a simplicity assumption. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Gibbs Gibbs.Bond Q.Generic
set_option maxHeartbeats 850000

variable (e : Ends) {m : ℕ → ℕ} {U : Set ℂ}

theorem sums_of_solution {L N : ℕ} {x : State L} {τ : ℂ → ℂ} {c : Fin (N+1) → ℂ}
    (hx : e.Eigen L x τ)
    (hc : (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).RealSolution c)
    (ho : IsOpen U) (hv : ∀ v ∈ U, v.re ≠ 0) (M : ℕ) :
    Dense {v : U |
      let f := e.sample ((Q.openEnds L N sinh cosh τ e.η e.plus e.minus).eval c) v
      let h := e.edge L v
      (∀ j ≤ M+3, f j ≠ 0) ∧
      e.P L (M+2) τ v = Inversion.normalized f h (M+2) ∧
      e.X L M τ v = F f h 1 (M+2) / h 0 ∧
      op (e.pMatrix L M v) x = Inversion.normalized f h (M+2) • x ∧
      op (lastMatrix L e.η v (e.short M v)) x = (F f h 1 (M+2) / h 0) • x} := by
  -- dense_open applies dense_samples to the polynomial in sinh(w/2)^2.
  apply (e.dense_open ho (M+2) hc).mono
  intro v hn
  have hr := hv v v.property
  have he := e.spec_eq hr hc.2.1 hn
  have hs : e.Hierarchy L (M+2) v := fun i _ k _ => e.full_step hr L i k
  refine ⟨hn,?_,?_,?_,?_⟩
  · rw [P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
    rfl
  · rw [X,he 1 (M+1) (by omega),Nat.one_add]
  · rw [e.matrix_action hr hx,P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
    rfl
  rw [e.short_eigen hr hx hs,X,he 1 (M+1) (by omega),Nat.one_add]

theorem sums {B : Bases m} {τ : Values m} (hB : e.Lines B τ)
    (ho : IsOpen U) (hv : ∀ v ∈ U, v.re ≠ 0) (L : ℕ) (i : Sector L (m L)) (M : ℕ) :
    let E := Q.openEnds L (m L) sinh cosh (τ L i) e.η e.plus e.minus
    ∃ c, E.RealSolution c ∧ Dense {v : U |
      let f := e.sample (E.eval c) v
      let h := e.edge L v
      (∀ j ≤ M+3, f j ≠ 0) ∧
      e.P L (M+2) (τ L i) v = Inversion.normalized f h (M+2) ∧
      e.X L M (τ L i) v = F f h 1 (M+2) / h 0 ∧
      op (e.pMatrix L M v) (liftVector (B L i)) =
        Inversion.normalized f h (M+2) • liftVector (B L i)} := by
  obtain ⟨c,hc⟩ := (hB L i).2.2
  refine ⟨c,hc,(e.sums_of_solution (hB L i).1 hc ho hv M).mono ?_⟩
  intro _ hz
  exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1⟩

#print axioms sums_of_solution
#print axioms sums
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
