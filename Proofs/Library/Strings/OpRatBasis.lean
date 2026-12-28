import StringsIX.OpRatLines
import StringsIX.OpRatMatrix
import StringsIX.OpRatAnalytic

/-! The rational joint basis is chosen directly at the isotropic point.
The limiting argument applies only to finite matrices. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
open Matrix Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy Filter WithLp
open Ends (Bases Values)
set_option maxHeartbeats 1100000

variable (e : RatEnds) {m : ℕ → ℕ} {L M : ℕ} {x : State L} {τ : ℂ → ℂ} {v : ℂ}

theorem scalar_identity (hv : v.re ≠ 0) (L : ℕ) (τ : ℂ → ℂ) (n : ℕ) :
    e.spec L τ v 0 (n+1) * e.spec L τ v 1 (n+1) -
      e.spec L τ v 0 (n+2) * e.spec L τ v 1 n =
        e.edge L v 0 * e.edge L v (n+1) := by
  unfold spec
  induction n with
  | zero => simp [value_one,value_zero]
  | succ n ih =>
    have hn := e.lower_ne hv L (n+1)
    apply mul_left_cancel₀ hn
    rw [value_step (i:=1) n,value_step (i:=0) (n+1),Nat.one_add,zero_add,
      mul_sub,mul_left_comm _ _ (_ / _),mul_div_cancel₀ _ hn,
      ← mul_assoc _ (_ / _) _,mul_div_cancel₀ _ hn]
    linear_combination e.upper L v (n+1) * ih - e.edge L v 0 * e.balance hv L (n+1)


theorem remainder_action (hv : v.re ≠ 0) (hx : e.Eigen L x τ) :
    op (e.normalizedProduct L M (M+2) (M+2) v) x =
      (e.P L (M+2) τ v - 1) • x := by
  have hn := mul_ne_zero (e.edge_ne hv L 0) (e.edge_ne hv L (M+2))
  have he : e.spec L τ v 0 (M+2) * e.spec L τ v 1 (M+2) -
      e.edge L v 0 * e.edge L v (M+2) = e.spec L τ v 1 (M+1) * e.spec L τ v 0 (M+3) := by
    linear_combination e.scalar_identity hv L τ (M+1)
  rw [P,div_sub_one hn,he]
  exact e.product_action hv hx M (M+2) (M+1)

def AllLevels (B : Bases m) (τ : Values m) : Prop :=
  e.Lines B τ ∧ (∀ᶠ L in atTop, ∀ i,
    reduced 1 e.plus e.minus 0 false L *ᵥ ofLp (liftVector (B L i)) =
      (e.meanEnergy (liftVector (B L i)) : ℂ) • ofLp (liftVector (B L i))) ∧
  ∀ L i, ∀ v : ℂ, v.re ≠ 0 → ∀ n,
    op (e.pMatrix L n v) (liftVector (B L i)) =
      e.P L (n+2) (τ L i) v • liftVector (B L i)

theorem all_levels_of_lines {B : Bases m} {τ : Values m} (hB : e.Lines B τ) :
    e.AllLevels B τ := by
  refine ⟨hB,?_,fun L i _ hv _ => e.matrix_action hv (hB L i).1⟩
  filter_upwards [eventually_ge_atTop 2] with L hL i
  exact e.reduced_action hL (lift_unit (B L) i) (hB L i).1


theorem all_levels (m : ℕ → ℕ) :
    ∃ B : Bases m, ∃ τ : Values m, e.AllLevels B τ := by
  obtain ⟨B,τ,hB⟩ := e.lines m
  exact ⟨B,τ,e.all_levels_of_lines hB⟩

theorem fused_action {B : Bases m} {τ : Values m} (hB : e.Lines B τ)
    (L : ℕ) (i : Sector L (m L)) {v : ℂ} (hv : v.re ≠ 0) (j n : ℕ) :
    op (e.fused L v j n) (liftVector (B L i)) =
      e.spec L (τ L i) v j (n+1) • liftVector (B L i) :=
  e.fused_eigen hv (hB L i).1 j n

theorem physical_action {B : Bases m} {τ : Values m}
    (hr : e.AllLevels B τ) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) :
    ∀ᶠ L in atTop, ∀ i,
      hamiltonian J h (J*e.plus) (J*e.minus) 1 0 false L *ᵥ
        (liftVector (B L i)).ofLp =
      (e.trueEnergy J h B L i : ℂ) • (liftVector (B L i)).ofLp := by
  filter_upwards [hr.2.1] with L hL i
  exact actual_action J h (J*e.plus) (J*e.minus) 1 0 false hJ (B L) i
    (e.meanEnergy (liftVector (B L i))) (by simpa [hJ] using hL i)


theorem sums {B : Bases m} {τ : Values m} (hB : e.Lines B τ) {U : Set ℂ}
    (ho : IsOpen U) (hv : ∀ v ∈ U, v.re ≠ 0)
    (L : ℕ) (i : Sector L (m L)) (M : ℕ) :
    let E := Q.openEnds L (m L) id (fun _ => 1) (τ L i) Complex.I e.plus e.minus
    ∃ c, E.RealSolution c ∧ Dense {v : U |
      let f := e.sample (E.eval c) v
      (∀ j ≤ M+3, f j ≠ 0) ∧
      e.P L (M+2) (τ L i) v = Inversion.normalized f (e.edge L v) (M+2) ∧
      op (e.pMatrix L M v) (liftVector (B L i)) =
        Inversion.normalized f (e.edge L v) (M+2) • liftVector (B L i)} := by
  obtain ⟨c,hq⟩ := (hB L i).2.2
  refine ⟨c,hq,(e.dense_open ho (M+2) hq).mono ?_⟩
  intro w hn
  have hr := hv w w.property
  have he := e.spec_eq hr hq.2.1 hn
  have hp : e.P L (M+2) (τ L i) w =
      Inversion.normalized (e.sample
        ((Q.openEnds L (m L) id (fun _ => 1) (τ L i) Complex.I e.plus e.minus).eval c) w)
        (e.edge L w) (M+2) := by
    rw [P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
    rfl
  exact ⟨hn,hp,by rw [e.matrix_action hr (hB L i).1,hp]⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds.scalar_identity
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds.remainder_action
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds.all_levels
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds.fused_action
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds.physical_action
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds.sums
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
end
