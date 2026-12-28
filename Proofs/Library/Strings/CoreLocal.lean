import StringsIX.CoreSign
import StringsIX.CoreWord

/-! Local returns in the actual center derivative. The two single-site
matrices cost a constant. All sites between them lie in the last quotient.
The estimates are simultaneous in length on a neighbourhood of the field. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Filter hiding join
variable {S : Product.State} {B C K : ℝ}


open Centered
variable {r a : Bool} {b z Δ w D γ : ℝ}

theorem site_bound {ι : Type} [Finite ι] (X : ι → Physical 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ i, ‖X i‖ ≤ D := by
  obtain ⟨K,hK⟩ := (Set.finite_range (fun i => ‖X i‖)).bddAbove
  exact ⟨|K|+1,by positivity,fun i =>
    (hK (Set.mem_range_self i)).trans ((le_abs_self K).trans (by linarith))⟩

theorem excursion (hB : 0 < B) (hk : 0 ≤ K)
    (h : Cut (rootAt b w Δ) K)
    (hD : 0 < D)
    (hp : ∀ i, ‖c.depart a r i‖ ≤ D)
    (ht : ∀ i, ‖c.arrive a r i‖ ≤ D)
    (hi : ∀ i j, Control (rootAt b w Δ) (c.coreRow (order r n) i j) B C)
    (hC : 0 ≤ C) :
    Control (rootAt b w Δ) (c.localOps r a (n+1))
      (Fintype.card c.Core * (Fintype.card c.Core * (D * B * D)))
      (Fintype.card c.Core * (Fintype.card c.Core * (√K * (√K * D * C) * D))) := by
  unfold localOps
  rw [Nat.add_comm n 1]
  apply remove_sign
  rw [c.split_E]
  refine Control.sum (by positivity) fun j => Control.sum (by positivity) fun i => ?_
  exact ((Control.of_norm (ht j)).attach (hi i j) hk h r).attach (Control.of_norm (hp i)) hk h r

theorem uniform_returns (h : c.strip) (r a : Bool) (b z Δ : ℝ) :
    ∃ T γ : ℝ, 0 < T ∧ 0 < γ ∧
      ∀ᶠ w in 𝓝 z, LocalReturns (freeExponent b w Δ) (c.localOps r a) T γ := by
  obtain ⟨B,δ,hB,hδ,hb⟩ := interior_bounds h b z Δ
  obtain ⟨J,hJ⟩ := field_bound b z Δ
  obtain ⟨D',hD',hp⟩ := site_bound (c.depart a r)
  obtain ⟨D'',hD'',ht⟩ := site_bound (c.arrive a r)
  let D := D'+D''
  let K := cutConstant J
  have hD : 0 < D := add_pos hD' hD''
  have hK : 0 < K := cutConstant_pos J
  let q : ℝ := Fintype.card c.Core
  let t := q*(q*(D*B*D))
  let v := q*(q*(√K*(√K*D*B)*D))*Real.exp δ
  let X := c.localOps r a 0
  let T := 1+‖X‖+t+v
  have ht' : 0 ≤ t := by unfold t q; positivity
  have hv : 0 ≤ v := by unfold v q; positivity
  have hT : 0 < T := by unfold T; positivity
  refine ⟨T,δ,hT,hδ,?_⟩
  filter_upwards [hb,hJ] with w hw hj
  have H (k : ℕ) : Control (rootAt b w Δ) (c.localOps r a k) T (T*Real.exp (-δ*k)) := by
    cases k with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
      exact Control.of_norm (show ‖X‖ ≤ T by unfold T; linarith)
    | succ k =>
      have hi (i j : c.Core) : Control (rootAt b w Δ) (c.coreRow (order r k) i j)
          B (B * Real.exp (-δ*k)) := by
        have he := hw k r i j
        exact ⟨he.1,(le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans he.2,
          (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans he.2⟩
      have H₀ := excursion (r:=r) (a:=a) hB hK.le (xxz_cut hj) hD
        (fun i => (hp i).trans (le_add_of_nonneg_right hD''.le))
        (fun i => (ht i).trans (le_add_of_nonneg_left hD'.le)) hi (by positivity)
      refine H₀.mono (show t ≤ T by unfold T; linarith [norm_nonneg X]) ?_
      refine le_trans (b:=v * Real.exp (-δ*(k+1:ℕ))) ?_
        (mul_le_mul_of_nonneg_right (show v ≤ T by unfold T; linarith [norm_nonneg X])
          (Real.exp_pos _).le)
      unfold v q
      rw [mul_assoc _ (Real.exp δ),← Real.exp_add,Nat.cast_succ,
        show δ + -δ * (↑k + 1) = -δ*k by ring]
      exact le_of_eq (by ring)
  exact ⟨c.local_charge r a,fun k => (H k).op,fun k => (H k).forward,fun k => (H k).backward⟩

#print axioms excursion
#print axioms uniform_returns
end XXZ.StringsIX.Resonance.Model
end
