import StringsIX.BandIXTerms

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Metric
namespace SeriesEnd
variable {W : Q.Weights} {b z Δ ρ C K x y : ℝ} {a : ℂ} {d n m k l : ℕ}
variable {r : Bool} {P Q : ChainOp} {D F : Square (Fin d) ℂ} {X Y H : JointOp d}

theorem word_support (hp : Word false k P) (hq : Word true k Q) (D : Square (Fin d) ℂ)
    (hk : 0 < k) (Δ : ℝ) :
    ∀ᶠ R in atTop, atom P Q D R ∈ touched (R-1) (link d Δ R) k := by
  filter_upwards [eventually_ge_atTop k] with R hr
  refine ⟨hk,fun i hi h₀ h₁ => ?_⟩
  have hs (j : ℕ) (hj : k ≤ j) (hj' : j+k < R) : Gibbs.Bond.Away (P R * Q R) j := by
    have hl : Gibbs.Bond.Away (P R) j := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [hp.form le_rfl]
      exact left_away hj (by omega)
    have hr' : Gibbs.Bond.Away (Q R) j := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hr
      have hf : pack (Q (m+k)) = pack (rightPart false m k (Q k)) := by
        have ha : pack (Q (m+k)) = pack (Q (k+m)) :=
          congrArg (fun a => pack (Q a)) (Nat.add_comm _ _)
        exact ha.trans ((congrArg pack (hq.form le_rfl m)).trans (cat_rev (Q k) (1:Product.Physical m)))
      rw [eq_of_heq (Sigma.mk.inj_iff.mp hf).2]
      exact right_away (by omega)
    exact fun a b => (hl a b).mul_left (hr' a b)
  exact (comm_ext (Gibbs.Bond.Away.pair_comm (hs i h₀ (by omega))
    (hs (i+1) (by omega) (by omega)) 1 Δ 0)).mul_left (disjoint_factors _ D).symm

theorem Bound.support (h : Bound k X x) (hk : 0 < k) (Δ : ℝ) :
    ∀ᶠ R in atTop, X R ∈ touched (R-1) (link d Δ R) k := by
  induction h with
  | @pure P Q D hp hq hD => exact word_support hp hq D hk Δ
  | zero => exact Eventually.of_forall fun _ => ⟨hk,fun i _ _ _ => Commute.zero_left _⟩
  | add _ _ ih jh =>
    filter_upwards [ih,jh] with R hi hj
    exact ⟨hk,fun i h h₁ h₂ => (hi.2 i h h₁ h₂).add_left (hj.2 i h h₁ h₂)⟩
  | smul z _ ih =>
    filter_upwards [ih] with R hi
    exact ⟨hk,fun i h h₁ h₂ => (hi.2 i h h₁ h₂).smul_left z⟩
  | weaken _ e _ ih =>
    filter_upwards [ih,e] with R hi he
    exact he ▸ hi

#print axioms word_support
#print axioms Bound.support
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
