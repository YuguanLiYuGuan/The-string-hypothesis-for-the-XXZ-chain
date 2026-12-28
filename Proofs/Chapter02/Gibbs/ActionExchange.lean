import AnnalsGibbs.ActionRTT

/-! Two diagonal entries have the same exchange law with opposite
values of the shift. B is the normalized off-diagonal entry. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
variable {L : ℕ}

variable {l : List (Fin L)} {η u v : ℂ} (hl : l.Nodup) (he : sinh η ≠ 0)
  (θ : Fin L → ℂ)

def F (η x : ℂ) := sinh (x-η)/sinh x
def G (η x : ℂ) := sinh η/sinh x

theorem div_law {e x : ℂ} (hx : sinh x ≠ 0) {X Y Z : Op L}
    (h : sinh x • X = sinh (x-e) • Y + sinh e • Z) :
    X = F e x • Y + G e x • Z := by
  apply smul_right_injective _ hx
  dsimp only
  rw [h,smul_add,smul_smul,smul_smul,F,G,mul_div_cancel₀ _ hx,mul_div_cancel₀ _ hx]

include hl he
theorem AB (h : sinh (u-v) ≠ 0) :
    (U l η θ u).A * (U l η θ v).B =
      F η (u-v) • ((U l η θ v).B * (U l η θ u).A) +
      G η (u-v) • ((U l η θ u).B * (U l η θ v).A) := by
  have k := chain_RTT hl η θ v u false false true false
  simp [R,T,Block.full] at k
  rw [show v-u+η = -(u-v-η) by ring,show v-u = -(u-v) by ring,
    sinh_neg,sinh_neg,neg_smul,neg_smul] at k
  apply div_law h
  apply smul_right_injective _ he
  dsimp only
  rw [smul_add,smul_comm (sinh η) (sinh (u-v)),smul_comm (sinh η) (sinh (u-v-η))]
  rw [neg_eq_iff_eq_neg,neg_add,neg_neg,← sub_eq_add_neg,eq_sub_iff_add_eq] at k
  exact k.symm

theorem DB (h : sinh (u-v) ≠ 0) :
    (U l η θ u).D * (U l η θ v).B =
      F (-η) (u-v) • ((U l η θ v).B * (U l η θ u).D) +
      G (-η) (u-v) • ((U l η θ u).B * (U l η θ v).D) := by
  have k := chain_RTT hl η θ u v true false true true
  simp [R,T,Block.full] at k
  apply div_law h
  apply smul_right_injective _ he
  dsimp only
  rw [sub_neg_eq_add,sinh_neg,neg_smul,smul_add,smul_neg,smul_comm (sinh η) (sinh (u-v)),
    smul_comm (sinh η) (sinh (u-v+η)),← sub_eq_add_neg,eq_sub_iff_add_eq]
  exact k

theorem BB_regular (h : sinh (u-v+η) ≠ 0) :
    Commute (U l η θ u).B (U l η θ v).B := by
  have k := chain_RTT hl η θ u v false false true true
  simp [R,T,Block.full] at k
  exact smul_right_injective _ he (smul_right_injective _ he (smul_right_injective _ h k))

theorem BB (u v : ℂ) : Commute (U l η θ u).B (U l η θ v).B := by
  by_cases h : sinh (u-v+η) ≠ 0
  · exact BB_regular hl he θ h
  push Not at h
  have hc : cosh (u-v+η) ≠ 0 := by
    intro hk
    have hh := cosh_sq_sub_sinh_sq (u-v+η)
    simp [hk,h] at hh
  have ht : ContinuousAt (fun t : ℂ => (U l η θ (u+t)).B) 0 :=
    ((Block.ContinuousEntries.ends (a := fun _ : ℂ => 1) (d := fun _ => 1)
      continuousAt_const continuousAt_const).row (η := fun _ => η) continuousAt_const
      (w := fun t j => u+t-θ j) (fun _ => (continuousAt_const.add continuousAt_id).sub
        continuousAt_const) l).b
  have hi : ∀ᶠ t in 𝓝[≠] (0:ℂ), sinh (u+t-v+η) ≠ 0 := by
    filter_upwards [((hasDerivAt_sinh _).tendsto_slope_zero.eventually_ne hc)] with t ht'
    intro hh
    rw [show u+t-v+η = u-v+η+t by ring] at hh
    simp [hh,h] at ht'
  have hh := tendsto_nhds_unique_of_eventuallyEq
    ((ht.mul (continuousAt_const (y := (U l η θ v).B))).continuousWithinAt
      (s := ({0} : Set ℂ)ᶜ))
    (((continuousAt_const (y := (U l η θ v).B)).mul ht).continuousWithinAt
      (s := ({0} : Set ℂ)ᶜ))
    (hi.mono fun _ h' => (BB_regular hl he θ h').eq)
  simpa [Commute,SemiconjBy] using hh

#print axioms AB
#print axioms DB
#print axioms BB
end XXZ.AnnalsGibbs.Q.Generic.ABA
end
