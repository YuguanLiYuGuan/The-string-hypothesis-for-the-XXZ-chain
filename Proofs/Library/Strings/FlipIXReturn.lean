import StringsIX.FlipIXGibbs
import StringsIX.CoreBulk

/-! Spin reversal on each translated return operator. At every volume
the central insertions agree at opposite fields. The function equality
holds term by term before taking the bulk limit or summing over length. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product Centered Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 590000
variable {n l : ℕ}

theorem reverse_one (x y : Bits n) :
    (1 : Physical n) (invertBits x) (invertBits y) = (1 : Physical n) x y := by
  exact congrArg (fun A : Physical n => A x y) (map_one (reversal n))

theorem invert_segment (π : Equiv.Perm (Fin n)) (x : Bits n) (i l : ℕ) (h : i+l ≤ n) :
    segment π (invertBits x) i l h = invertBits (segment π x i l h) := rfl

theorem reversal_atSites (π : Equiv.Perm (Fin n)) (i : ℕ) (A : Physical l) :
    reversal n (atSites π i A) = atSites π i (reversal l A) := by
  by_cases h : i+l ≤ n
  · ext x y
    have hp := reverse_one (segment π x 0 i (by omega)) (segment π y 0 i (by omega))
    have ht := reverse_one (segment π x (i+l) (n-(i+l)) (by omega))
      (segment π y (i+l) (n-(i+l)) (by omega))
    have hm : A (segment π (invertBits x) i l h) (segment π (invertBits y) i l h) =
        reversal l A (segment π x i l h) (segment π y i l h) := rfl
    rw [reversal_entry,atSites,atSites,dite_eq_left h,dite_eq_left h,Matrix.of_apply,Matrix.of_apply]
    exact congrArg₂ (fun u v : ℂ => u*v) (congrArg₂ (fun u v : ℂ => u*v) hp hm) ht
  simp only [atSites,dite_eq_right h,map_zero]

variable (c : Model)

theorem reversal_O (a : Bool) (n : ℕ) : reversal n (c.O a n) = c.O (!a) n := by
  ext x y
  rw [reversal_entry]
  simpa only [Bool.not_not] using c.O_invert (!a) x y

theorem reversal_returnOp (a : Bool) (π : Equiv.Perm (Fin n)) :
    reversal n (c.returnOp a π) = c.returnOp (!a) π := by
  simp only [returnOp_lengths,map_sum,reversal_atSites,c.reversal_O]

theorem reversal_array (r a : Bool) (n k : ℕ) (i : Fin (n-k)) :
    reversal n (c.array r a n k i) = c.array r (!a) n k i := by
  unfold array
  rw [reversal_atSites,c.reversal_O]

theorem spin_O_mean (a : Bool) (n : ℕ) (b z Δ : ℝ) :
    mean (freeExponent b z Δ n) (c.O a n) =
      mean (freeExponent b (-z) Δ n) (c.O (!a) n) := by
  rw [reversal_mean b z,c.reversal_O]

theorem spin_returnOp_mean (a : Bool) (π : Equiv.Perm (Fin n)) (b z Δ : ℝ) :
    mean (freeExponent b z Δ n) (c.returnOp a π) =
      mean (freeExponent b (-z) Δ n) (c.returnOp (!a) π) := by
  rw [reversal_mean b z,c.reversal_returnOp]

theorem spin_array_mean (r a : Bool) (b z Δ : ℝ) (n k : ℕ) (i : Fin (n-k)) :
    mean (freeExponent b z Δ n) (c.array r a n k i) =
      mean (freeExponent b (-z) Δ n) (c.array r (!a) n k i) := by
  rw [reversal_mean b z,c.reversal_array]

theorem spin_central (r a : Bool) (b z Δ : ℝ) (k : ℕ) :
    central (freeExponent b z Δ) (c.array r a) k =
      central (freeExponent b (-z) Δ) (c.array r (!a)) k := by
  funext N
  exact c.spin_array_mean r a b z Δ _ k _

theorem spin_bulkMean (r a : Bool) (b z Δ : ℝ) :
    bulkMean (freeExponent b z Δ) (c.array r a) =
      bulkMean (freeExponent b (-z) Δ) (c.array r (!a)) := by
  funext k
  rw [bulkMean,bulkMean,c.spin_central r a b z Δ]

theorem spin_localSeries (a : Bool) (b z Δ : ℝ) :
    c.localSeries a b z Δ = c.localSeries (!a) b (-z) Δ :=
  c.spin_bulkMean false a b z Δ

theorem spin_mu (a : Bool) (b z Δ : ℝ) :
    c.mu a b z Δ = c.mu (!a) b (-z) Δ := by
  rw [mu,mu,c.spin_localSeries a b z Δ]

theorem mu_s_eq_mu_zero (b z Δ : ℝ) : c.mu true b z Δ = c.mu false b (-z) Δ :=
  c.spin_mu true b z Δ

theorem mu_zero_field (b Δ : ℝ) : c.mu true b 0 Δ = c.mu false b 0 Δ := by
  simpa only [neg_zero] using c.mu_s_eq_mu_zero b 0 Δ

#print axioms XXZ.StringsIX.Resonance.Model.reversal_atSites
#print axioms XXZ.StringsIX.Resonance.Model.reversal_O
#print axioms XXZ.StringsIX.Resonance.Model.reversal_returnOp
#print axioms XXZ.StringsIX.Resonance.Model.reversal_array
#print axioms XXZ.StringsIX.Resonance.Model.spin_array_mean
#print axioms XXZ.StringsIX.Resonance.Model.spin_central
#print axioms XXZ.StringsIX.Resonance.Model.spin_localSeries
#print axioms XXZ.StringsIX.Resonance.Model.mu_s_eq_mu_zero
#print axioms XXZ.StringsIX.Resonance.Model.mu_zero_field
end XXZ.StringsIX.Resonance.Model
end
