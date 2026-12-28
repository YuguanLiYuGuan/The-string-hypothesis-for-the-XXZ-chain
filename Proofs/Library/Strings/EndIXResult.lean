import StringsIX.EndIXDecay
import StringsIX.EndIXLimit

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

variable {R m d : ℕ} {W : Q.Weights} {b z Δ : ℝ} {y : ℂ}

open Metric

theorem rat_tail (h : ∀ j y, Good Q.rational (j+1) y →
    Tendsto (fun R => Chain.ratio (model Q.rational) z R (j+1) y b)
      atTop (𝓝 (Z Q.rational z b (j+1) y))) (m : ℕ) :
    Tendsto (fun r : ℝ => Z Q.rational z b (m+1) r) atTop
      (𝓝 (XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ)) :=
  Z_tiny Physical.linear Complex.I_ne_zero (Δ:=1) (by simp [Q.rational]) h
    (Eventually.of_forall fun r => good_real r m) (rational_decay m)

theorem nonzero_linear (h : ∀ j y, Good Q.rational (j+1) y →
    Tendsto (fun R => Chain.ratio (model Q.rational) z R (j+1) y b)
      atTop (𝓝 (Z Q.rational z b (j+1) y))) :
    Nonvanishing Q.rational z b :=
  nonzero_tiny (l:=atTop (α:=ℝ)) (y:=fun r => (r:ℂ)) Physical.linear
    Complex.I_ne_zero (Δ:=1) (by simp [Q.rational]) h
    (fun j => Eventually.of_forall fun r => good_real r j) rational_decay

theorem rat_real (hc : BergamaschiChen (linkTemperature b z 1)) :
    Nonvanishing Q.rational z b ∧ ∀ m : ℕ,
      Tendsto (fun r : ℝ => Z Q.rational z b (m+1) r) atTop
        (𝓝 (XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ)) := by
  have h (j : ℕ) (y : ℂ) (hy : Good Q.rational (j+1) y) :=
    Z_limit Physical.linear Complex.I_ne_zero (b:=b) (z:=z) (by simpa [Q.rational] using hc) hy
  exact ⟨nonzero_linear h,rat_tail h⟩

theorem rat_hot (z : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ b ∈ Set.Ioo (-ρ) ρ,
      (∃ P : Source Q.rational b, P.Z = Z Q.rational z) ∧
      ∀ m : ℕ, Tendsto (fun r : ℝ => Z Q.rational z b (m+1) r) atTop
        (𝓝 (XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ)) := by
  obtain ⟨ρ,hr,h⟩ := exists_window Physical.linear Complex.I_ne_zero z
  refine ⟨ρ,hr,fun b hb => ?_⟩
  have hh (j : ℕ) (y : ℂ) (hy : Good Q.rational (j+1) y) :=
    (h.point hy (in_disk hb)).2.1
  exact ⟨⟨h.source Physical.linear Complex.I_ne_zero (in_disk hb) (nonzero_linear hh),rfl⟩,
    rat_tail hh⟩

#print axioms rat_tail
#print axioms nonzero_linear
#print axioms rat_real
#print axioms rat_hot
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
