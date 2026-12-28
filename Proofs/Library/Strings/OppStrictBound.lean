import StringsIX.OppStrictNorm

/-! Operator bounds uniform on each spectral neighbourhood. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 1600000
open Gibbs.Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
variable {c : Model} {b z Δ B C : ℝ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

open Prob Inversion.Reorder Inversion.Reorder.Fusion Inversion.Reorder.Fusion.Selection
open Spin.MetricForm Spin.MetricForm.Line Model
variable {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
variable {M : ℕ} {phaseBit : Bool} {t x y : ℝ}


variable {R D W : ℝ} {u η : ℂ} {L : ℕ}

theorem insertion_bound (h : BothBounds M η u R D) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (w : Terms M M → ℂ → ℂ) (α : Terms M M)
    (hw : ‖w α 0‖ + ‖deriv (w α) 0‖ ≤ W) (hL : 1 ≤ L) :
    ‖insertion L η u (Spin.scalar M η u) 0 w α‖ ≤
      (W*(R*R) + W*(D*R + R*D)) * L := by
  have hw₀ : ‖w α 0‖ ≤ W := (le_add_of_nonneg_right (norm_nonneg _)).trans hw
  have hw' : ‖deriv (w α) 0‖ ≤ W := (le_add_of_nonneg_left (norm_nonneg _)).trans hw
  have hW : 0 ≤ W := (norm_nonneg _).trans hw₀
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  unfold insertion
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  apply add_le_add
  · refine (norm_smul_le _ _).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg hW (mul_nonneg hR hR)) hL')
    exact mul_le_mul hw' ((norm_mul_le _ _).trans (mul_le_mul
      (h.1 true _ _ _) (h.1 false _ _ _) (norm_nonneg _) hR)) (norm_nonneg _) hW
  · refine (norm_smul_le _ _).trans ?_
    rw [mul_assoc W, add_mul, show D * R * (L:ℝ) = D * L * R by ring, mul_assoc R]
    refine mul_le_mul hw₀ ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hW
    · exact (norm_mul_le _ _).trans (mul_le_mul (h.2 true _ _ _) (h.1 false _ _ _)
        (norm_nonneg _) (by positivity))
    · exact (norm_mul_le _ _).trans (mul_le_mul (h.1 true _ _ _) (h.2 false _ _ _)
        (norm_nonneg _) hR)

theorem open_bound (hn : Complex.sinh (Complex.I*t) ≠ 0) (hu : u.re ≠ 0)
    (h : BothBounds M (anisotropy t) u R D) (hR : 0 ≤ R) (hD : 0 ≤ D) {a g : ℝ}
    (hw : ∀ α, ‖edgeWeight (Ends.mk t a g) M u α 0‖ +
      ‖deriv (edgeWeight (Ends.mk t a g) M u α) 0‖ ≤ W) (hL : 1 ≤ L) :
    ‖residual false M L t a g u 0‖ ≤
      (∑ _ : Terms M M, (W*(R*R) + W*(D*R + R*D))) * L := by
  rw [open_error hn hu, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => insertion_bound h hR hD _ i (hw i) hL)

theorem periodic_bound (h : BothBounds M (anisotropy t) u R D) (a g : ℝ) (L : ℕ) :
    ‖residual true M L t a g u 0‖ ≤
      (∑ i, ‖twistW M a i‖ * D) * L := by
  rw [periodic_error, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_assoc]
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h.2 false i i L) (norm_nonneg _))

def weightDer (per : Bool) (M L : ℕ) (t a g : ℝ) (τ : ℂ → ℂ) (v : ℂ) :=
  deriv (General.value per (M+1) L t a g (Twisted.start M t v) τ) 0 / (mult per * L)

theorem value_le {v : ℂ} {a g : ℝ}
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (hv : (Twisted.start M t v).re ≠ 0)
    (hf : Fixed periodic L (m L) t a g (V L) (f L) (q L)) (i : Sector L (m L))
    (h : ‖residual periodic (M+1) L t a g (Twisted.start M t v) 0‖ ≤ B * L)
    (hb : 0 ≤ B) :
    ‖weightDer periodic M L t a g (f L i) v‖ ≤ B := by
  by_cases h₀ : L = 0
  · simpa only [weightDer,h₀,Nat.cast_zero,mul_zero,div_zero,norm_zero] using hb
  let T := residual periodic (M+1) L t a g (Twisted.start M t v) 0
  let e := deriv (General.value periodic (M+1) L t a g (Twisted.start M t v) (f L i)) 0
  have he := residual_action hn hv hf (M+1) i 0
  simp only [mul_zero,zero_mul,sub_zero] at he
  have hh : ‖e‖ ≤ B * L :=
    Inversion.eigen_bound (P:=Reorder.op T) (lift_unit (spinBasis (V L)) i)
      (congrArg (WithLp.toLp 2) he) ((Reorder.norm_op T).le.trans h)
  have hm : 1 ≤ ‖mult periodic‖ := by cases periodic <;> norm_num [mult]
  rw [weightDer,norm_div,norm_mul,Complex.norm_natCast,div_le_iff₀
    (mul_pos (by linarith : 0 < ‖mult periodic‖) (by positivity))]
  exact hh.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hm) hb)

#print axioms open_bound
#print axioms periodic_bound
#print axioms value_le
end XXZ.StringsIX.Resonance.Opp.General
end
