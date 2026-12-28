import CutActual
import AnnalsGibbs.GibbsMiddle

/-! thermal/03_gibbs.tex:6–25, a bounded number of removed bonds.
A binary partition uses the actual site relabelling of Product.join.
An internal vertex removes one bond. The leaf lengths are arbitrary.
All constants are independent of the positions and of the twist. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Matrix Product Gibbs Gibbs.Bond
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000

/-- true gives a normalized state, false the matrix exponential. -/
def thermalMatrix (u : Bool) {n : ℕ} (H : Physical n) : Physical n :=
  if u then state H else NormedSpace.exp H

/-- A product of k+1 adjacent free-end Gibbs matrices on n sites. -/
inductive FreePieces (b z Δ : ℝ) (u : Bool) : (n k : ℕ) → Physical n → Prop
  | whole (n : ℕ) : FreePieces b z Δ u n 0 (thermalMatrix u (freeExponent b z Δ n))
  | cut {n d k l : ℕ} {A : Physical n} {B : Physical d} (o : Bool)
      (left : FreePieces b z Δ u n k A) (right : FreePieces b z Δ u d l B) :
      FreePieces b z Δ u (n+d) (1+(k+l)) (join o A B)

private def pieceCost (u : Bool) (B : ℝ) :=
  let c := ((Real.exp (uniformCost B / 2))^2)^2
  if u then c^2 else c

private theorem pieceCost_pos (u : Bool) (B : ℝ) : 0 < pieceCost u B := by
  cases u <;> simp only [pieceCost, Bool.false_eq_true, ite_true, ite_false] <;> positivity

private theorem thermal_pos (b z Δ : ℝ) (u : Bool) (n : ℕ) :
    0 ≤ thermalMatrix u (freeExponent b z Δ n) := by
  cases u
  · exact (free_self b z Δ n).exp_nonneg
  · exact state_pos (free_self b z Δ n)

private theorem join_scale {n d : ℕ} (o : Bool) (A : Physical n) (B : Physical d) (c v : ℂ) :
    join o (c • A) (v • B) = (c*v) • join o A B := by
  ext i j
  simp [join]
  ring

private theorem free_join_order {b z Δ B : ℝ} (u o : Bool) (n d : ℕ)
    (hB : bound b z Δ 0 0 ≤ B) :
    let E i := thermalMatrix u (freeExponent b z Δ i)
    E (n+d) ≤ (pieceCost u B : ℂ) • join o (E n) (E d) ∧
    join o (E n) (E d) ≤ (pieceCost u B : ℂ) • E (n+d) := by
  cases u
  · have h := xxz_unnormalized b z Δ 0 0 0 false o n d hB
    rw [free_ends] at h
    exact h
  · have h := xxz_order b z Δ 0 0 0 false o n d hB
    rw [free_ends] at h
    exact h

private theorem free_tree {b z Δ B : ℝ} {u : Bool} {n k : ℕ} {X : Physical n}
    (hB : bound b z Δ 0 0 ≤ B) (h : FreePieces b z Δ u n k X) :
    let C := (pieceCost u B : ℂ)
    let E := thermalMatrix u (freeExponent b z Δ n)
    0 ≤ X ∧ E ≤ C^k • X ∧ X ≤ C^k • E := by
  let C := (pieceCost u B : ℂ)
  have hc : 0 ≤ C := by have := pieceCost_pos u B; unfold C; positivity
  induction h with
  | whole n =>
    simp only [pow_zero,one_smul,le_refl,and_true]
    exact thermal_pos b z Δ u n
  | @cut n d k l A D o _ _ il ir =>
    obtain ⟨ha,ha₁,ha₂⟩ := il
    obtain ⟨hd,hd₁,hd₂⟩ := ir
    obtain ⟨h₁,h₂⟩ := free_join_order u o n d hB
    have hF := join_mono o (thermal_pos b z Δ u n) (thermal_pos b z Δ u d) ha₁ hd₁
    have hG := join_mono o ha hd ha₂ hd₂
    rw [join_scale,← pow_add] at hF hG
    refine ⟨join_pos o ha hd,?_,?_⟩
    · have hle := h₁.trans (smul_le_smul_of_nonneg_left hF hc)
      rw [smul_smul,← pow_succ'] at hle
      rw [Nat.add_comm 1]
      exact hle
    · have hle := hG.trans (smul_le_smul_of_nonneg_left h₂ (pow_nonneg hc (k+l)))
      rw [smul_smul,← pow_succ] at hle
      rw [Nat.add_comm 1]
      exact hle

private def endsCost (u : Bool) (B : ℝ) :=
  let c := (Real.exp (uniformCost B / 2))^2
  if u then c^2 else c

private theorem ends_order {b z Δ gL gR B : ℝ} (hb : bound b z Δ gL gR ≤ B)
    (φ : ℝ) (periodic u : Bool) (n : ℕ) :
    let H := thermalMatrix u (exponent b z Δ gL gR φ periodic n)
    let F := thermalMatrix u (freeExponent b z Δ n)
    H ≤ (endsCost u B : ℂ) • F ∧ F ≤ (endsCost u B : ℂ) • H := by
  have hs := exponent_self b z Δ gL gR φ periodic n
  have hf := free_self b z Δ n
  have hr := relative_single (boundary_local b z Δ gL gR φ periodic n hb)
  cases u
  · obtain ⟨U,V,hu,hv,hU,hV⟩ := hr
    have h := And.intro (factor_bound hu hU) (factor_bound hv hV)
    rw [half_sq hs,half_sq hf] at h
    exact h
  · exact relative_bound (half_sq hs) (half_sq hf) (partition_pos hs) (partition_pos hf) hr

/-- The comparison before and after normalization, for arbitrary
partitions, all end fields within the bound B, and any twist.
There is one factor for the change of ends and one per removed bond. -/
theorem gibbs_many_cuts (B : ℝ) (u : Bool) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b z Δ gL gR φ : ℝ, bound b z Δ gL gR ≤ B →
      ∀ (periodic : Bool) (n k : ℕ) (X : Physical n), FreePieces b z Δ u n k X →
        let H := thermalMatrix u (exponent b z Δ gL gR φ periodic n)
        H ≤ ((c*C^k:ℝ):ℂ) • X ∧ X ≤ ((c*C^k:ℝ):ℂ) • H := by
  have hp := pieceCost_pos u B
  have he : 0 < endsCost u B := by cases u <;> simp [endsCost] <;> positivity
  refine ⟨_,_,he,hp,?_⟩
  intro b z Δ gL gR φ hb periodic n k X hX H
  have hb₀ : bound b z Δ 0 0 ≤ B := by
    simpa [bound] using (le_bound b z Δ gL gR).trans hb
  obtain ⟨_,h₁,h₂⟩ := free_tree hb₀ hX
  obtain ⟨h₃,h₄⟩ := ends_order hb φ periodic u n
  constructor
  · simpa only [Complex.ofReal_mul,Complex.ofReal_pow,smul_smul] using
      h₃.trans (smul_le_smul_of_nonneg_left h₁ (by positivity))
  · have hle := h₂.trans (smul_le_smul_of_nonneg_left h₄
      (show 0 ≤ (pieceCost u B:ℂ)^k by positivity))
    rw [smul_smul,mul_comm] at hle
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow] using hle

#print axioms gibbs_many_cuts
end XXZ.AnnalsGibbs.Original
end
