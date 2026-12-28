import FnCountIntervals
import ManyCuts
import AnnalsGibbs.GibbsMiddle

/-! thermal/03_gibbs.tex:6–25, a bounded number of removed bonds.
A binary partition uses the actual site relabelling of Product.join.
An internal vertex removes one bond. The leaf lengths are arbitrary.
All constants are independent of the positions and of the twist. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Growth
open Matrix Product Gibbs Gibbs.Bond
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000

private def pieceCost (u : Bool) (B : ℝ) :=
  let c := (Real.exp (total 4 8 B (B+B) / 2))^2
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

private theorem compare_join {b z Δ gL gR B : ℝ} (u o : Bool) (n d : ℕ)
    (hB : bound b z Δ gL gR ≤ B) (φ : ℝ) (periodic : Bool) :
    let H := thermalMatrix u (exponent b z Δ gL gR φ periodic (n+d))
    let E i := thermalMatrix u (freeExponent b z Δ i)
    H ≤ (pieceCost u B : ℂ) • join o (E n) (E d) ∧
    join o (E n) (E d) ≤ (pieceCost u B : ℂ) • H := by
  have hz := size_nonneg b z Δ
  have hs : size b z Δ ≤ B := by linarith [(le_bound b z Δ gL gR).trans hB]
  have h0 := hz.trans hs
  have h₁ := perturb_nonneg b z Δ gL gR
  have hle : cost b z Δ gL gR ≤ total 4 8 B (B+B) := by
    unfold cost total
    gcongr
  have hr : Relative (half (exponent b z Δ gL gR φ periodic (n+d)))
      (half (splitExponent o (freeExponent b z Δ n) (freeExponent b z Δ d)))
      (Real.exp (total 4 8 B (B+B)/2)) := by
    obtain ⟨F,G,hf,hg,hF,hG⟩ := relative b z Δ gL gR φ periodic o n d
    have ht : Real.exp (cost b z Δ gL gR/2) ≤ Real.exp (total 4 8 B (B+B)/2) := by gcongr
    exact ⟨F,G,hf,hg,hF.trans ht,hG.trans ht⟩
  have hh := exponent_self b z Δ gL gR φ periodic (n+d)
  have hk := split_self b z Δ o n d
  cases u
  · obtain ⟨F,G,hf,hg,hF,hG⟩ := hr
    have ha := And.intro (factor_bound hf hF) (factor_bound hg hG)
    rw [half_sq hh,half_sq hk,exp_split] at ha
    exact ha
  · have hp := relative_bound (half_sq hh) (half_sq hk) (partition_pos hh) (partition_pos hk) hr
    rw [exp_split,join_normalized _ _ _ (free_self b z Δ n).exp_nonneg] at hp
    exact hp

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
    have hf := compare_join u o n d hB 0 false
    rw [free_ends] at hf
    obtain ⟨h₁,h₂⟩ := hf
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

private theorem ends_order {b z Δ gL gR B : ℝ} (hb : bound b z Δ gL gR ≤ B)
    (φ : ℝ) (periodic u : Bool) (n : ℕ) :
    let H := thermalMatrix u (exponent b z Δ gL gR φ periodic n)
    let F := thermalMatrix u (freeExponent b z Δ n)
    H ≤ ((pieceCost u B ^ 2:ℝ):ℂ) • F ∧ F ≤ ((pieceCost u B ^ 2:ℝ):ℂ) • H := by
  have hb₀ : bound b z Δ 0 0 ≤ B := by
    simpa [bound] using (le_bound b z Δ gL gR).trans hb
  obtain ⟨ha,hd⟩ := compare_join u false n 0 hb φ periodic
  have hh := compare_join u false n 0 hb₀ 0 false
  rw [free_ends] at hh
  have hp : 0 ≤ (pieceCost u B:ℂ) := by have := pieceCost_pos u B; positivity
  constructor
  · simpa only [smul_smul,Complex.ofReal_mul,sq,Nat.add_zero] using ha.trans (smul_le_smul_of_nonneg_left hh.2 hp)
  · simpa only [smul_smul,Complex.ofReal_mul,sq,Nat.add_zero] using hh.1.trans (smul_le_smul_of_nonneg_left hd hp)

/-- The comparison before and after normalization, for arbitrary
partitions, all end fields within the bound B, and any twist.
There is one factor for the change of ends and one per removed bond. -/
theorem many_cuts (B : ℝ) (u : Bool) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b z Δ gL gR φ : ℝ, bound b z Δ gL gR ≤ B →
      ∀ (periodic : Bool) (n k : ℕ) (X : Physical n), FreePieces b z Δ u n k X →
        let H := thermalMatrix u (exponent b z Δ gL gR φ periodic n)
        H ≤ ((c*C^k:ℝ):ℂ) • X ∧ X ≤ ((c*C^k:ℝ):ℂ) • H := by
  have hp := pieceCost_pos u B
  have he : 0 < pieceCost u B ^ 2 := by positivity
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

#print axioms many_cuts
end XXZ.AnnalsGibbs.Original.Growth
end
