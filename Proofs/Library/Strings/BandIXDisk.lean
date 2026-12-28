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
variable {U V : ℝ → ℕ → ℂ} {v : Fin d → ℂ}

/-- Extension of a limiting expectation in one complex thermal variable. -/
def Disk (b ρ : ℝ) (U : ℝ → ℕ → ℂ) (C : ℝ) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball (b:ℂ) ρ) ∧
    (∀ u ∈ ball (b:ℂ) ρ, ‖f u‖ ≤ C) ∧
    ∀ t : ℝ, (t:ℂ) ∈ ball (b:ℂ) ρ → Tendsto (U t) atTop (𝓝 (f t))

theorem Disk.replace (h : Disk b ρ U x) (he : ∀ t, ∀ᶠ R in atTop, U t R = V t R)
    (hl : x ≤ y) : Disk b ρ V y := by
  obtain ⟨f,hf,hb,ht⟩ := h
  exact ⟨f,hf,fun u hu => (hb u hu).trans hl,fun t he' => (ht t he').congr' (he t)⟩

theorem Disk.add (h : Disk b ρ U x) (g : Disk b ρ V y) :
    Disk b ρ (fun t R => U t R + V t R) (x+y) := by
  obtain ⟨f,hf,hb,ht⟩ := h
  obtain ⟨a,ha,hc,hs⟩ := g
  exact ⟨fun u => f u + a u,hf.add ha,fun u hu =>
    (norm_add_le ..).trans (add_le_add (hb u hu) (hc u hu)),fun t e =>
    (ht t e).add (hs t e)⟩

theorem Disk.scale (h : Disk b ρ U x) (s : ℂ) :
    Disk b ρ (fun t R => s * U t R) (‖s‖*x) := by
  obtain ⟨f,hf,hb,ht⟩ := h
  exact ⟨fun u => s * f u,(differentiableOn_const _).mul hf,fun u hu =>
    (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hb u hu) (norm_nonneg _)),fun t e =>
    (ht t e).const_mul s⟩

def Ends (b z Δ ρ K : ℝ) : Prop :=
  ∀ k P Q, Word false k P → Word true k Q →
    Disk b ρ (fun t R => mean (freeExponent t z Δ R) (P R * Q R)) (K^k)

theorem Small.diag (hd : Small D) (v : Fin d → ℂ) :
    ‖∑ i, v i * D i i‖ ≤ costWeight v := by
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((single_le_sum
    (f:=fun j => ‖D i j‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans (hd i))

theorem zero_grade (hp : Ends b z Δ ρ K) (hK : 0 ≤ K) (v : Fin d → ℂ) (h : Bound k X x) :
    Disk b ρ (fun t R => eval (freeExponent t z Δ) v R (X R)) (x * (K^k * costWeight v)) := by
  induction h with
  | @pure P Q D hP hQ hD =>
    refine ((hp k _ _ hP hQ).scale (∑ i, v i * D i i)).replace ?_ ?_
    · exact fun _ => Eventually.of_forall fun _ => (eval_atom ..).symm
    rw [one_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hD.diag v) (by positivity)
  | zero =>
    simp only [zero_mul,Pi.zero_apply,map_zero]
    exact ⟨fun _ => 0,differentiableOn_const _,fun _ _ => by simp,fun _ _ => tendsto_const_nhds⟩
  | add _ _ i j =>
    rw [add_mul]
    exact (i.add j).replace (fun _ => Eventually.of_forall fun _ => (map_add ..).symm) le_rfl
  | smul c _ ih =>
    rw [mul_assoc]
    exact (ih.scale c).replace (fun _ => Eventually.of_forall fun _ => by rw [Pi.smul_apply,map_smul,smul_eq_mul]) le_rfl
  | weaken _ he hl ih =>
    refine ih.replace (fun t => he.mono fun R h => by rw [h]) ?_
    exact mul_le_mul_of_nonneg_right hl (by unfold costWeight; positivity)

#print axioms Disk.replace
#print axioms Disk.add
#print axioms Disk.scale
#print axioms Small.diag
#print axioms zero_grade
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
