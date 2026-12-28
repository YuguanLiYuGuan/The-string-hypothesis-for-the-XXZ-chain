import StringsIX.ReturnIXSimilarity

/-! Moving by qπi changes the normalized row by a unitary diagonal
conjugation on auxiliary indices. The three local entry formulas
below repeat the private formulas of ReturnIXSimilarity. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Filter Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

namespace Gauge

private theorem diag_entry {m : ℕ} (η v : ℂ) (a : Bool) (i j : Fin (m+1)) :
    block m η v a a i j =
      if i = j then Spin.S η v (if a then i.val else m-i.val) else 0 := by
  cases a <;> by_cases he : i = j <;>
    simp [block,Spin.L,Spin.depth,Spin.opposite,he,
      show m-(m-j.val) = j.val by omega]

private theorem lower_entry {m : ℕ} (η v : ℂ) (i j : Fin (m+1)) :
    block m η v false true i j =
      if i.val = j.val+1 then Spin.p η i.val else 0 := by
  obtain ⟨k,hk⟩ := i
  obtain ⟨l,hl⟩ := j
  simp only [block,Spin.L,Matrix.of_apply,Spin.depth,Spin.opposite,Bool.false_eq_true,
    Prod.mk.injEq,Fin.mk.injEq,and_false,and_true,ite_false,mul_zero,zero_add]
  by_cases h : k = 0
  · subst k; simp [Spin.p_zero]
  simp only [show k-1 = l ↔ k = l+1 by omega]
  split <;> simp

private theorem upper_entry {m : ℕ} (η v : ℂ) (i j : Fin (m+1)) :
    block m η v true false i j =
      if i.val+1 = j.val then Spin.p η (m-i.val) else 0 := by
  obtain ⟨k,hk⟩ := i
  obtain ⟨l,hl⟩ := j
  simp only [block,Spin.L,Matrix.of_apply,Spin.depth,Spin.opposite,Bool.true_eq_false,
    Prod.mk.injEq,Fin.mk.injEq,and_false,and_true,ite_false,ite_true,mul_zero,zero_add]
  by_cases h : k = m
  · subst k; simp [Spin.p_zero]
  rw [min_eq_left (by omega : k+1 ≤ m)]
  split <;> simp

def sign (q : ℕ) : ℂ := (-1:ℂ)^q

theorem unit (q i : ℕ) : ‖sign q ^ i‖ = 1 := by simp [sign]

theorem pair (q : ℕ) : sign q * sign q = 1 := by
  unfold sign
  rw [← mul_pow]
  simp

theorem diag_shift (η v : ℂ) (q : ℕ) (a : Bool) (i j : Fin (m+1)) :
    block m η (v+q*(Real.pi:ℂ)*I) a a i j = sign q * block m η v a a i j := by
  rw [diag_entry,diag_entry]
  split
  · rw [Spin.S,Spin.S,add_right_comm,Ends.sinh_period]; rfl
  exact (mul_zero _).symm

theorem shift (η v : ℂ) (q : ℕ) (a b : Bool) (i j : Fin (m+1)) :
    block m η (v+q*(Real.pi:ℂ)*I) a b i j * sign q^j.val =
      sign q * (sign q^i.val * block m η v a b i j) := by
  by_cases hab : a = b
  · subst b
    rw [diag_shift]
    by_cases hij : i = j
    · subst j; ring
    simp [diag_entry,hij]
  cases a <;> cases b <;> try contradiction
  · rw [lower_entry,lower_entry]
    split
    · rename_i h
      rw [h,pow_succ,show ∀ x : ℂ, sign q * (sign q^j.val * sign q * x) =
        x * sign q^j.val from fun x => by
          rw [show sign q * (sign q^j.val * sign q * x) =
            sign q * sign q * (x * sign q^j.val) by ring,pair,one_mul]]
    simp
  · rw [upper_entry,upper_entry]
    split
    · rename_i h
      rw [← h,pow_succ]
      ring
    simp

def normalized (m : ℕ) (η v : ℂ) (x : Letter) :=
  (sinh v)⁻¹ • block m η (v+η) x.1 x.2

theorem conjugate (η v : ℂ) (q : ℕ) (x : Letter) :
    normalized m η (v+q*(Real.pi:ℂ)*I) x * Matrix.diagonal (fun i => sign q^i.val) =
      Matrix.diagonal (fun i => sign q^i.val) * normalized m η v x := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,normalized,normalized,Matrix.smul_apply,
    Matrix.smul_apply,smul_eq_mul,smul_eq_mul,Ends.sinh_period,add_right_comm]
  change (sign q * sinh v)⁻¹ * _ * _ = _
  rw [mul_assoc,shift,mul_inv,mul_mul_mul_comm (sign q)⁻¹ _ (sign q)]
  have hu : sign q ≠ 0 := by simp [sign]
  rw [inv_mul_cancel₀ hu,one_mul]
  ring

theorem conjugate_run (η v : ℂ) (q : ℕ) (w : List Letter) :
    run (normalized m η (v+q*(Real.pi:ℂ)*I)) w * Matrix.diagonal (fun i => sign q^i.val) =
      Matrix.diagonal (fun i => sign q^i.val) * run (normalized m η v) w := by
  induction w with
  | nil => simp [run_nil]
  | cons x w ih => rw [run_cons,run_cons,Matrix.mul_assoc,ih,← Matrix.mul_assoc,conjugate,Matrix.mul_assoc]

#print axioms shift
#print axioms conjugate_run
end Gauge
end XXZ.StringsIX.Resonance.Model
end
