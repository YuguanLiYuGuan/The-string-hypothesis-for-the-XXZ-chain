import XXZ.PhaseFourSiteNodeValues

/-! Step63_orbit (3), step63_transfer §3.4. Control the transfer matrix
on a small circle using absolute row sums. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Node.Fine
open Bethe Step33 Step37

variable {I : Type} [DecidableEq I] {n : ℕ} {z r : ℂ}

theorem ah (hn : 0 < n) (hz : |z.re| ≤ 2*radius n) (hr : ‖r‖ ≤ radius n) :
    ‖a z r‖ ≤ Real.exp (3*radius n) ∧ ‖h z r‖ ≤ Real.exp (3*radius n) := by
  have hp := radius_pos hn
  have hs := radius_small hn
  have he : ‖exp z‖ ≤ Real.exp (2*radius n) :=
    (norm_exp z).trans_le (Real.exp_le_exp.mpr ((le_abs_self _).trans hz))
  have he' : ‖exp (-z)‖ ≤ Real.exp (2*radius n) := by
    rw [norm_exp,neg_re]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans hz)
  have hg : ‖(r/2)^2‖ ≤ radius n := by
    rw [norm_pow,norm_div]
    norm_num
    nlinarith [norm_nonneg r]
  have ht : ‖exp z‖ + ‖(r/2)^2 * exp (-z)‖ ≤ Real.exp (3*radius n) := by
    rw [norm_mul,show 3*radius n=radius n+2*radius n by ring,Real.exp_add]
    refine (add_le_add he (mul_le_mul hg he' (norm_nonneg _) hp.le)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (radius n))
      (Real.exp_pos (2*radius n)).le]
  exact ⟨(norm_sub_le _ _).trans ht,(norm_add_le _ _).trans ht⟩

theorem single_gate (hn : 0 < n) (hz : |z.re| ≤ 2*radius n) (hr : ‖r‖ ≤ radius n)
    (i j : I) {B : ℝ} (hb : 0 ≤ B) {w : Word n → SpinAmplitudes I}
    (hw : ∀ x, ∑ k, ‖w k x‖ ≤ B) (x : I → Bool) :
    ∑ k, ‖gate i j z r (w k) x‖ ≤ Real.exp (6*radius n)*B := by
  have hp := radius_pos hn
  have hs := radius_small hn
  by_cases he : x i = x j
  · simp only [gate,he,ite_true,norm_mul,←mul_sum]
    exact mul_le_mul ((ah hn hz hr).1.trans (Real.exp_le_exp.mpr (by linarith)))
      (hw x) (by positivity) (by positivity)
  simp only [gate,he,ite_false,swapSpin]
  apply (sum_le_sum (fun _ _ => norm_add_le _ _)).trans
  simp only [sum_add_distrib,norm_mul,←mul_sum]
  have hg : ‖r‖*‖sinh z‖ ≤ radius n * 3 :=
    mul_le_mul hr (sinh_bound (by linarith)) (norm_nonneg _) hp.le
  apply (add_le_add (mul_le_mul (ah hn (z:=0) (by simp; positivity) hr).1 (hw x)
    (by positivity) (by positivity)) (mul_le_mul hg (hw (x ∘ Equiv.swap i j))
    (by positivity) (by positivity))).trans
  rw [←add_mul,show 6*radius n=3*radius n+3*radius n by ring,Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ hb
  nlinarith [Real.add_one_le_exp (3*radius n)]

theorem row_small (hn : 0 < n) (hz : |z.re| ≤ 2*radius n) (hr : ‖r‖ ≤ radius n)
    (i : I) (l : List I) {B : ℝ} (hb : 0 ≤ B) {w : Word n → SpinAmplitudes I}
    (hw : ∀ x, ∑ k, ‖w k x‖ ≤ B) (x : I → Bool) :
    ∑ k, ‖row i z l r (w k) x‖ ≤ Real.exp (12*l.length*radius n)*B := by
  induction l generalizing B w x with
  | nil => simpa [row] using hw x
  | cons j l ih =>
    simp only [row]
    apply (single_gate hn hz hr i j (by positivity)
      (ih (B:=Real.exp (6*radius n)*B) (by positivity)
        (single_gate hn hz hr i j hb hw)) x).trans
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
    exact le_of_eq (by ring_nf)

end XXZ.Step61.Site.Node.Fine

end

noncomputable section
open Complex Matrix Filter Finset
open scoped Topology Matrix.Norms.Operator NNReal
namespace XXZ.Step61.Site.Node.Fine
open Bethe Step33 Step37
variable {n : ℕ} {z r : ℂ}

theorem initial_row (n : ℕ) (b : Bool) (x : Option (Fin (2*n)) → Bool) :
    ∑ k : Word n, ‖auxKet b (basisAmplitude k) x‖ ≤ 1 := by
  by_cases hx : x none = b
  · simp only [auxKet,hx,ite_true]
    by_cases he : ∃ s : Word n, x ∘ some=sectorBits s
    · obtain ⟨s,hs⟩ := he
      have hi : Function.Injective (sectorBits (L:=2*n) (M:=n)) := by
        intro i j h
        apply Subtype.ext
        ext k
        simpa [sectorBits] using congrFun h k
      simp [basisAmplitude,hs,hi.eq_iff,apply_ite (‖·‖)]
    push Not at he
    simp [basisAmplitude,he]
  simp [auxKet,hx]

theorem exp_small (hn : 0 < n) {c : ℝ} (hc : c ≤ 100*n) :
    Real.exp (c*radius n) ≤ 3 := by
  refine (Real.exp_le_exp.mpr (show c*radius n ≤ 1 from ?_)).trans Real.exp_one_lt_three.le
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [radius,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  nlinarith

theorem transfer (hn : 0 < n) (hz : |z.re| ≤ 2*radius n) (hr : ‖r‖ ≤ radius n) :
    ‖tr n z r‖ ≤ 6 := by
  suffices ‖tr n z r‖₊ ≤ 6 by exact_mod_cast this
  rw [linfty_opNNNorm_def]
  refine Finset.sup_le fun s _ => ?_
  rw [←NNReal.coe_le_coe,NNReal.coe_sum]
  norm_num
  have hh (b : Bool) := row_small hn hz hr none (indices n) (B:=1) (by norm_num)
    (w:=fun t => auxKet b (basisAmplitude t)) (initial_row n b) (addAux b (sectorBits s))
  simp only [mul_one,indices,List.length_map,List.length_ofFn] at hh
  simp only [tr,partialTrace]
  apply (sum_le_sum (fun _ _ => norm_add_le _ _)).trans
  rw [sum_add_distrib]
  apply (add_le_add (hh false) (hh true)).trans
  have he := exp_small hn (c:=12*((2*n:ℕ):ℝ)) (by push_cast;linarith)
  linarith

theorem mat_diff {M : ℂ → FcMat n} (hM : ∀ i j, DifferentiableAt ℂ (fun x => M x i j) z) :
    DifferentiableAt ℂ M z := by
  have he : M = fun x => ∑ i, ∑ j, M x i j • (Matrix.single i j (1:ℂ) : FcMat n) := by
    funext x
    simpa only [smul_single,smul_eq_mul,mul_one] using matrix_eq_sum_single (M x)
  rw [he]
  exact DifferentiableAt.fun_sum (fun i _ => DifferentiableAt.fun_sum (fun j _ =>
    (hM i j).smul_const _))

end XXZ.Step61.Site.Node.Fine
