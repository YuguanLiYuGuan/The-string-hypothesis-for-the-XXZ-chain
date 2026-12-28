import StringsIX.CoreFamily
import AnnalsGibbs.MedianField

/-! At zero inverse temperature a return through an interior height has
zero diagonal. Only a single site enters the sum in eq:mu. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix Finset Product Bond Returns
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1350000
variable (c : Model) {n : ℕ}

theorem hot_long_word (a x : Bool) (y : Letter) (w : List Letter) :
    c.Oword a ((x,x)::y::w) = 0 := by
  rw [Oword,Eword,Returns.E,cols_run,Matrix.mul_apply]
  refine mul_eq_zero_of_left (Finset.sum_eq_zero fun i _ => ?_) _
  by_cases e : i = c.terminal a
  · simp [cols,e]
  have hh : (c.terminal a).val + down x ≠ i.val + down x :=
    fun hv => e (Fin.ext (Nat.add_right_cancel hv).symm)
  have hz := c.dot_number (x,x) (c.terminal a) i hh
  simp [cols,hz]

theorem hot_long (a : Bool) (hn : 1 < n) (x : Bits n) :
    c.O a n x x = 0 := by
  change c.Oword a (letters 1 x x) = 0
  have hh : ∀ y ∈ letters 1 x x, y.1 = y.2 := by
    simp [letters,List.mem_ofFn]
  have hl : 1 < (letters 1 x x).length := by rwa [letters_length]
  generalize letters 1 x x = w at *
  match w with
  | [] => simp at hl
  | _::[] => simp at hl
  | (t,s)::y::w =>
    have ht : t=s := hh _ (List.mem_cons_self)
    subst s
    exact c.hot_long_word a t y w

theorem hot_exponent (z Δ : ℝ) (n : ℕ) :
    NormedSpace.exp (freeExponent 0 z Δ n) =
      Matrix.diagonal (fun x => ((Real.exp (z*((Bethe.numberDown x:ℝ)-n/2)):ℝ):ℂ)) := by
  have he := add_field 0 z Δ 0 0 0 false n
  rw [free_ends,free_ends,number_diagonal] at he
  have hz : freeExponent 0 0 Δ n = 0 := by simp [freeExponent,cutExponent,masked,Bond.pair,field]
  rw [he,hz,zero_add,Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.coe_exp,← Complex.exp_eq_exp_ℂ,← Complex.ofReal_exp]

theorem hot_diagonal (z Δ : ℝ) (Y : Physical n) :
    mean (freeExponent 0 z Δ n) Y =
      (∑ x : Bits n, ((Real.exp (z*((Bethe.numberDown x:ℝ)-n/2)):ℝ):ℂ))⁻¹ *
        ∑ x : Bits n, (Real.exp (z*((Bethe.numberDown x:ℝ)-n/2)):ℂ) * Y x x := by
  rw [mean,state,hot_exponent,Gibbs.normalized,Matrix.trace_diagonal,←Complex.ofReal_sum,
    Complex.ofReal_re,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,Matrix.trace]
  simp [Matrix.diagonal_mul]

theorem mu_one (a : Bool) (z Δ : ℝ) :
    c.mu a 0 z Δ = mean (freeExponent 0 z Δ 1) (c.O a 1) := by
  rw [c.mu_zero,tsum_eq_single 0]
  · rfl
  intro k hk
  rw [hot_diagonal]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  exact mul_eq_zero_of_right _ (c.hot_long a (by omega) _)

#print axioms hot_diagonal
#print axioms mu_one
end XXZ.StringsIX.Resonance.Model
end
