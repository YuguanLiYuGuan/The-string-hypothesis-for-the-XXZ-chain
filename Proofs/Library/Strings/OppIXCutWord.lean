import StringsIX.OppIXCutPass

/-! Differentiate an ordered auxiliary matrix product. The list starts
at the input. Each differentiated site is preceded on the right by
its prefix and followed on the left by its suffix. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset
set_option maxHeartbeats 650000
variable {α ι : Type} [Fintype ι] [DecidableEq ι]

def chainError (H : α → ℂ → Matrix ι ι ℂ) (d : ℂ) (w : List α) :=
  derivM (chainK H w) - ((w.length:ℂ)*d) • chainK H w 0

def wordSite (H : α → ℂ → Matrix ι ι ℂ) (d : ℂ) (w : List α) (k : ℕ) :=
  chainK H (w.drop (k+1)) 0 * chainError H d ((w.drop k).take 1) * chainK H (w.take k) 0

variable (H : α → ℂ → Matrix ι ι ℂ) (d : ℂ)

theorem chainError_nil : chainError H d [] = 0 := by
  ext i j
  simp [chainError,derivM,chainK_nil]

theorem chainError_singleton (a : α) :
    chainError H d [a] = derivM (H a) - d • H a 0 := by
  rw [chainError,show chainK H [a] = H a from funext (chainK_singleton H a)]
  simp

theorem wordSite_zero (a : α) (w : List α) :
    wordSite H d (a::w) 0 = chainK H w 0 * (derivM (H a) - d • H a 0) := by
  simp [wordSite,chainError_singleton,chainK_nil]

theorem wordSite_succ (a : α) (w : List α) (k : ℕ) :
    wordSite H d (a::w) (k+1) = wordSite H d w k * H a 0 := by
  simp only [wordSite,List.drop_succ_cons,List.take_succ_cons,chainK_cons,Matrix.mul_assoc]

theorem wordSite_center (w : List α) {k : ℕ} (hk : k < w.length) :
    wordSite H d w k = wordSite H 0 w k - d • chainK H w 0 := by
  induction w generalizing k with
  | nil => simp at hk
  | cons a w ih =>
    cases k with
    | zero =>
      rw [wordSite_zero,wordSite_zero,chainK_cons,zero_smul,sub_zero,mul_sub,mul_smul_comm]
    | succ k =>
      rw [wordSite_succ,wordSite_succ,ih (Nat.lt_of_succ_lt_succ hk),
        sub_mul,smul_mul_assoc,chainK_cons]

theorem wordSite_append (a b c : List α) (h : b.length = 1) :
    wordSite H d (a++b++c) a.length =
      chainK H c 0 * chainError H d b * chainK H a 0 := by
  have e : a.length+1 = (a++b).length := by simp [h]
  have hb : (b++c).take 1 = b := by simpa only [h] using List.take_left (l₁:=b) (l₂:=c)
  rw [wordSite,e,List.drop_left,List.append_assoc,List.drop_left,hb,List.take_left]

variable {H}

theorem chainK_diff (hH : Returns.Smooth H) (w : List α) (i j : ι) :
    DifferentiableAt ℂ (fun z => chainK H w z i j) 0 :=
  hH.diff_product w.reverse i j

theorem chainK_deriv (hH : Returns.Smooth H) (a : α) (w : List α) :
    derivM (chainK H (a::w)) =
      derivM (chainK H w) * H a 0 + chainK H w 0 * derivM (H a) := by
  rw [show chainK H (a::w) = fun z => chainK H w z * H a z from funext (chainK_cons H a w)]
  ext i j
  exact (Returns.mul_deriv (A:=chainK H w) (B:=H a) (chainK_diff hH w) (hH a) i j).deriv

theorem chainError_cons (hH : Returns.Smooth H) (a : α) (w : List α) :
    chainError H d (a::w) = chainError H d w * H a 0 + wordSite H d (a::w) 0 := by
  rw [chainError,chainK_deriv hH,chainK_cons,List.length_cons,chainError,wordSite_zero,
    sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Nat.cast_add,
    Nat.cast_one]
  ring

theorem chainError_sum (hH : Returns.Smooth H) (w : List α) :
    chainError H d w = ∑ k ∈ range w.length, wordSite H d w k := by
  induction w with
  | nil => simp [chainError_nil]
  | cons a w ih =>
    rw [chainError_cons d hH,ih,List.length_cons,sum_range_succ',Finset.sum_mul]
    simp only [wordSite_succ]

theorem localK_smooth (M : ℕ) (η u G : ℂ) : Returns.Smooth (localK M η u G) := by
  intro a i j
  suffices AnalyticAt ℂ (fun z => localK M η u G a z i j) 0 from this.differentiableAt
  simp only [localK,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ ?_)
  intro e _
  simp only [Pass.pair,block,Spin.L,Matrix.of_apply,Spin.S]
  fun_prop

#print axioms XXZ.StringsIX.Resonance.Opp.wordSite_center
#print axioms XXZ.StringsIX.Resonance.Opp.wordSite_append
#print axioms XXZ.StringsIX.Resonance.Opp.chainK_deriv
#print axioms XXZ.StringsIX.Resonance.Opp.chainError_cons
#print axioms XXZ.StringsIX.Resonance.Opp.chainError_sum
#print axioms XXZ.StringsIX.Resonance.Opp.localK_smooth
end XXZ.StringsIX.Resonance.Opp
end
