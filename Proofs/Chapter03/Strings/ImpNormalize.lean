import StringsIX.ImpAction
import StringsIX.RatDifferentTrace
import StringsIX.RatDifferentSite

/-! The twist exp(z(k-m/2)) is the product exp(-zm/2) exp(z)^k.
When the auxiliary dimension drops by two, the extra exp(z)
in the second summand of the unnormalized trace cancels. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
open Q.Generic.ABA.Limit (s s_ne s_zero s_I)
variable {ι : Type} [DecidableEq ι] {W : Q.Weights}

def Physical (W : Q.Weights) : Prop := ∃ a : ℂ, W.s = s a

theorem Physical.linear : Physical Q.rational := ⟨0,s_zero.symm⟩
theorem Physical.sin (t : ℝ) : Physical (Q.trigonometric t) := ⟨I,s_I.symm⟩
theorem Physical.sinh (t : ℝ) : Physical (Q.hyperbolic t) := by
  refine ⟨1,?_⟩
  funext x
  change Complex.sinh x = s 1 x
  rw [s_ne one_ne_zero,inv_one,one_mul,one_mul]

theorem Physical.fusionLaw (h : Physical W) : FusionLaw W.s W.η := by
  obtain ⟨a,h⟩ := h
  rw [h]
  exact fusion _ _

theorem action_smul (f : ℂ → ℂ) (m : ℕ) (η q : ℂ) (v : ι → ℂ) (a : List ι)
    (w : SpinAmplitudes ι) (b : ℂ) (x : ι → Bool) :
    action f m η q v a (b • w) x = b * action f m η q v a w x := by
  rw [action,action,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  suffices ∀ l y, ordered f m η v a (slot k (b • w)) l y =
      b * ordered f m η v a (slot k w) l y by rw [this];ring
  induction a with
  | nil => intro l y; simp [ordered,slot,mul_ite]
  | cons i a ih =>
    intro l y
    change localAction f m η (v i) i (ordered f m η v a (slot k (b • w))) l y =
      b * localAction f m η (v i) i (ordered f m η v a (slot k w)) l y
    simp only [localAction,ih]
    split_ifs <;> ring

theorem action_zero (f : ℂ → ℂ) (η q : ℂ) (v : ι → ℂ) (a : List ι)
    (w : SpinAmplitudes ι) (x : ι → Bool) :
    action f 0 η q v a w x = factor f η v a 0 * w x := by
  rw [action,sum_range_one,pow_zero,one_mul]
  induction a with
  | nil => simp [ordered,slot,factor]
  | cons i a ih =>
    change localAction f 0 η (v i) i (ordered f 0 η v a (slot 0 w)) 0 x = _
    simp [localAction,ih,factor,mul_assoc]

def twist (z : ℝ) (m : ℕ) : ℂ := exp (-(z:ℂ)*m/2)

theorem twist_one (z : ℝ) : twist z 0 = 1 := by simp [twist]
theorem twist_succ (z : ℝ) (m : ℕ) : twist z (m+1) * twist z 1 = twist z (m+2) := by
  simp only [twist,←exp_add]
  push_cast
  congr 1
  ring
theorem twist_drop (z : ℝ) (m : ℕ) : twist z (m+2) * exp z = twist z m := by
  simp only [twist,←exp_add]
  push_cast
  congr 1
  ring

def shifted (W : Q.Weights) (ξ : ι → ℂ) (m : ℕ) (y : ℂ) (i : ι) :=
  (ξ i-y-m*W.η)/2

def vacuum (W : Q.Weights) (ξ : ι → ℂ) (a : List ι) (y : ℂ) :=
  (a.map fun i => phi W (ξ i-y)).prod

def column (W : Q.Weights) (z : ℝ) (ξ : ι → ℂ) (a : List ι) (m : ℕ) (y : ℂ)
    (w : SpinAmplitudes ι) (x : ι → Bool) :=
  twist z m * action W.s m W.η (exp z) (shifted W ξ m y) a w x

theorem column_smul (z : ℝ) (ξ : ι → ℂ) (a : List ι) (m : ℕ) (y : ℂ)
    (w : SpinAmplitudes ι) (b : ℂ) (x : ι → Bool) :
    column W z ξ a m y (b • w) x = b * column W z ξ a m y w x := by
  rw [column,column,action_smul]
  ring

theorem column_zero (z : ℝ) (ξ : ι → ℂ) (a : List ι) (y : ℂ)
    (w : SpinAmplitudes ι) (x : ι → Bool) :
    column W z ξ a 0 y w x = vacuum W ξ a y * w x := by
  simp [column,action_zero,factor,twist_one,vacuum,shifted,phi]

theorem column_empty (z : ℝ) (ξ : ι → ℂ) (m : ℕ) (y : ℂ)
    (w : SpinAmplitudes ι) (x : ι → Bool) :
    column W z ξ [] m y w x = trace z (m+1) * w x := by
  simp only [column,action,ordered,List.foldr_nil,slot,↓reduceIte,trace,
    ofReal_sum,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [←mul_assoc,twist,←exp_nat_mul,←exp_add,ofReal_exp]
  congr 2
  push_cast
  ring

omit [DecidableEq ι] in
theorem factor_shift (W : Q.Weights) (ξ : ι → ℂ) (a : List ι) (m k : ℕ) (y : ℂ) :
    factor W.s W.η (shifted W ξ m y) a k = vacuum W ξ a (y+(m-2*(k:ℂ))*W.η) := by
  unfold factor vacuum
  congr 1
  apply List.map_congr_left
  intro i _
  unfold shifted phi
  congr 1
  ring

theorem column_fusion (h : Physical W) (z : ℝ) (ξ : ι → ℂ) (a : List ι) (ha : a.Nodup)
    (m : ℕ) (y : ℂ) (w : SpinAmplitudes ι) (x : ι → Bool) :
    column W z ξ a (m+1) (y+W.η)
      (column W z ξ a 1 (y-((m+1:ℕ):ℂ)*W.η) w) x =
    column W z ξ a (m+2) y w x * vacuum W ξ a (y-m*W.η) +
    column W z ξ a m (y+2*W.η) w x * vacuum W ξ a (y-((m+2:ℕ):ℂ)*W.η) := by
  let v := shifted W ξ (m+2) y
  have hv : shifted W ξ (m+1) (y+W.η) = v := by funext i;unfold v shifted;push_cast;ring
  have hu : shifted W ξ m (y+2*W.η) = v := by funext i;unfold v shifted;push_cast;ring
  have ht : shifted W ξ 1 (y-((m+1:ℕ):ℂ)*W.η) = fun i => v i+((m+1:ℕ):ℂ)*W.η := by
    funext i;unfold v shifted;push_cast;ring
  have ht' : column W z ξ a 1 (y-((m+1:ℕ):ℂ)*W.η) w =
      twist z 1 • action W.s 1 W.η (exp z) (fun i => v i+((m+1:ℕ):ℂ)*W.η) a w := by
    rw [←ht];rfl
  have hf : factor W.s W.η v a (m+1) = vacuum W ξ a (y-m*W.η) := by
    rw [factor_shift];congr 1;push_cast;ring
  have hg : factor W.s W.η v a (m+2) = vacuum W ξ a (y-((m+2:ℕ):ℂ)*W.η) := by
    rw [factor_shift];congr 1;push_cast;ring
  rw [ht',column,column,column,hv,hu,action_smul,h.fusionLaw m (exp z) v a ha w x,
    hf,hg,←mul_assoc,twist_succ,mul_add]
  change _ = twist z (m+2) * action W.s (m+2) W.η (exp z) v a w x * _ + _
  congr 1
  · ring
  rw [←mul_assoc,←mul_assoc,twist_drop]
  ring

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Physical.fusionLaw
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.action_smul
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.action_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.column_smul
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.column_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.column_empty
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.factor_shift
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.column_fusion
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
