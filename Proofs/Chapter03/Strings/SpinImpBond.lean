import StringsIX.SpinImpDiff
import StringsIX.SpinImpSite

/-! The ordinary two-site contribution. Test the derivative of K
against the zero-shift K on the preceding site. The latter has
range on the singlet, and its row at (up,down) just evaluates a
single spin configuration with a sign. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe
variable {R d : ℕ} {W : Q.Weights} {y : ℂ}
open Matrix
open Step61.Site.Fusion Step61.Site.Fusion.Spin

def word (p q : Bool) : Pair := fun i => if i then q else p
def spinSign (b : Bool) : ℂ := if b then -1 else 1

def scalarK (W : Q.Weights) (a : ℂ) (j k : Bool) (w : Pair → ℂ) (x : Pair) :=
  localAction W.s 1 W.η (a/4) false
    (localAction W.s 1 W.η (-W.η-a/4) true (slot k.toNat w)) j.toNat x

theorem factor_two (W : Q.Weights) : gFactor W 2 0 = -(W.s W.η ^ 2) := by
  simp [gFactor,phi,show ∀ x : ℂ, 2*x/2=x by intro x;ring,
    show ∀ x : ℂ, -(2*x)/2 = -x by intro x;ring,W.symm.odd_s]
  ring

theorem expand_K (W : Q.Weights) (a : ℂ) (j k : Bool) (w : Pair → ℂ) (x : Pair) :
    (sectionK W a j k *ᵥ w) x = scalarK W a j k w x / (-(W.s W.η ^ 2)) := by
  let r := fun b : Bool => if b then -W.η-a/4 else a/4
  have hv : (-(0:ℂ)-(1+1:ℕ)*W.η)/2 = -W.η := by push_cast;ring
  have he (z : Pair) : sectionK W a j k x z =
      ordered W.s 1 W.η r [false,true] (slot k.toNat (Pi.single z 1)) j.toNat x /
        (-(W.s W.η ^ 2)) := by
    simp only [sectionK,Matrix.of_apply,B,hv,neg_add_cancel,zero_add,
      show (1+1:ℕ) = (2:ℕ) by rfl,factor_two]
    rfl
  have hl (l : List Bool) (i : ℕ) (v : Pair) :
      (∑ u, ordered W.s 1 W.η r l (slot k.toNat (Pi.single u 1)) i v * w u) =
        ordered W.s 1 W.η r l (slot k.toNat w) i v := by
    induction l generalizing i v with
    | nil => by_cases h : i=k.toNat <;> simp [ordered,slot,h,Pi.single_apply,ite_mul]
    | cons b l ih =>
      simp only [ordered,List.foldr_cons,localAction] at ih ⊢
      split_ifs <;> simp only [←ih,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,add_zero]
  simp only [mulVec,dotProduct,he,div_mul_eq_mul_div,←Finset.sum_div,hl]
  rfl

theorem row_K (W : Q.Weights) (hw : W.s W.η ≠ 0) (p q : Bool) (w : Pair → ℂ) :
    (sectionK W 0 p q *ᵥ w) id = spinSign q * w (word p (!q)) := by
  have e₁ (k : Bool) : Function.update (id:Pair) true k = word false k := by
    funext b;cases b <;> simp [word]
  have e₂ (j : Bool) : Function.update (id:Pair) false j = word j true := by
    funext b;cases b <;> simp [word]
  have e₃ (j k : Bool) : Function.update (word j true) true k = word j k := by
    funext b;cases b <;> simp [word]
  rw [expand_K,div_eq_iff (neg_ne_zero.mpr (pow_ne_zero _ hw))]
  cases p <;> cases q <;>
    simp [scalarK,localAction,slot,W.zero,W.symm.odd_s,spinSign,e₁,e₂,e₃,
      show word false true = (id:Pair) by funext b;cases b <;> rfl] <;> ring

def test (W : Q.Weights) (j k p q : Bool) (a : ℂ) :=
  Matrix.trace (sectionK W a j k * sectionK W 0 p q)

theorem test_entry (W : Q.Weights) (hw : W.s W.η ≠ 0)
    (j k p q : Bool) (a : ℂ) :
    test W j k p q a =
      spinSign q * scalarK W a j k sing (word p (!q)) / (-(W.s W.η ^ 2)) := by
  rw [test,ordinary_rank W p q,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  change (sectionK W 0 p q *ᵥ (sectionK W a j k *ᵥ sing)) id = _
  rw [row_K W hw,expand_K,←mul_div_assoc]

def numerator (W : Q.Weights) (j k p q : Bool) (a : ℂ) : ℂ :=
  if j=k ∧ p=q then
    (if j=p then W.s (a/4+W.η)^2 else W.s W.η^2 + W.s (a/4)^2)
  else if j=q ∧ p=k then 2 * W.s W.η * W.s (a/4) else 0

theorem explicit_test (W : Q.Weights) (hw : W.s W.η ≠ 0)
    (j k p q : Bool) (a : ℂ) :
    test W j k p q a = numerator W j k p q a / (W.s W.η ^ 2) := by
  have h₂ : -W.η-a/4+W.η = -(a/4) := by ring
  have h₃ : W.s (-W.η-a/4) = -W.s (a/4+W.η) := by
    rw [show -W.η-a/4 = -(a/4+W.η) by ring,W.symm.odd_s]
  rw [test_entry W hw,div_neg,←neg_div]
  congr 1
  cases j <;> cases k <;> cases p <;> cases q <;>
    simp [scalarK,localAction,sing,Singlet.sign,word,slot,numerator,spinSign,h₂,h₃,
      W.symm.odd_s] <;> ring

/-- Δ on parallel configurations, 1 for exchange of unequal spins,
and 0 otherwise. The spin ordering is the one in the paper. -/
def xxz (Δ : ℂ) (j k p q : Bool) : ℂ :=
  if j=k ∧ p=q then (if j=p then Δ else 0)
  else if j=q ∧ p=k then 1 else 0

theorem numerator_has (W : Q.Weights) (j k p q : Bool) :
    HasDerivAt (numerator W j k p q) (W.s W.η / 2 * xxz (W.c W.η) j k p q) 0 := by
  have h : HasDerivAt (fun a : ℂ => a/4) (1/4) 0 := (hasDerivAt_id' _).div_const _
  have hd : HasDerivAt (fun a : ℂ => W.s (a/4)) (1/4) 0 := by
    simpa [Function.comp_def,W.one] using (W.deriv ((0:ℂ)/4)).comp (0:ℂ) h
  have hp : HasDerivAt (fun a : ℂ => W.s (a/4+W.η)) (W.c W.η * (1/4)) 0 := by
    simpa [Function.comp_def] using (W.deriv ((0:ℂ)/4+W.η)).comp (0:ℂ) (h.add_const W.η)
  unfold numerator xxz
  by_cases he : j=k ∧ p=q
  · simp only [ite_eq_left he]
    by_cases hf : j=p
    · simp only [ite_eq_left hf]
      convert hp.pow 2 using 1
      norm_num
      ring
    simp only [ite_eq_right hf,mul_zero]
    simpa [W.zero] using (hd.pow 2).const_add (W.s W.η^2)
  simp only [ite_eq_right he]
  by_cases hg : j=q ∧ p=k
  · simp only [ite_eq_left hg]
    convert hd.const_mul (2 * W.s W.η) using 1
    ring
  simp only [ite_eq_right hg,mul_zero]
  exact hasDerivAt_const _ _

theorem test_derivative (W : Q.Weights) (hw : W.s W.η ≠ 0) (j k p q : Bool) :
    2*W.s W.η * deriv (test W j k p q) 0 = xxz (W.c W.η) j k p q := by
  rw [show test W j k p q = _ from funext (explicit_test W hw j k p q),
    ((numerator_has W j k p q).div_const _).deriv]
  field_simp

theorem local_bond (W : Q.Weights) (hw : W.s W.η ≠ 0) (j k p q : Bool) :
    2*W.s W.η * Matrix.trace (dot (fun a => sectionK W a j k) * sectionK W 0 p q) =
      xxz (W.c W.η) j k p q := by
  have hd : dot (fun _ => sectionK W 0 p q) = 0 := by ext i u; simp [dot]
  have he := (regular_K W j k).mark_mul (regular_constant (sectionK W 0 p q))
  rw [hd,mul_zero,Matrix.trace_zero,add_zero] at he
  rw [←he]
  exact test_derivative W hw j k p q

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.numerator_has
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.test_derivative
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.local_bond

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.expand_K
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.row_K
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.test_entry
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.explicit_test
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
end
