import StringsIX.QtmCloseFrame

/-! A column with arbitrary site arguments preserves total spin.
Projecting a normalized simple eigenvector to its coordinate's
sector gives a second eigenvector with the same normalization,
so the two coincide. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
open Function
variable {ι : Type} [DecidableEq ι] [Fintype ι] {W : Q.Weights} {n : ℕ}

def restrictNumber (n : ℕ) (w : SpinAmplitudes ι) : SpinAmplitudes ι :=
  fun x => if numberDown x = n then w x else 0

theorem down_update (x : ι → Bool) (i : ι) (b : Bool) :
    numberDown (update x i b) + (x i).toNat = numberDown x + b.toNat := by
  have he : (∑ j ∈ univ.erase i, if update x i b j then 1 else 0) =
      ∑ j ∈ univ.erase i, if x j then 1 else 0 := by
    refine sum_congr rfl fun j hj => ?_
    rw [update_of_ne (mem_erase.mp hj).1]
  rw [numberDown,numberDown,←sum_erase_add _ _ (mem_univ i),
    ←sum_erase_add univ (fun j => if x j then 1 else 0) (mem_univ i),he,update_self]
  cases b <;> cases x i <;> simp

theorem ordered_sector (f : ℂ → ℂ) (m : ℕ) (η : ℂ) (v : ι → ℂ) (a : List ι)
    (w : SpinAmplitudes ι) (n k l : ℕ) (x : ι → Bool) :
    ordered f m η v a (slot k (restrictNumber n w)) l x =
      if l + numberDown x = k+n then ordered f m η v a (slot k w) l x else 0 := by
  induction a generalizing l x with
  | nil =>
    by_cases h : l = k
    · subst l; simp [ordered,slot,restrictNumber]
    simp [ordered,slot,h]
  | cons i a ih =>
    change localAction f m η (v i) i
      (ordered f m η v a (slot k (restrictNumber n w))) l x =
      if l + numberDown x = k+n then
        localAction f m η (v i) i (ordered f m η v a (slot k w)) l x else 0
    cases hx : x i
    · have hh := down_update x i true
      simp [hx] at hh
      by_cases hl : 0 < l
      · have he : l-1 + numberDown (update x i true) = l + numberDown x := by omega
        simp only [localAction,hx,Bool.false_eq_true,ite_false,ite_eq_left hl,ih,he]
        split <;> simp
      simp only [localAction,hx,Bool.false_eq_true,ite_false,ite_eq_right hl,ih]
      split <;> simp
    have hh := down_update x i false
    simp [hx] at hh
    have he : l+1 + numberDown (update x i false) = l + numberDown x := by omega
    simp only [localAction,hx,ite_true,ih,he]
    split_ifs <;> simp

theorem column_sector (W : Q.Weights) (z : ℝ) (ξ : ι → ℂ) (a : List ι)
    (m : ℕ) (y : ℂ) (w : SpinAmplitudes ι) (n : ℕ) :
    column W z ξ a m y (restrictNumber n w) = restrictNumber n (column W z ξ a m y w) := by
  funext x
  simp only [column,action,ordered_sector,Nat.add_left_cancel_iff]
  by_cases hx : numberDown x = n <;> simp [restrictNumber,hx,action,column]

theorem simple_support {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : ℝ} {ξ : E → ι → ℂ} {a : List ι} {m : ℕ} {y : ℂ}
    {x : ι → Bool} {b : E} {w : SpinAmplitudes ι}
    (h : LocalLine.Simple (fun t => column W z (ξ t) a m y) x b w)
    (u : ι → Bool) (hu : numberDown u ≠ numberDown x) : w u = 0 := by
  let C := fun t => column W z (ξ t) a m y
  have hr : C b (restrictNumber (numberDown x) w) =
      C b w x • restrictNumber (numberDown x) w := by
    rw [show C b (restrictNumber (numberDown x) w) =
      restrictNumber (numberDown x) (C b w) from column_sector W z _ a m y w _]
    have he : C b w = C b w x • w := h.eigen
    conv_lhs => rw [he]
    funext i
    by_cases hh : numberDown i = numberDown x <;> simp [restrictNumber,hh]
  have he := congrFun (h.unique _ hr) u
  simpa [restrictNumber,h.normalized,hu] using he.symm

theorem count_complete (a : List ι) (hn : a.Nodup) (ha : ∀ i, i ∈ a) (x : ι → Bool) :
    spinCount true a x = numberDown x := by
  have ht : a.toFinset = univ := by ext i; simp [ha]
  rw [spinCount,← List.sum_toFinset _ hn,ht,numberDown]
  exact Finset.sum_congr rfl fun i _ => by cases x i <;> simp

theorem canonical_down (n : ℕ) : numberDown (Singlet.canonical n) = n := by
  rw [← count_complete (pairs n) (pairs_nodup n) mem_pairs,canonical_count]

theorem QTM_sector (c : Resonance.Model) (z : ℝ) (n : ℕ) :
    ∀ᶠ b in 𝓝 (0:Variables n), ∀ x, numberDown x ≠ n → (QTM c z n).w b x = 0 := by
  have he := (thermal_spec (shift_physical c) (shift_nonzero c) z n).2.2
  filter_upwards [he] with b hb x hx
  have hx' : numberDown x ≠ numberDown (QTM c z n).x := by
    rw [QTM_coordinate,canonical_down]
    exact hx
  exact simple_support (W:=weights c) (z:=z) (ξ:=ColumnTrace.shift (weights c))
    (a:=pairs n) (m:=1) (y:=0) (x:=(QTM c z n).x) (b:=b) (w:=(QTM c z n).w b) hb x hx'

#print axioms XXZ.StringsIX.QtmClose.ordered_sector
#print axioms XXZ.StringsIX.QtmClose.column_sector
#print axioms XXZ.StringsIX.QtmClose.simple_support
#print axioms XXZ.StringsIX.QtmClose.QTM_sector
end XXZ.StringsIX.QtmClose
end
