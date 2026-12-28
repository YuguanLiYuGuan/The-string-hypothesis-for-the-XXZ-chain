import StringsIX.HighestIXExtra
import StringsIX.ImpRank
import StringsIX.QtmCloseAnalytic
import StringsIX.QtmClosePeriod

/-! Prop. 5.6. The fundamental column with n temperature pairs and
one additional site. At the base point the image lies in the tensor
product of the singlet line and the extra height space. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)

abbrev Space (n : ℕ) := Fin c.s × Singlet.State n
abbrev Vec (n : ℕ) := Space c n → ℂ
abbrev Param (n : ℕ) := ℂ × Variables n
def distinguished (n : ℕ) : Space c n := (c.topHeight,canonical n)
def ref (n : ℕ) : Vec c n := fun i => if i.1 = c.topHeight then amplitude i.2 else 0

def normPair (n : ℕ) := (-( (weights c).s (weights c).η ^ 2))^n

theorem normPair_ne (n : ℕ) : normPair c n ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ (shift_nonzero c)))

def half (b : Variables n) (v : Singlet.State n → ℂ) (d a : Bool)
    (x : Singlet.State n) : ℂ :=
  ordered (weights c).s 1 (weights c).η
    (shifted (weights c) (ColumnTrace.shift (weights c) b) 1 0) (pairs n)
    (slot a.toNat v) d.toNat x / normPair c n

def weight (z : ℝ) (a : Bool) : ℂ :=
  if a then Real.exp (z/2) else Real.exp (-z/2)

def joint (z : ℝ) (p : Param n) (w : Vec c n) : Vec c n := fun i =>
  ∑ j : Fin c.s, ∑ a : Bool, ∑ d : Bool, weight z a *
    c.highest (a,d) p.1 i.1 j * half c p.2 (fun x => w (j,x)) d a i.2

def supported (v : Vec c n) : Prop :=
  ∀ i x, v (i,x) = amplitude x * v (i,canonical n)

theorem amplitude_one (n : ℕ) : amplitude (canonical n) = 1 := by
  simp [Singlet.amplitude,Singlet.entry,canonical,Singlet.sign]

theorem normalized (n : ℕ) : ref c n (distinguished c n) = 1 := by
  simp [ref,distinguished,amplitude_one]

theorem base_half (v : Singlet.State n → ℂ) (d a : Bool) (x : Singlet.State n) :
    half c 0 v d a x = amplitude x * half c 0 v d a (canonical n) := by
  change through (weights c) (List.finRange n) (slot a.toNat v) d.toNat x / _ = _
  rw [range_all (weights c) _ d x,mul_div_assoc]
  rfl

theorem range_subspace (z : ℝ) (w : Vec c n) : supported c (joint c z 0 w) := by
  intro i x
  simp only [joint,Prod.fst_zero,Prod.snd_zero,Finset.mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
  rw [base_half c _ d a x,mul_left_comm]

theorem half_scalar (v : Singlet.State n → ℂ) (d a : Bool) (x : Singlet.State n)
    (r : ℂ) (h : ∀ y, v y = amplitude y * r) :
    half c 0 v d a x = if d = a then amplitude x * r else 0 := by
  let W := weights c
  let V := coordinates W n
  have hs (l : List (Sites n)) (k : ℕ) (y : Singlet.State n) :
      ordered W.s 1 W.η V l (slot a.toNat v) k y =
      ordered W.s 1 W.η V l (slot a.toNat amplitude) k y * r := by
    induction l generalizing k y with
    | nil => by_cases he : k = a.toNat <;> simp [ordered,slot,he,h]
    | cons i l ih =>
      change localAction W.s 1 W.η (V i) i (ordered W.s 1 W.η V l (slot a.toNat v)) k y =
        localAction W.s 1 W.η (V i) i (ordered W.s 1 W.η V l (slot a.toNat amplitude)) k y * r
      simp only [localAction,ih]
      split_ifs <;> ring
  change ordered W.s 1 W.η V (pairs n) _ _ _ / _ = _
  rw [hs]
  change through W (List.finRange n) (slot a.toNat amplitude) d.toNat x * r / _ = _
  rw [through_amplitude W _ d a,List.length_finRange]
  change normPair c n * _ * r / _ = _
  rw [mul_assoc,mul_div_cancel_left₀ _ (normPair_ne c n)]
  split <;> simp

#print axioms normalized
#print axioms range_subspace
#print axioms half_scalar

theorem act (z : ℝ) {v : Vec c n} (h : supported c v)
    (i : Fin c.s) (x : Singlet.State n) :
    joint c z 0 v (i,x) = c.extraEntry z i * v (i,x) := by
  have hs (j : Fin c.s) (d a : Bool) :
      half c (0:Variables n) (fun y => v (j,y)) d a x =
      if d = a then v (j,x) else 0 := by
    rw [half_scalar c _ d a x (v (j,canonical n)) (h j),← h j x]
  have e : joint c z 0 v (i,x) = ∑ j, c.extraSite z i j * v (j,x) := by
    rw [joint]
    apply sum_congr rfl
    intro j _
    simp only [Prod.fst_zero,Prod.snd_zero,hs,Fintype.sum_bool,extraSite,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,weight, Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
    ring
  rw [e,c.extraSite_diagonal]
  simp [Matrix.diagonal_apply]

theorem ref_supported (n : ℕ) : supported c (ref c n) := by
  intro i x
  by_cases hi : i = c.topHeight <;> simp [ref,hi,amplitude_one]

theorem eigenvector (z : ℝ) (n : ℕ) :
    joint c z 0 (ref c n) = c.extraEntry z c.topHeight • ref c n := by
  funext ⟨i,x⟩
  rw [act c z (ref_supported c n)]
  by_cases hi : i = c.topHeight <;> simp [hi,ref]

theorem eigenvalue (z : ℝ) (n : ℕ) :
    joint c z 0 (ref c n) (distinguished c n) = c.extraEntry z c.topHeight := by
  rw [eigenvector,Pi.smul_apply,normalized,smul_eq_mul,mul_one]

theorem lambda_ne (z : ℝ) : c.extraEntry z c.topHeight ≠ 0 := by
  rw [c.extraEntry_top]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

#print axioms act
#print axioms eigenvector
#print axioms eigenvalue
#print axioms lambda_ne

end XXZ.StringsIX.Highest
end
