import StringsIX.QtmCloseCommute
import StringsIX.QtmCloseAngle

/-! On an eigenspace of dimension one for the original transfer
matrix, the fundamental expanded column acts by a scalar. Its
vanishing at a particular point causes no ambiguity. Passing to
every auxiliary dimension gives the closure for arbitrary pairs. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
namespace Expansion
open Function
variable {J : Type} (m : J → ℕ)

def frame (η : ℂ) (ξ : J → ℂ) (a : List J) (x : Config m) (w : Vector m) : Frame (Points m) :=
  ⟨expand m η ξ,blocks m a,unpack m x,lift m w⟩

variable [DecidableEq J] [Fintype J]
variable {W : Q.Weights} {z : ℝ} {ξ : J → ℂ} {a : List J} {x : Config m} {w : Vector m}

theorem simple_line (hm : ∀ j, 0 < m j) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hs : W.s = sinh) (hn : a.Nodup) (ha : ∀ j, j ∈ a)
    (h : LocalLine.Simple (raw m W.η z ξ a) x 0 w) :
    (frame m W.η ξ a x w).Line W z where
  nodup := blocks_nodup m hn
  normalized := (lift_unpack m w x).trans h.normalized
  fundamental := by
    intro y
    have he : raw m W.η z ξ a y w = raw m W.η z ξ a y w x • w := by
      apply h.unique
      rw [raw_commute m hm hW hw hs z ξ hn ha,h.eigen,raw_scale,Pi.smul_apply,h.normalized,smul_eq_mul,mul_one]
    change column W z (expand m W.η ξ) (blocks m a) 1 y (lift m w) =
      column W z (expand m W.η ξ) (blocks m a) 1 y (lift m w) (unpack m x) • lift m w
    rw [restrict_column m hm W hs,Pi.smul_apply,lift_unpack,smul_eq_mul]
    conv_lhs => rw [he,lift_smul,smul_smul]

omit [Fintype J] in
theorem eigenvalue (hm : ∀ j, 0 < m j) (hs : W.s = sinh) (z : ℝ) (y : ℂ)
    (ξ : J → ℂ) (a : List J) (x : Config m) (w : Vector m) :
    (frame m W.η ξ a x w).q W z 2 y =
      divisor m W.η ξ a y * raw m W.η z ξ a y w x := by
  change column W z (expand m W.η ξ) (blocks m a) 1 y (lift m w) (unpack m x) = _
  rw [restrict_column m hm W hs,Pi.smul_apply,lift_unpack,smul_eq_mul]

theorem simple_closure (c : Resonance.Model) (hp : c.p.Coprime c.s)
    (hm : ∀ j, 0 < m j) (hn : a.Nodup) (ha : ∀ j, j ∈ a) {n : ℕ}
    (ht : total m a = n+n) (hx : number m a x = n)
    (h : LocalLine.Simple (raw m (weights c).η z ξ a) x 0 w) :
    Closure c (frame m (weights c).η ξ a x w) z (multiplier c.p c.s n z) := by
  have hl := simple_line m hm (shift_physical c) (shift_nonzero c) rfl hn ha h
  exact frame_closure c hp hl ((blocks_length m a).trans ht) ((count_unpacked m a x).trans hx)

variable {n : ℕ} (d : Fin n → ℕ)

def multiplicity (i : Sites n) := d i.1

def distinguished : Config (multiplicity d) := fun i =>
  if i.2 then Fin.last (multiplicity d i) else 0

def centers (η : ℂ) (ζ δ : Variables n) (i : Sites n) :=
  ζ i.1 + if i.2 then -(η+δ i.1/2) else η+δ i.1/2

def mass := ∑ i, d i

theorem mass_finRange : ((List.finRange n).map d).sum = mass d := by
  have he : (List.finRange n).toFinset = univ := by ext; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange n),he]
  rfl

theorem total_pairs : total (multiplicity d) (pairs n) = mass d + mass d := by
  have h (l : List (Fin n)) :
      total (multiplicity d) (l.product [false,true]) = (l.map d).sum+(l.map d).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change d i + (d i + total (multiplicity d) (l.product [false,true])) =
        d i + (l.map d).sum + (d i + (l.map d).sum)
      rw [ih]
      omega
  simpa only [mass_finRange,pairs] using h (List.finRange n)

theorem number_pairs : number (multiplicity d) (pairs n) (distinguished d) = mass d := by
  have h (l : List (Fin n)) :
      number (multiplicity d) (l.product [false,true]) (distinguished d) = (l.map d).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change 0+(d i+number (multiplicity d) (l.product [false,true]) (distinguished d)) =
        d i + (l.map d).sum
      rw [ih,zero_add]
  simpa only [mass_finRange,pairs] using h (List.finRange n)

def matrix (η : ℂ) (z : ℝ) (ζ δ : Variables n) :=
  raw (multiplicity d) η z (centers η ζ δ) (pairs n) 0

def pairFrame (η : ℂ) (ζ δ : Variables n) :=
  frame (multiplicity d) η (centers η ζ δ) (pairs n) (distinguished d)

theorem simple_pairs (α : Angle) (hd : ∀ j, 0 < d j) {ζ δ : Variables n}
    {v : Vector (multiplicity d)} (h : LocalLine.Simple (matrix d α.η z ζ) (distinguished d) δ v) :
    (pairFrame d α.η ζ δ v).Line (Q.hyperbolic α.t) z :=
  simple_line (multiplicity d) (z:=z) (ξ:=centers α.η ζ δ) (x:=distinguished d) (w:=v)
    (fun i => hd i.1) (Physical.sinh α.t) α.nonzero rfl
    (pairs_nodup n) mem_pairs ⟨h.normalized,h.nonzero,h.eigen,h.unique⟩

theorem closure_pairs (α : Angle) (hd : ∀ j, 0 < d j) {ζ δ : Variables n}
    {w : Vector (multiplicity d)} (h : LocalLine.Simple (matrix d α.η z ζ) (distinguished d) δ w)
    (v : ℕ) (hv : 1 ≤ v) (hvs : v < α.s) (y : ℂ) :
    (pairFrame d α.η ζ δ w).q (Q.hyperbolic α.t) z (α.s+v) y =
      (pairFrame d α.η ζ δ w).q (Q.hyperbolic α.t) z (α.s-v) y +
      2*(-1:ℂ)^(α.p*mass d)*cosh ((α.s:ℂ)*z/2) *
      (pairFrame d α.η ζ δ w).q (Q.hyperbolic α.t) z v (y+α.s*α.η) := by
  have hl := simple_pairs d α hd h
  have he := frame_closure α.model α.coprime (z:=z) (B:=pairFrame d α.η ζ δ w)
    hl ((blocks_length _ _).trans (total_pairs d))
    ((count_unpacked _ _ _).trans (number_pairs d)) v hv hvs y
  rw [α.model.eta_zero] at he
  exact he

end Expansion
#print axioms XXZ.StringsIX.QtmClose.Expansion.simple_line
#print axioms XXZ.StringsIX.QtmClose.Expansion.eigenvalue
#print axioms XXZ.StringsIX.QtmClose.Expansion.simple_closure
#print axioms XXZ.StringsIX.QtmClose.Expansion.number_pairs
#print axioms XXZ.StringsIX.QtmClose.Expansion.simple_pairs
#print axioms XXZ.StringsIX.QtmClose.Expansion.closure_pairs
end XXZ.StringsIX.QtmClose
end
