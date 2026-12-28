import StringsIX.QtmCloseApply
import StringsIX.QtmCloseTrace
import StringsIX.ImpRank

/-! Apply the finite closure to any balanced coordinate of a
fundamental eigenline, then to the analytic thermal branch.
On the latter branch the selected coordinate has one down spin
per expanded thermal pair. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
variable (c : Resonance.Model) {ι : Type} [DecidableEq ι]
variable {n : ℕ} {z : ℝ} {B : Frame ι}

omit [DecidableEq ι] in
theorem count_total (a : List ι) (x : ι → Bool) :
    spinCount false a x + spinCount true a x = a.length := by
  induction a with
  | nil => simp [spinCount]
  | cons i a ih =>
    unfold spinCount at ih ⊢
    cases h : x i <;> simp [h] at ih ⊢ <;> omega

omit [DecidableEq ι] in
theorem count_both (a : List ι) (x : ι → Bool) (ha : a.length = n+n)
    (hx : spinCount true a x = n) : ∀ b, spinCount b a x = n := by
  have h := count_total a x
  rintro (_|_)
  · omega
  exact hx

theorem first_closure (hp : c.p.Coprime c.s) (z : ℝ) (B : Frame ι)
    (ha : B.a.length = n+n) (hx : spinCount true B.a B.x = n) :
    ClosesAtOne c B z (multiplier c.p c.s n z) := by
  intro y
  have he := column_trace c hp z B.ξ B.a y B.w B.x (count_both _ _ ha hx)
  have hs := c.two_le
  rw [show c.s-1 = c.s-2+1 by omega,B.succ,B.succ,B.succ (weights c) z 0]
  exact he

theorem frame_closure (hp : c.p.Coprime c.s) (h : B.Line (weights c) z)
    (ha : B.a.length = n+n) (hx : spinCount true B.a B.x = n) :
    Closure c B z (multiplier c.p c.s n z) :=
  closure_of_first c h ha (first_closure c hp z B ha hx)

theorem frame_trace (hp : c.p.Coprime c.s) (h : B.Line (weights c) z)
    (ha : B.a.length = n+n) (hx : spinCount true B.a B.x = n) :
    ∀ᶠ u in codiscrete ℂ, (monodromy (minor c z B u) c.s).det = 1 ∧
      (monodromy (minor c z B u) c.s).trace = multiplier c.p c.s n z :=
  physical_monodromy c h ha (first_closure c hp z B ha hx)

theorem pairs_length (n : ℕ) : (pairs n).length = n+n := by
  have h (a : List (Fin n)) : (a.product [false,true]).length = a.length+a.length := by
    induction a with
    | nil => rfl
    | cons i a ih =>
      change (a.product [false,true]).length+1+1 = a.length+1+(a.length+1)
      omega
  simpa only [pairs,List.length_finRange] using h (List.finRange n)

theorem canonical_count (n : ℕ) : spinCount true (pairs n) (Singlet.canonical n) = n := by
  have h (a : List (Fin n)) :
      spinCount true (a.product [false,true]) (Singlet.canonical n) = a.length := by
    induction a with
    | nil => rfl
    | cons i a ih =>
      change 0+(1+spinCount true (a.product [false,true]) (Singlet.canonical n)) = a.length+1
      rw [ih]
      omega
  exact (h (List.finRange n)).trans List.length_finRange

def QTM (z : ℝ) (n : ℕ) := thermal (shift_physical c) (shift_nonzero c) z n

theorem QTM_coordinate (z : ℝ) (n : ℕ) : (QTM c z n).x = Singlet.canonical n :=
  (thermal_spec (shift_physical c) (shift_nonzero c) z n).1

theorem QTM_count (z : ℝ) (b : Variables n) :
    spinCount true ((QTM c z n).frame b).a ((QTM c z n).frame b).x = n := by
  change spinCount true (pairs n) (QTM c z n).x = n
  rw [QTM_coordinate,canonical_count]

theorem QTM_closure (hp : c.p.Coprime c.s) (z : ℝ) (n : ℕ) :
    ∀ᶠ b in 𝓝 (0:Variables n), ∀ v, 1 ≤ v → v < c.s → ∀ y,
      (QTM c z n).q (c.s+v) y b = (QTM c z n).q (c.s-v) y b +
        multiplier c.p c.s n z * (QTM c z n).q v (y+c.s*c.eta 0) b := by
  filter_upwards [(QTM c z n).line] with b hb
  exact frame_closure c hp (B:=(QTM c z n).frame b) hb (pairs_length n) (QTM_count c z b)

theorem QTM_trace (hp : c.p.Coprime c.s) (z : ℝ) (n : ℕ) :
    ∀ᶠ b in 𝓝 (0:Variables n), ∀ᶠ u in codiscrete ℂ,
      let M := monodromy (minor c z ((QTM c z n).frame b) u) c.s
      M.det = 1 ∧ M.trace = multiplier c.p c.s n z := by
  filter_upwards [(QTM c z n).line] with b hb
  exact frame_trace c hp (B:=(QTM c z n).frame b) hb (pairs_length n) (QTM_count c z b)

theorem QTM_eigen (z : ℝ) (n : ℕ) :
    ∀ᶠ b in 𝓝 (0:Variables n), ∀ (m : ℕ) (y : ℂ),
      column (weights c) z (shift (weights c) b) (pairs n) m y ((QTM c z n).w b) =
        (QTM c z n).q (m+1) y b • (QTM c z n).w b :=
  thermal_eigen (shift_physical c) (shift_nonzero c) z n

#print axioms XXZ.StringsIX.QtmClose.first_closure
#print axioms XXZ.StringsIX.QtmClose.frame_closure
#print axioms XXZ.StringsIX.QtmClose.frame_trace
#print axioms XXZ.StringsIX.QtmClose.QTM_closure
#print axioms XXZ.StringsIX.QtmClose.QTM_trace
#print axioms XXZ.StringsIX.QtmClose.QTM_eigen
end XXZ.StringsIX.QtmClose
end
