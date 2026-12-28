import StringsIX.HighestIXCharge
import StringsIX.HighestIXBoundary
import StringsIX.HighestIXShift

/-! Both orientations use the *same* unnormalized highest weight operator.
The levels are numbered downwards when the prescribed output is down. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

def levels (x : Bool) : Equiv.Perm (Fin c.s) := if x then Fin.revPerm else 1

def origin (e : ℂ) (x : Bool) : ℂ :=
  if x then e/2-((c.s:ℂ)-1)*c.eta 0 else 0

def position (e : ℂ) (x : Bool) (i : Fin c.s) :=
  origin c e x + (levels c x i).val * c.eta 0

theorem up (e : ℂ) (i : Fin c.s) : position c e false i = i.val * c.eta 0 := by
  simp [position,origin,levels]

theorem down (e : ℂ) (i : Fin c.s) : position c e true i = e/2-i.val * c.eta 0 := by
  have hr : (levels c true i).val + i.val + 1 = c.s := by
    simp [levels,Fin.rev];omega
  have h : ((levels c true i).val:ℂ) + i.val + 1 = c.s := by exact_mod_cast hr
  unfold position origin
  rw [ite_eq_left rfl,← h]
  ring

def step (e v : ℂ) (x y : Bool) :=
  block (levels c x) (c.eta 0) (origin c e x) (v+e/2) (x ^^ y)

theorem same (e v : ℂ) (x : Bool) (i k : Fin c.s) :
    step c e v x x i k = if i=k then sinh (v+e/2-position c e x i) else 0 := by
  have he : (levels c x i).val = (levels c x k).val ↔ i=k :=
    Fin.ext_iff.symm.trans (levels c x).injective.eq_iff
  simp [step,block,band,position,he]

theorem flip (e v : ℂ) (x : Bool) (i k : Fin c.s) :
    step c e v x (!x) i k =
      if (levels c x i).val = (levels c x k).val + 1 then sinh (position c e x i) else 0 := by
  cases x <;> rfl

theorem actual (e : ℂ) (x y : Bool) (i k : Fin c.s) :
    c.highest (x,y) e i k =
    (c.scale e)⁻¹ * step c e ((c.w-e)/2) x y i k := by
  change (c.scale e)⁻¹ * c.highestRaw (x,y) e i.castSucc k.castSucc = _
  apply congrArg ((c.scale e)⁻¹ * ·)
  by_cases h : x=y
  · subst y
    rw [same]
    cases x
    · rw [up]
      simp [Resonance.Model.highestRaw,Spin.opposite]
    rw [down,show (c.w-e)/2+e/2-(e/2-i.val*c.eta 0) = (c.w-e)/2+i.val*c.eta 0 by ring]
    simp [Resonance.Model.highestRaw,Spin.opposite]
  have he : y = !x := by cases x <;> cases y <;> simp_all
  subst y
  rw [flip]
  cases x
  · rw [up]
    simp only [Resonance.Model.highestRaw,Spin.opposite,Prod.mk.injEq,Fin.ext_iff,
      levels,Bool.false_eq_true,Bool.not_false,Fin.val_castSucc,
      Equiv.Perm.one_apply,ite_false,and_false,and_true,mul_zero,zero_add]
    by_cases hi : i.val = 0
    · simp [hi]
    split_ifs <;> first | omega | simp
  rw [down]
  simp [Resonance.Model.highestRaw,Spin.opposite,levels,Fin.rev,Fin.ext_iff]
  split_ifs <;> first | omega | simp

#print axioms actual
end XXZ.StringsIX.Highest.Ends
end
