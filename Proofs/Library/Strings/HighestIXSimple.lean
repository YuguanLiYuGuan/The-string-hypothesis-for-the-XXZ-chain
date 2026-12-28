import StringsIX.HighestIXPair

/-! No generalized eigenvector of order two independent of the
specified one. We use the exact image at zero displacement rather
than a normality hypothesis on the deformed transfer matrix. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)

theorem from_equation (z : ℝ) (q : Vec c n)
    (hr : supported c (joint c z 0 q - c.extraEntry z c.topHeight • q)) :
    supported c q := by
  intro i x
  have h := hr i x
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h
  rw [range_subspace c z q i x] at h
  apply mul_left_cancel₀ (lambda_ne c z)
  linear_combination -h

theorem simple (z : ℝ) (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi) (n : ℕ) :
    Expansion.SimpleAtZero (joint c z (n:=n)) (distinguished c n) (ref c n) := by
  intro q h
  rw [eigenvalue] at h
  let r := joint c z 0 q - c.extraEntry z c.topHeight • q
  have he : joint c z 0 r = c.extraEntry z c.topHeight • r := h
  have hr : supported c r := by
    apply from_equation c z r
    rw [he,sub_self]
    intro i x
    simp
  have hq := from_equation c z q hr
  funext ⟨i,x⟩
  by_cases hi : i = c.topHeight
  · subst i
    rw [hq c.topHeight x]
    simp [ref,distinguished,mul_comm]
  have hne : c.extraEntry z i - c.extraEntry z c.topHeight ≠ 0 :=
    sub_ne_zero.mpr fun e => (c.extra_strict hp hw z i hi).ne (congrArg norm e)
  have hr' : r (i,x) = 0 := by
    have hh := congrFun he (i,x)
    rw [act c z hr,Pi.smul_apply,smul_eq_mul] at hh
    exact (mul_eq_zero.mp (show (c.extraEntry z i - c.extraEntry z c.topHeight) * r (i,x) = 0
      by rw [sub_mul,hh,sub_self])).resolve_left hne
  change (joint c z 0 q - c.extraEntry z c.topHeight • q) (i,x) = 0 at hr'
  rw [Pi.sub_apply,act c z hq,Pi.smul_apply,smul_eq_mul,←sub_mul] at hr'
  simp [ref,hi,(mul_eq_zero.mp hr').resolve_left hne]

#print axioms from_equation
#print axioms simple
end XXZ.StringsIX.Highest
end
