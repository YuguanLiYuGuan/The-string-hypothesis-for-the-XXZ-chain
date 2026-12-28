import StringsIX.HighestIXQuotient

/-! Ratio of coefficients on input height zero. The equality is
cross-multiplied, so it also holds at zeros of spectral factors. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

theorem reduce_first (hp : c.p.Coprime c.s) (v : ℂ) {m a j : ℕ}
    (hm : m < c.s) (ha : m = a + j) :
    Spin.p (c.eta 0) (a+1) * paths (c.eta 0) 0 (m+1) v j =
      Spin.p (c.eta 0) (m+1) * sinh v * paths (c.eta 0) 0 m (v+c.eta 0) j := by
  have h := cleared (c.eta 0) 0 (m+1) (a+1) j v (by omega)
  have h' := cleared (c.eta 0) 0 m a j (v+c.eta 0) ha
  rw [f_next _ a,f_next _ m,sub_zero,seg_first _ v a] at h
  rw [sub_zero] at h'
  apply mul_left_cancel₀ (mul_ne_zero (f_ne c hp (by omega : a<c.s))
    (f_ne c hp (by omega : j<c.s)))
  linear_combination h - Spin.p (c.eta 0) (m+1)*sinh v * h'

theorem initial (e v : ℂ) (a j : ℕ) (i : Fin c.s) :
    fused c e v false a j i c.topHeight =
      if i.val=j then paths (c.eta 0) 0 a (v+e/2) j else 0 := by
  rw [fused,evaluate,onLevel,Matrix.of_apply]
  simp [levels,origin,Resonance.Model.topHeight]

theorem reduce_up (hp : c.p.Coprime c.s) (e v : ℂ) {a b j : ℕ}
    (hs : a+b+2=c.s) (h : j≤a) (i : Fin c.s) :
    Spin.p (c.eta 0) (b+j+1) * fused c e v false (a+1) j i c.topHeight =
    Spin.p (c.eta 0) (b+1) * sinh (v+e/2) *
      fused c e (v+c.eta 0) false a j i c.topHeight := by
  rw [initial,initial]
  split
  · have hn : c.phase ≠ 0 := by simp [Resonance.Model.phase]
    have hh := reduce_first c hp (v+e/2) (m:=a) (a:=a-j) (j:=j) (by omega) (by omega)
    have h₁ := c.p_mirror (b+j+1) (by omega)
    have h₂ := c.p_mirror (b+1) (by omega)
    rw [show c.s-(b+j+1)=a-j+1 by omega] at h₁
    rw [show c.s-(b+1)=a+1 by omega] at h₂
    rw [h₁,h₂,
      show v+e/2+c.eta 0=v+c.eta 0+e/2 by ring] at hh
    apply mul_left_cancel₀ hn
    linear_combination -hh
  simp

#print axioms reduce_up
end XXZ.StringsIX.Highest.Ends
end
