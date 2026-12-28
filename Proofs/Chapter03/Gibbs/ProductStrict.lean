import AnnalsGibbs.ProductPivot

/-! Strict inequality at the actual hyperbolic weights. In particular,
the hypotheses do not require sin ((M+1)*a) to be nonzero. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Recovery
open Matrix Complex
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm
open Step61.Site.Fusion.Spin.MetricForm.Line Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 850000

variable {M : ℕ} {a x t : ℝ} {b : Bool}

theorem interior_nonzero
    (hp : ∀ j : ℕ, j < M →
      0 < parity b * Real.sin ((j+1:ℝ)*a) * Real.sin ((M-j:ℕ)*a)) :
    ∀ j, 0 < j → j ≤ M → p (anisotropy a) j ≠ 0 := by
  rintro (_|j) hj hk
  · omega
  rw [p_value,Nat.cast_succ]
  apply mul_ne_zero _ I_ne_zero
  apply ofReal_ne_zero.mpr
  intro he
  have hh := hp j (by omega)
  simp [he] at hh

theorem strip_strict (hM : 0 < M)
    (hp : ∀ j : ℕ, j < M →
      0 < parity b * Real.sin ((j+1:ℝ)*a) * Real.sin ((M-j:ℕ)*a))
    (hx : x ≠ 0)
    (hd : ∀ k : ℕ, 0 < k → k ≤ M → ∀ y : ℝ, |y| ≤ |t| → Real.sin (y+k*a) ≠ 0)
    (G : EndSpace M) (hg : G ≠ 0) (ht : G.trace=0) :
    let η := anisotropy a
    let v := point M b a x t
    paths η v (Line.value M b a x t) (3*M) G <
      factor M η v ^ (3*M) * Line.value M b a x t G := by
  let η := anisotropy a
  let v := point M b a x t
  let w := point M b a x (-t)
  have hp' := interior_nonzero hp
  have hs : sinh η ≠ 0 := by simpa [p,η] using hp' 1 one_pos hM
  have hi : η.re=0 := by simp [η,anisotropy]
  have hv : v.re ≠ 0 := by unfold v; rw [point_re]; exact div_ne_zero hx two_ne_zero
  have hw : w.re ≠ 0 := by unfold w; rw [point_re]; exact div_ne_zero hx two_ne_zero
  have hu : IsUnit (matrix M M η (v-w)) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro X Y he
    rw [matrix,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at he
    apply (exchange_bijective (M:=M) (N:=M) (r:=v-w) hs _ _).1 he
    · intro j
      have hn := hd (M-j.val) (by omega) (by omega) t le_rfl
      rw [show v-w=anisotropy t from delta _ _ _ _ _,
        show anisotropy t + M*η - j.val*η = (((t+(M-j.val:ℕ)*a:ℝ):ℂ))*I by
          rw [Nat.cast_sub j.isLt.le]; unfold η anisotropy;push_cast;ring,
        sinh_mul_I,←ofReal_sin]
      exact mul_ne_zero (ofReal_ne_zero.mpr hn) I_ne_zero
    · intro j
      have hn := hd (j.val+1) (by omega) (by omega) (-t) (abs_neg _).le
      rw [show v-w=anisotropy t from delta _ _ _ _ _,
        show anisotropy t - (j.val+1:ℂ)*η =
          -((((-t+(j.val+1:ℕ)*a:ℝ):ℂ))*I) by unfold η anisotropy;push_cast;ring,
        sinh_neg,sinh_mul_I,←ofReal_sin]
      exact neg_ne_zero.mpr (mul_ne_zero (ofReal_ne_zero.mpr hn) I_ne_zero)
  have hc := conservation (interior_balance hp) (mirror M b a x t) hu hs hi hw
  exact strict hc hp' hi hv hg ht

#print axioms interior_nonzero
#print axioms strip_strict
end XXZ.AnnalsGibbs.Product.Recovery
end
