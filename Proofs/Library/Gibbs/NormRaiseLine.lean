import AnnalsGibbs.NormRaiseCyclic

/-! On the two lines with fixed imaginary parts, take x=2 and x=4.
Their difference changes each spectral argument by one and leaves
v-w unchanged. A shifted sine in Line.Valid excludes the only extra
zero of the determinant.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Complex Finset Matrix
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 900000
variable {M i j : ℕ} {η v w d : ℂ}

open Step61.Site.Fusion.Spin.MetricForm
open Step61.Site.Fusion.Spin.MetricForm.Line
variable {D : Module.End ℂ (Pairs M M)} {b : Bool} {a t : ℝ}

theorem RaisesBA.shifted (h : Valid M b a t) (k : ℕ) (hk : 0 < k) (hm : k ≤ M) :
    sinh (k * anisotropy a - anisotropy t) ≠ 0 := by
  have he := h.shifted k hk hm (-t) (abs_neg _).le
  rw [show k * anisotropy a - anisotropy t =
    ((-t+k*a:ℝ):ℂ) * I by unfold anisotropy; push_cast; ring, sinh_mul_I,←ofReal_sin]
  exact mul_ne_zero (ofReal_ne_zero.mpr he) I_ne_zero

theorem RaisesBA.line_zero (h : Valid M b a t) (h0 : D (Exchange.basis M 0 0) = 0)
    (hn : ∀ x : ℝ, x ≠ 0 →
      RaisesBA (anisotropy a) (point M b a x (-t) + anisotropy a)
        (point M b a x t + anisotropy a) D) : D = 0 := by
  have he (u : ℝ) : point M b a 4 u + anisotropy a =
      point M b a 2 u + anisotropy a + 1 := by unfold point; push_cast; ring
  have h₁ := hn 2 (by norm_num)
  have h₂ := hn 4 (by norm_num)
  rw [he,he] at h₂
  refine h₁.zero h₂ h0 (sinh_off (by simp)) ?_ ?_ (by simp [anisotropy]) ?_
  · intro k hk hm
    rw [p_value]
    exact mul_ne_zero (ofReal_ne_zero.mpr (h.regular k hk (by omega))) I_ne_zero
  · rw [add_sub_add_right_eq_sub,delta]
    exact RaisesBA.shifted h
  · rw [Complex.add_re,point_re]
    norm_num [anisotropy]

theorem raisingBA_part (η w v : ℂ) (G : Pairs M M) :
    part (liftB M (L M η w) * liftA M (L M η v)) false true *ᵥ G =
      raisingBA η w v G := by
  let F : Wide M M → ℂ := fun q => input G q.1 q.2
  have hh (A : WideMatrix M M) (q : DoubleIndex M M) :
      (part A false true *ᵥ G) q = (A *ᵥ F) (false,q) := by
    simp [part,Matrix.mulVec,dotProduct,F,Fintype.sum_prod_type,input]
  funext q
  rw [hh,←Matrix.mulVec_mulVec,liftB_apply]
  simp only [liftA_apply]
  rfl

/-- The commutant argument for the off-diagonal block of L_B L_A.
The auxiliary matrix is common to all real x on the two lines. -/
theorem fixed_by_raisingBA (h : Valid M b a t) (A : PairMatrix M M)
    (hvac : A *ᵥ Exchange.basis M 0 0 = Exchange.basis M 0 0)
    (hc : ∀ x : ℝ, x ≠ 0 →
      let η := anisotropy a
      let w := point M b a x (-t)
      let v := point M b a x t
      Commute A (part (liftB M (L M η (w+η)) * liftA M (L M η (v+η))) false true)) :
    A = 1 := by
  have hz : Matrix.toLin' (A - 1) = 0 := by
    apply RaisesBA.line_zero h
    · rw [Matrix.toLin'_apply,sub_mulVec,one_mulVec,hvac,sub_self]
    intro x hx G he
    rw [Matrix.toLin'_apply,sub_mulVec,one_mulVec,sub_eq_zero] at he
    rw [Matrix.toLin'_apply,sub_mulVec,one_mulVec,←raisingBA_part,
      mulVec_mulVec,(hc x hx).eq,←mulVec_mulVec,he,sub_self]
  exact sub_eq_zero.mp (Matrix.toLin'.injective (hz.trans (map_zero _).symm))

#print axioms fixed_by_raisingBA
#print axioms RaisesBA.shifted
#print axioms RaisesBA.line_zero
#print axioms raisingBA_part
end XXZ.AnnalsGibbs.Product
end
