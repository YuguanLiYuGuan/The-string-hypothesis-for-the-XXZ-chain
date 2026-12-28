import Bridge.CluDec

/-! Bounding the normalized correlation supremum of 03_gibbs.tex. -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Clu
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered
variable {N : ℕ} {J : ℝ} {h : ℕ → Physical N} {l : ℕ}

theorem mean_product_bound {K X Y : Physical N} (hK : IsSelfAdjoint K)
    (hx : 0 ≤ X) (hm : mean K X = 1) (hc : Commute X Y) :
    ‖mean K (X * Y)‖ ≤ ‖Y‖ := by
  let w := mean K (X * Y)
  let Z := star w • Y
  have hz : Commute X Z := hc.smul_right _
  have hs : Commute X (star Z) := by
    have ht := hz.star_star
    rwa [(IsSelfAdjoint.of_nonneg hx).star_eq] at ht
  have ha : IsSelfAdjoint (Z + star Z) := by
    change star (Z + star Z) = _
    rw [star_add, star_star, add_comm]
  have ht := Commute.mul_nonneg hx (sub_nonneg.2 (le_scalar ha))
    (((Commute.one_right X).smul_right _).sub_right (hz.add_right hs))
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_nonneg] at ht
  have hb := mean_mono hK ht
  have hu : X * star Z = (X * Z)ᴴ := by
    rw [← Matrix.star_eq_conjTranspose, star_mul, (IsSelfAdjoint.of_nonneg hx).star_eq, hs.eq]
  have hd : mean K (X * Z) = ((‖w‖^2 : ℝ) : ℂ) := by
    rw [show Z = star w • Y from rfl, Matrix.mul_smul, mean_smul]
    change star w * w = _
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Matrix.mul_add, mean_add, hu, mean_star hK, hd, mean_smul, hm, mul_one,
    Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_re] at hb
  have h₁ := hb.trans (norm_add_le _ _)
  rw [norm_star, show ‖Z‖ = ‖w‖ * ‖Y‖ by rw [show Z = star w • Y from rfl, norm_smul, norm_star]] at h₁
  change ‖w‖ ≤ _
  rcases eq_zero_or_norm_pos w with h0 | h0
  · rw [h0, norm_zero]; exact norm_nonneg _
  · apply le_of_mul_le_mul_left _ h0
    nlinarith

/-- A chain family H contains one exponent per length. The suffix from a is
the free subinterval, with maximally mixed unused sites. -/
def gapValues (H : ∀ N, ℕ → Physical N) (J : ℝ) (l : ℕ) : Set ℝ :=
  {v | ∃ (n a p : ℕ) (X X' Y : Physical n), a ≤ p ∧ p + l ≤ n ∧
    Supp {k | k < p} X ∧ Supp {k | k < p} X' ∧ Supp {k | p + l ≤ k} Y ∧
    0 ≤ X ∧ 0 ≤ X' ∧ mean (ham (H n) a n) X = 1 ∧ mean (ham (H n) a n) X' = 1 ∧
    ‖X‖ ≤ capT J ∧ ‖X'‖ ≤ capT J ∧ ‖Y‖ ≤ 1 ∧
    v = ‖mean (ham (H n) a n) (X * Y) - mean (ham (H n) a n) (X' * Y)‖}

def gapSup (H : ∀ N, ℕ → Physical N) (J : ℝ) (l : ℕ) : ℝ := sSup (gapValues H J l)

variable {H : ∀ N, ℕ → Physical N} (hH : ∀ n, Links J (H n))
include hH

theorem gapValues_zero (l : ℕ) : 0 ∈ gapValues H J l := by
  have hb : ‖(1 : Physical l)‖ ≤ capT J := by rw [norm_unit]; linarith [capT_ge (hH l).nonneg]
  have hu := mean_unit (ham_self (hH l) 0 l)
  exact ⟨l,0,0,1,1,0,le_rfl,by omega,Supp.one,Supp.one,Supp.zero,zero_le_one,zero_le_one,
    hu,hu,hb,hb,by simp,by simp⟩

theorem gapValues_le (l : ℕ) : 2 ∈ upperBounds (gapValues H J l) := by
  rintro _ ⟨n,a,p,X,X',Y,_,_,hs,hs',hy,hx,hx',hm,hm',_,_,hY,rfl⟩
  have hk := ham_self (hH n) a n
  exact (norm_sub_le _ _).trans ((add_le_add
    ((mean_product_bound hk hx hm (comm_of_sep p hs (hy.right (by omega)))).trans hY)
    ((mean_product_bound hk hx' hm' (comm_of_sep p hs' (hy.right (by omega)))).trans hY)).trans (by norm_num))

theorem gapSup_mem (l : ℕ) : 0 ≤ gapSup H J l ∧ gapSup H J l ≤ 2 :=
  ⟨le_csSup ⟨2, gapValues_le hH l⟩ (gapValues_zero hH l),
    csSup_le ⟨0, gapValues_zero hH l⟩ (gapValues_le hH l)⟩

#print axioms gapSup_mem
end XXZ.AnnalsGibbs.TBA.Bridge.Clu

