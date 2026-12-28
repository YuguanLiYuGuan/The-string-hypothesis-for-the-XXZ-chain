import StringsIX.CoreBulk
import StringsIX.VarIXLog
import Bridge.Uncond

/-!
11_resonance.tex:136–148. Use the same estimates as VarIXLog and VarIXTail
at R = ⌈a log n⌉, with the actual local operators of a pass, both adjoints,
and the full infinite series μ rather than its R-term sum.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond

variable {n : ℕ} {a δ : ℝ}

/-- The integer cutoff used in 11:139. -/
def logCut (a : ℝ) (n : ℕ) := ⌈a * Real.log n⌉₊

theorem logCut_upper (hn : 1 ≤ n) (ha : 0 ≤ a) :
    (logCut a n : ℝ) ≤ (a+1) * scale n := by
  have h := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  refine (Nat.ceil_lt_add_one (mul_nonneg ha h)).le.trans ?_
  unfold scale
  linarith

theorem logCut_power (hn : 1 ≤ n) (hd : 0 < δ) (p : ℕ) (hp : (p:ℝ) ≤ δ*a) :
    (n:ℝ)^p * Real.exp (-δ * logCut a n) ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx := mul_le_mul_of_nonneg_right hp (Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn))
  have hy := mul_le_mul_of_nonneg_left (show a * Real.log n ≤ (logCut a n:ℝ) from Nat.le_ceil _) hd.le
  rw [← Real.exp_log hn', ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
  linarith only [hx, hy]

/-- Clustering bounds the truncated sum. Exponential decay alone suffices
for the error in both norms. -/
theorem Returns.logCut_both {B C γ : ℝ} {H : Product.State} {A : Translates} {z : ℕ → ℂ}
    (h : Returns H A B δ) (hH : ∀ n, IsSelfAdjoint (H n))
    (hn : 1 ≤ n) (hb : 0 ≤ B) (hd : 0 < δ) (hc : 1 ≤ C) (hg : 0 < γ)
    (h₁ : OnePoint H A z C γ) (h₂ : TwoPoint (H n) C γ)
    (ha : 0 ≤ a) (hp : 5 ≤ δ*a) :
    let Y := mainTerm (A n) (logCut a n) (∑' k, z k)
    let E := mainTerm (A n) n (∑' k, z k) - Y
    let U := Real.sqrt (truncatedCost B C γ δ a) * Real.sqrt n * (1+Real.log n)^2
    freeNorm (root H) Y ≤ U ∧ freeNorm (root H) Yᴴ ≤ U ∧
    (n:ℝ)^3 * freeNorm (root H) E ≤ B ∧ (n:ℝ)^3 * freeNorm (root H) Eᴴ ≤ B := by
  have he := seriesCost_ge hb hd
  have hc' : 0 ≤ C := zero_le_one.trans hc
  have hl : (n:ℝ) * Real.exp (-δ * logCut a n) ≤ 1 := by
    simpa only [pow_one] using logCut_power hn hd 1 (by norm_num; linarith)
  obtain ⟨hx, hy⟩ := main_log_both hn (hH n) (hb.trans he) hc hg (by positivity : 0 ≤ a+1) h₂
    (fun k _ => (h.local_bound hH hb hd hc' hg h₁ n k).increase he)
    (logCut_upper hn ha) (series_scaled hd hb (h.bulk hH hc' hg h₁) hl)
  have hD : 0 ≤ truncatedCost B C γ δ a := by unfold truncatedCost logConstant; positivity
  refine ⟨norm_of_square hD hx, norm_of_square hD hy, ?_⟩
  have h5 := logCut_power hn hd 5 (by simpa using hp)
  have hE : (n:ℝ)^3 * ((n:ℝ)^2 * B * Real.exp (-δ*logCut a n)) ≤ B := by
    linarith only [mul_le_mul_of_nonneg_right h5 hb]
  constructor
  · exact (mul_le_mul_of_nonneg_left
      (freeNorm_tail (root H) (A n) hb hd (h.decay n) _ _) (by positivity)).trans hE
  · rw [conjTranspose_sub, mainTerm_adjoint, mainTerm_adjoint]
    exact (mul_le_mul_of_nonneg_left
      (freeNorm_tail (root H) (fun k i => (A n k i)ᴴ) hb hd (h.adjoint n) _ _)
      (by positivity)).trans hE

end XXZ.AnnalsGibbs.Gibbs.Centered

namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Matrix Product Step61.Site.Fusion.Spin.Pass Centered

/-- The finite-chain estimates at either endpoint a in either direction r.
They hold in a field neighbourhood independent of the chain length. -/
theorem strip.truncated_returns {c : Model} (hs : c.strip) (b z Δ : ℝ) (a r : Bool) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ t : ℝ, a₀ ≤ t → ∃ D B : ℝ, 0 < D ∧ 0 ≤ B ∧ ∀ᶠ w in 𝓝 z, ∀ n : ℕ, 1 ≤ n →
      let Y := mainTerm (c.array r a n) (logCut t n) (c.mu a b w Δ)
      let E := mainTerm (c.array r a n) n (c.mu a b w Δ) - Y
      let U := D * Real.sqrt n * (1+Real.log n)^2
      freeNorm (rootAt b w Δ) Y ≤ U ∧ freeNorm (rootAt b w Δ) Yᴴ ≤ U ∧
      (n:ℝ)^3 * freeNorm (rootAt b w Δ) E ≤ B ∧ (n:ℝ)^3 * freeNorm (rootAt b w Δ) Eᴴ ≤ B := by
  obtain ⟨T,C,γ,δ,h⟩ := hs.localEstimates (TBA.Bridge.clusters b z Δ) a r
  obtain ⟨J,hJ⟩ := field_bound b z Δ
  have hd := h.hd
  refine ⟨5/δ, by positivity, fun t ht => ?_⟩
  have ht' : 0 ≤ t := le_trans (by positivity : (0:ℝ) ≤ 5/δ) ht
  have hp : 5 ≤ δ*t := (div_le_iff₀ hd).1 ht |>.trans_eq (mul_comm t δ)
  let B := (1+cutConstant J)*T
  have hB : 0 ≤ B := mul_nonneg (add_nonneg zero_le_one (cutConstant_pos J).le) h.hb
  let D := Real.sqrt (truncatedCost B C γ δ t)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨D+1, B, by positivity, hB, ?_⟩
  filter_upwards [hJ, h.localBounds, h.bulk, h.covariance] with w hj hr ho hc n hn
  have he := hr.xxz h.hb hj (c.array_inserted r a)
  obtain ⟨h1, h2, h3, h4⟩ := he.logCut_both (free_self b w Δ) hn hB hd h.hc h.hg ho (hc n) ht' hp
  have hu : D * Real.sqrt n * (1+Real.log n)^2 ≤ (D+1) * Real.sqrt n * (1+Real.log n)^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.sqrt_nonneg _)) (sq_nonneg _)
  exact ⟨h1.trans hu, h2.trans hu, h3, h4⟩

#print axioms strip.truncated_returns
end XXZ.StringsIX.Resonance.Model
