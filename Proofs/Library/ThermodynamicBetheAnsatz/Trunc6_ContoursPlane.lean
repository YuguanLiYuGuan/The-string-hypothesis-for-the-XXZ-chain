import AnnalsGibbs.ClaudeTBATrunc2
import AnnalsGibbs.ClaudeTBATrunc5
import AnnalsGibbs.ClaudeTBAPsiD
import AnnalsGibbs.ClaudeTBATie
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
The terms of (2.8) on the common contours (13b_precision.tex:205-250 and 335-350).

The exponent of the edge l is 𝓛_l = log|φ| - V - V at the two vertices of the edge, where V is the potential of the limiting
measure of the zeros of Q.  A finite list of comparisons (τ,k,l) is given: at the spectral parameter w + τ the edge k dominates
the edge l.  One list serves all rows; the shift τ belongs to the row.  Let 𝓛_k - 𝓛_l ≥ γ > 0 at w + τ for almost every w in a
neighbourhood U of a compact set K.  Let the points p contain the zeros in U of all required translates of Q, with multiplicity.
Then for every small r₀ and all large L the quotient of the terms, |Y_l/Y_k|, is at most e^{-cL} at every point of K outside the
discs of `Trunc.Discs`, in particular on the boundary of their union, for every c < rγ, r = 1 or 2.  If the discs about at most m₀
points of an unmarked component are shrunk to radii in [e^{-c₂L}, 2e^{-c₂L}), the same holds with c - 2m₀c₂ in place of c.  No
hypothesis on the number of the points is used.

The limit is taken along an arbitrary filter.  For the filter `Raw.likely` the statements hold with probability tending to one.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Seg Lim Axis
open Har (EdgeReg c₀_good reg_line reg_circ reg_plane)
open scoped LogQuad

/-! ### The terms and their exponents -/

/-- The shift (2l-1)it of the vertex l, Q_l(w) = Q(w + (2l-1)it). -/
def sh (t : ℝ) (l : ℕ) : ℂ := ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I

/-- 𝓛_l(w) = log|𝗌(u_l)| - V(2u_l - η) - V(2u_l + η), u_l = w/2 + lη, η = it. -/
def expo (s : ℂ → ℂ) (η : ℂ) (t : ℝ) (V : ℂ → ℝ) (l : ℕ) (w : ℂ) : ℝ :=
  Real.log ‖s (w/2 + l*η)‖ - V (w + sh t l) - V (w + sh t (l+1))

/-- The term Y_l(w) = h_l(w)/(Q_l(w) Q_{l+1}(w)) of (2.8). -/
def term (h : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (t : ℝ) (l : ℕ) (w : ℂ) : ℂ := Yr (fun l => h l w) (fun l => Q (w + sh t l)) l

theorem term_lg {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {t : ℝ} {l : ℕ} {w : ℂ} (N : ℝ) (h1 : h l w ≠ 0) (h2 : Q (w + sh t l) ≠ 0)
    (h3 : Q (w + sh t (l+1)) ≠ 0) :
    term h Q t l w ≠ 0 ∧ lg N (term h Q t l w) = lg N (h l w) - (lg N (Q (w + sh t l)) + lg N (Q (w + sh t (l+1)))) := by
  refine ⟨div_ne_zero h1 (mul_ne_zero h2 h3), ?_⟩
  rw [← lg_mul h2 h3, ← lg_div h1 (mul_ne_zero h2 h3)]
  rfl

/-- The four vertices of the two edges of a comparison (τ,k,l). -/
def verts (q : ℂ × ℕ × ℕ) : Finset ℕ := {q.2.1, q.2.1 + 1, q.2.2, q.2.2 + 1}

/-- F_ij = Q_i Q_j Σ_{l=i}^{j-1} Y_l, (2.8). -/
theorem fused_eq (h : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (t : ℝ) (i j : ℕ) (w : ℂ) :
    fused h Q t i j w = Q (w + sh t i) * Q (w + sh t j) * ∑ l ∈ Finset.Ico i j, term h Q t l w := rfl

/-- If the terms of the edges l ≠ k are at most ε|Y_k|, then F_ij = Q_i Q_j Y_k up to the relative error (j-i)ε. -/
theorem fused_rel {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {t : ℝ} {i j k : ℕ} {w : ℂ} {ε : ℝ} (hk : k ∈ Finset.Ico i j) (hε : 0 ≤ ε)
    (H : ∀ l ∈ Finset.Ico i j, l ≠ k → ‖term h Q t l w‖ ≤ ε * ‖term h Q t k w‖) :
    ‖fused h Q t i j w - Q (w + sh t i) * Q (w + sh t j) * term h Q t k w‖ ≤
      ((j - i : ℕ) : ℝ) * ε * ‖Q (w + sh t i) * Q (w + sh t j) * term h Q t k w‖ := by
  rw [fused_eq, ← Finset.add_sum_erase _ _ hk, mul_add, add_sub_cancel_left, norm_mul, norm_mul (_ * _) (term h Q t k w)]
  have h1 : ‖∑ l ∈ (Finset.Ico i j).erase k, term h Q t l w‖ ≤ ((j - i : ℕ) : ℝ) * (ε * ‖term h Q t k w‖) := by
    refine (norm_sum_le_of_le _ fun l hl => H l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (((Finset.Ico i j).erase k).card : ℝ) ≤ ((j - i : ℕ) : ℝ) := by
      rw [← Nat.card_Ico]; exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  calc _ ≤ ‖Q (w + sh t i) * Q (w + sh t j)‖ * (((j - i : ℕ) : ℝ) * (ε * ‖term h Q t k w‖)) := by gcongr
    _ = _ := by ring

section General
variable {Λ : Type*} {F : Filter Λ} {s c : ℂ → ℂ} {η : ℂ} {t : ℝ} {n : Λ → ℕ} {K U : Set ℂ} {τ : ℂ}

/-- If the points p contain the zeros in U of the translate Q_v(·+τ) with multiplicity, then this translate does not vanish at any
point of U that is none of the points. -/
theorem vertex_ne {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) {ι : Type*} [Fintype ι] {p : ι → ℂ} {v : ℕ}
    (hp : ∀ u ∈ U, analyticOrderAt (fun z => Q (z + τ + sh t v)) u ≤ mul p u) {w : ℂ} (hw : w ∈ U) (hwp : ∀ i, p i ≠ w) :
    Q (w + τ + sh t v) ≠ 0 :=
  ne_zero_of_mul (f := fun z => Q (z + τ + sh t v))
    ((hQ.comp (by fun_prop : Differentiable ℂ fun z => z + τ + sh t v)).analyticAt w) (hp w hw) hwp

/-- N⁻¹ log|h_l| → log|𝗌(u_l)| uniformly on compact sets where the factors of h_l do not vanish, N = rL. -/
theorem h_unif₀ (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0) (hK : IsCompact K)
    (hreg : ∀ w ∈ K, EdgeReg s c η w) (hn : Tendsto n F atTop) (l : ℕ) :
    TendstoUniformlyOn (fun a w => lg ((e.r * n a : ℕ) : ℝ) (e.h s c η (n a) l w)) (fun w => Real.log ‖s (w/2 + l*η)‖) F K := by
  have hKU : K ⊆ K := subset_rfl
  obtain ⟨h1, h2⟩ := c₀_good e hs hc hη hreg l
  have h3 : ContinuousOn (fun w => Real.log ‖e.c₀ s c η l w‖) K :=
    ((h2.continuousOn.mono hKU).norm).log fun w hw => norm_ne_zero_iff.2 (h1 w (hKU hw))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn h3
  have h4 : Tendsto (fun a => ((e.r * n a : ℕ) : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp (e.tendsto_rL.comp hn)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h4.eventually_gt_atTop (|M| / ε), h4.eventually_gt_atTop 0] with a ha h0 w hw
  have h5 : s (w/2 + l*η) ≠ 0 := (hreg w (hKU hw)).s_ne l
  have h6 : lg ((e.r * n a : ℕ) : ℝ) (e.h s c η (n a) l w) - Real.log ‖s (w/2 + l*η)‖ =
      Real.log ‖e.c₀ s c η l w‖ / ((e.r * n a : ℕ) : ℝ) := by
    unfold lg
    rw [e.h_eq, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 (h1 w (hKU hw))) (pow_ne_zero _ (norm_ne_zero_iff.2 h5)),
      Real.log_pow, add_div, mul_div_assoc, mul_div_cancel₀ _ h0.ne']
    ring
  rw [dist_comm, Real.dist_eq, h6, abs_div, abs_of_pos h0, div_lt_iff₀ h0]
  have h7 := hM w hw
  rw [Real.norm_eq_abs] at h7
  rw [div_lt_iff₀ hε] at ha
  linarith [le_abs_self M, mul_comm ε ((e.r * n a : ℕ) : ℝ)]

theorem h_unif (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0) (hK : IsCompact K)
    (hreg : ∀ w ∈ K, EdgeReg s c η (w + τ)) (hn : Tendsto n F atTop) (l : ℕ) :
    TendstoUniformlyOn (fun a w => lg ((e.r * n a : ℕ) : ℝ) (e.h s c η (n a) l (w + τ)))
      (fun w => Real.log ‖s ((w + τ)/2 + l*η)‖) F K := by
  have h1 := h_unif₀ e hs hc hη (hK.image (by fun_prop : Continuous fun w => w + τ))
    (by rintro _ ⟨w, hw, rfl⟩; exact hreg w hw) hn l
  exact (h1.comp fun w => w + τ).mono (subset_preimage_image _ _)

variable {Y : Type*} [MeasurableSpace Y] {ζ : Y → OnePoint ℂ} {k : ℂ → Y → ℝ} {kT : ℝ → ℂ → Y → ℝ}
  {FT : ℝ → ℂ → OnePoint ℂ → ℝ} {r₁ : ℝ} {ι : Λ → Type*} [∀ a, Fintype (ι a)] {p : ∀ a, ι a → ℂ}
  {A : Finset (ℂ × ℕ × ℕ)} {γ : ℝ} {μ : Λ → Measure Y} [∀ a, IsFiniteMeasure (μ a)] {μ₀ : Measure Y}
  [IsFiniteMeasure μ₀] {Q : Λ → ℂ → ℂ} {κ : Λ → ℝ}

/-- **The comparison of the terms** up to the cost of the truncation, for a finite list of triples (τ,k,l) with 𝓛_k - 𝓛_l ≥ γ at
w + τ for almost every w ∈ U: |Y_l(w+τ)| ≤ e^{-(Nγ' - 2 cost)} |Y_k(w+τ)|, N = rL, at every w ∈ K that is none of the points. -/
theorem edges (hk : LogKer ζ k kT FT r₁) (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0)
    (hn : Tendsto n F atTop)
    (hμ : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun a => ∫ y, f (ζ y) ∂(μ a)) F (𝓝 (∫ y, f (ζ y) ∂μ₀)))
    (hQ : ∀ a, Differentiable ℂ (Q a)) (hlg : ∀ a z, Q a z ≠ 0 → lg ((e.r * n a : ℕ) : ℝ) (Q a z) = pot k (μ a) z + κ a)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hreg : ∀ q ∈ A, ∀ w ∈ U, EdgeReg s c η (w + q.1))
    (hD : ∀ q ∈ A, ∀ᵐ w, w ∈ U → γ ≤ expo s η t (pot k μ₀) q.2.1 (w + q.1) - expo s η t (pot k μ₀) q.2.2 (w + q.1))
    (hp : ∀ᶠ a in F, ∀ q ∈ A, ∀ v ∈ verts q, ∀ u ∈ U, analyticOrderAt (fun z => Q a (z + q.1 + sh t v)) u ≤ mul (p a) u)
    {γ' : ℝ} (hγ : γ' < γ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ a in F, ∀ w ∈ K, (∀ i, p a i ≠ w) → ∀ q ∈ A,
      ‖term (e.h s c η (n a)) (Q a) t q.2.2 (w + q.1)‖ ≤
        Real.exp (-(((e.r * n a : ℕ) : ℝ) * γ' - 2 * cost (p a) r w)) * ‖term (e.h s c η (n a)) (Q a) t q.2.1 (w + q.1)‖ := by
  have key : ∀ q ∈ A, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ a in F, ∀ w ∈ K, (∀ i, p a i ≠ w) →
      ‖term (e.h s c η (n a)) (Q a) t q.2.2 (w + q.1)‖ ≤
        Real.exp (-(((e.r * n a : ℕ) : ℝ) * γ' - 2 * cost (p a) r w)) *
          ‖term (e.h s c η (n a)) (Q a) t q.2.1 (w + q.1)‖ := fun q hq => by
    have hreg := hreg q hq
    have hD := hD q hq
    have hp := hp.mono fun a ha => ha q hq
    obtain ⟨τ, k₁, k₂⟩ := q
    simp only at hreg hD hp ⊢
    let v : Fin 4 → ℕ := ![k₁, k₁ + 1, k₂, k₂ + 1]
    let σ : Fin 4 → ℝ := ![-1, -1, 1, 1]
    have hv : ∀ j, v j ∈ verts (τ, k₁, k₂) := fun j => by fin_cases j <;> simp [v, verts]
    have hsc : ∀ l : ℕ, ContinuousOn (fun w => Real.log ‖s ((w + τ)/2 + l*η)‖) U := fun l =>
      (((hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => (w + τ)/2 + l*η)).continuous.norm).continuousOn).log fun w hw =>
        norm_ne_zero_iff.2 ((hreg w hw).s_ne l)
    have hsum : ∀ V : ℂ → ℝ, ∀ w, ∑ j, σ j * V (w + (τ + sh t (v j))) =
        -V (w + τ + sh t k₁) - V (w + τ + sh t (k₁+1)) + V (w + τ + sh t k₂) + V (w + τ + sh t (k₂+1)) := fun V w => by
      simp only [Fin.sum_univ_four, σ, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc]
      ring
    have hmax : ∑ j, max (σ j) 0 = 2 := by
      simp only [Fin.sum_univ_four, σ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hzero : ∑ j, σ j = 0 := by
      simp only [Fin.sum_univ_four, σ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    obtain ⟨r₂, h2, H⟩ := hk.compare (l := F) (N := fun a => ((e.r * n a : ℕ) : ℝ)) (fun _ => Nat.cast_nonneg _) hμ (κ := κ) hQ
      hlg (s := σ) (a := fun j => τ + sh t (v j)) hzero
      (S := fun a w => lg ((e.r * n a : ℕ) : ℝ) (e.h s c η (n a) k₁ (w + τ)) -
        lg ((e.r * n a : ℕ) : ℝ) (e.h s c η (n a) k₂ (w + τ)))
      (S₀ := fun w => Real.log ‖s ((w + τ)/2 + k₁*η)‖ - Real.log ‖s ((w + τ)/2 + k₂*η)‖) hK hU hKU ((hsc k₁).sub (hsc k₂))
      ((h_unif e hs hc hη hK (fun w hw => hreg w (hKU hw)) hn k₁).sub
        (h_unif e hs hc hη hK (fun w hw => hreg w (hKU hw)) hn k₂)) (γ := γ)
      (hD.mono fun w hw hwU => by
        rw [hsum]
        have := hw hwU
        unfold expo at this
        linarith) (hp.mono fun a ha j u hu => by simpa only [add_assoc] using ha (v j) (hv j) u hu) hγ
    filter_upwards [Ioc_mem_nhdsGT h2] with r hr
    filter_upwards [H r hr.1 hr.2, (e.tendsto_rL.comp hn).eventually_gt_atTop 0] with a ha hna w hw hwp
    obtain ⟨h3, h4⟩ := ha w hw hwp
    have hN : (0:ℝ) < ((e.r * n a : ℕ) : ℝ) := by exact_mod_cast hna
    rw [hmax, hsum (fun z => lg ((e.r * n a : ℕ) : ℝ) (Q a z))] at h4
    simp only [← add_assoc] at h3
    have q1 : Q a (w + τ + sh t k₁) ≠ 0 := h3 0
    have q2 : Q a (w + τ + sh t (k₁+1)) ≠ 0 := h3 1
    have q3 : Q a (w + τ + sh t k₂) ≠ 0 := h3 2
    have q4 : Q a (w + τ + sh t (k₂+1)) ≠ 0 := h3 3
    have hh : ∀ l, e.h s c η (n a) l (w + τ) ≠ 0 := fun l => by
      rw [e.h_eq]
      exact mul_ne_zero ((c₀_good e hs hc hη (U := {w + τ}) (fun z hz => by rw [hz]; exact hreg w (hKU hw)) l).1 _ rfl)
        (pow_ne_zero _ ((hreg w (hKU hw)).s_ne l))
    obtain ⟨t1, e1⟩ := term_lg ((e.r * n a : ℕ) : ℝ) (hh k₁) q1 q2
    obtain ⟨t2, e2⟩ := term_lg ((e.r * n a : ℕ) : ℝ) (hh k₂) q3 q4
    have h5 : γ' - 2 * (cost (p a) r w / ((e.r * n a : ℕ) : ℝ)) ≤
        lg ((e.r * n a : ℕ) : ℝ) (term (e.h s c η (n a)) (Q a) t k₁ (w + τ)) -
          lg ((e.r * n a : ℕ) : ℝ) (term (e.h s c η (n a)) (Q a) t k₂ (w + τ)) := by rw [e1, e2]; linarith
    have h6 : ((e.r * n a : ℕ) : ℝ) * γ' - 2 * cost (p a) r w ≤ Real.log ‖term (e.h s c η (n a)) (Q a) t k₁ (w + τ)‖ -
        Real.log ‖term (e.h s c η (n a)) (Q a) t k₂ (w + τ)‖ := by
      have h7 := mul_le_mul_of_nonneg_left h5 hN.le
      unfold lg at h7
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hN.ne', mul_div_cancel₀ _ hN.ne', mul_left_comm, mul_div_cancel₀ _ hN.ne'] at h7
      exact h7
    calc ‖term (e.h s c η (n a)) (Q a) t k₂ (w + τ)‖ = Real.exp (Real.log ‖term (e.h s c η (n a)) (Q a) t k₂ (w + τ)‖) :=
          (Real.exp_log (norm_pos_iff.2 t2)).symm
      _ ≤ Real.exp (-(((e.r * n a : ℕ) : ℝ) * γ' - 2 * cost (p a) r w) +
            Real.log ‖term (e.h s c η (n a)) (Q a) t k₁ (w + τ)‖) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log (norm_pos_iff.2 t1)]
  filter_upwards [(eventually_all_finset A).2 key] with r hr
  filter_upwards [(eventually_all_finset A).2 hr] with a ha w hw hwp q hq
  exact ha q hq w hw hwp

/-! ### Outside the discs -/

/-- An estimate P(L,ε,w) with relative size ε = e^{-cL} holds outside the discs (13b_precision.tex:227-250) and at the second
scale (13b_precision.tex:335-347), where δ_L = e^{-2b_L} and m_L = √(L/b_L).  For every c₁ < γ and every small r₀:

First part: for all large L, P(L,e^{-c₁L},w) holds at all points w of K outside the interior of the union E of the enlarged
dilations and of the discs about the points, whatever radii are chosen in `Discs`.

Second part: for all m₀ and c₂ > 0 and all large L, P(L,e^{-(c₁-2m₀c₂)L},w) holds at all points w of K that lie in a component
of E without dilations, with at most m₀ of the points, and outside the interiors of new discs about these points with radii in
[e^{-c₂L}, 2e^{-c₂L}).  For (2m₀+1)c₂ < c₁ the relative size is o(e^{-c₂L}). -/
def OffDiscs (F : Filter Λ) (n : Λ → ℕ) (b : Λ → ℝ) (p : ∀ a, ι a → ℂ) (K : Set ℂ) (γ : ℝ) (P : Λ → ℝ → ℂ → Prop) : Prop :=
  ∀ c₁ < γ, ∀ᶠ r₀ in 𝓝[>] (0:ℝ),
    (∀ᶠ a in F, ∀ S : Discs (p a) (n a) (√(n a / b a)) (Real.exp (-2 * b a)) r₀,
      ∀ w ∈ K, w ∉ interior S.E → P a (Real.exp (-(c₁ * n a))) w) ∧
    ∀ (m₀ : ℕ) (c₂ : ℝ), 0 < c₂ → ∀ᶠ a in F,
      ∀ (S : Discs (p a) (n a) (√(n a / b a)) (Real.exp (-2 * b a)) r₀) (z₀ : ℂ),
        Disjoint (connectedComponentIn S.E z₀) S.dil → (S.inC z₀).card ≤ m₀ →
        ∀ ρ' : ι a → ℝ, (∀ i, ρ' i ∈ Ico (Real.exp (-(c₂ * n a))) (2 * Real.exp (-(c₂ * n a)))) →
          ∀ w ∈ K, w ∈ connectedComponentIn S.E z₀ \ interior (S.small z₀ ρ') → P a (Real.exp (-((c₁ - 2 * m₀ * c₂) * n a))) w

theorem OffDiscs.mono {b : Λ → ℝ} {P P' : Λ → ℝ → ℂ → Prop} (H : OffDiscs F n b p K γ P)
    (h : ∀ a ε w, 0 ≤ ε → P a ε w → P' a ε w) : OffDiscs F n b p K γ P' := fun c₁ hc => (H c₁ hc).mono fun _ h1 =>
  ⟨h1.1.mono fun a h2 S w hw hwE => h a _ w (Real.exp_pos _).le (h2 S w hw hwE),
    fun m₀ c₂ hc₂ => (h1.2 m₀ c₂ hc₂).mono fun a h2 S z₀ hz hm ρ' hρ' w hw hwE =>
      h a _ w (Real.exp_pos _).le (h2 S z₀ hz hm ρ' hρ' w hw hwE)⟩

/-- **The fused sums on the contours**: if the edge k dominates all other edges of the arc from i to j at w + τ, then there
F_ij = Q_i Q_j Y_k up to the relative error (j-i)e^{-cL}. -/
theorem OffDiscs.arc {b : Λ → ℝ} {h : Λ → ℕ → ℂ → ℂ}
    (H : OffDiscs F n b p K γ fun a ε w => ∀ q ∈ A,
      ‖term (h a) (Q a) t q.2.2 (w + q.1)‖ ≤ ε * ‖term (h a) (Q a) t q.2.1 (w + q.1)‖)
    {i j k : ℕ} (hk : k ∈ Finset.Ico i j) (hA : ∀ l ∈ Finset.Ico i j, l ≠ k → (τ, k, l) ∈ A) :
    OffDiscs F n b p K γ fun a ε w => ‖fused (h a) (Q a) t i j (w + τ) -
        Q a (w + τ + sh t i) * Q a (w + τ + sh t j) * term (h a) (Q a) t k (w + τ)‖ ≤
      ((j - i : ℕ) : ℝ) * ε * ‖Q a (w + τ + sh t i) * Q a (w + τ + sh t j) * term (h a) (Q a) t k (w + τ)‖ := by
  refine H.mono fun a ε w hε h1 => ?_
  have h2 : ∀ l ∈ Finset.Ico i j, l ≠ k → ‖term (h a) (Q a) t l (w + τ)‖ ≤ ε * ‖term (h a) (Q a) t k (w + τ)‖ :=
    fun l hl hlk => h1 (τ, k, l) (hA l hl hlk)
  exact fused_rel hk hε h2

theorem small_log {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r₀ in 𝓝[>] (0:ℝ), 1 / Real.log (1 / r₀) ≤ ε := by
  have h1 : Tendsto (fun r : ℝ => 1 / Real.log (1 / r)) (𝓝[>] 0) (𝓝 0) := by
    simp only [one_div, Real.log_inv]
    exact tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  exact h1.eventually_le_const hε

/-- The comparison `edges` and the estimate of the cost give `OffDiscs`. -/
theorem offDiscs_of {Y : Λ → ℕ → ℂ → ℂ} {b : Λ → ℝ} {ρ : ℕ} (hρ : 0 < ρ) (hn : Tendsto n F atTop) (hb : Tendsto b F atTop)
    (hb' : Tendsto (fun a => b a / n a) F (𝓝 0))
    (H : ∀ γ' < γ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ a in F, ∀ w ∈ K, (∀ i, p a i ≠ w) → ∀ q ∈ A,
      ‖Y a q.2.2 (w + q.1)‖ ≤ Real.exp (-(((ρ * n a : ℕ) : ℝ) * γ' - 2 * cost (p a) r w)) * ‖Y a q.2.1 (w + q.1)‖) :
    OffDiscs F n b p K (ρ * γ) fun a ε w => ∀ q ∈ A, ‖Y a q.2.2 (w + q.1)‖ ≤ ε * ‖Y a q.2.1 (w + q.1)‖ := by
  have hρ' : (0:ℝ) < ρ := by exact_mod_cast hρ
  have hn' : Tendsto (fun a => (n a : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hn
  -- both parts follow from a bound cost ≤ L(ε + d) with 4ε = ργ - c₁
  intro c₁ hc₁
  set ε := (ρ * γ - c₁) / 4 with hεd
  have hε : 0 < ε := by rw [hεd]; linarith
  have hM : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ a in F, ∀ w ∈ K, (∀ i, p a i ≠ w) → ∀ d, cost (p a) r w / n a ≤ ε + d →
        ∀ q ∈ A, ‖Y a q.2.2 (w + q.1)‖ ≤ Real.exp (-((c₁ - 2 * d) * n a)) * ‖Y a q.2.1 (w + q.1)‖ := by
    have h1 : (c₁ + 2 * ε) / ρ < γ := by rw [div_lt_iff₀ hρ', hεd]; linarith
    filter_upwards [H _ h1] with r hr
    filter_upwards [hr, hn'.eventually_gt_atTop 0] with a ha hna w hw hwp d hcost q hq
    refine (ha w hw hwp q hq).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    rw [div_le_iff₀ hna] at hcost
    have h2 : ((ρ * n a : ℕ) : ℝ) * ((c₁ + 2 * ε) / ρ) = n a * (c₁ + 2 * ε) := by
      push_cast; field_simp
    rw [h2]
    linarith
  -- the conditions on L
  have hev : ∀ ε > 0, ∀ r₀ > 0, ∀ᶠ a in F, 0 < b a ∧ (0:ℝ) < n a ∧ Real.exp (-2 * b a) ≤ r₀ ∧ 2 * √(b a / n a) ≤ ε :=
      fun ε hε r₀ h0 => by
    have h1 : Tendsto (fun a => 2 * √(b a / n a)) F (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hb').const_mul 2
      simpa using this
    filter_upwards [hb.eventually_gt_atTop 0, hn'.eventually_gt_atTop 0, hb.eventually_ge_atTop (-Real.log r₀ / 2),
      h1.eventually_le_const hε] with a h2 h3 h4 h5
    refine ⟨h2, h3, ?_, h5⟩
    rw [← Real.exp_log h0]
    exact Real.exp_le_exp.2 (by linarith)
  filter_upwards [hM, small_log (half_pos hε), Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with r₀ h1 h2 h3
  constructor
  · filter_upwards [h1, hev (ε/2) (half_pos hε) r₀ h3.1] with a h4 ⟨h5, h6, h7, h8⟩ S w hw hwE q hq
    obtain ⟨g1, g2, _⟩ := S.off (Real.exp_pos _) hwE
    have h9 := h4 w hw (fun i h => ?_) 0 ?_ q hq
    · rwa [mul_zero, sub_zero] at h9
    · have := g1 i
      rw [h, dist_self] at this
      exact absurd this (not_le.2 (Real.exp_pos _))
    · have := cost_le_scale h6 h5 h7 h3.2 (S.not_heavy (Real.exp_pos _) g2) g1
      linarith
  · intro m₀ c₂ hc₂
    have h9 : ∀ᶠ a in F, 2 * b a ≤ c₂ / 2 * n a ∧ Real.log 2 ≤ c₂ / 2 * n a := by
      filter_upwards [hb'.eventually_le_const (show (0:ℝ) < c₂ / 4 by linarith), hn'.eventually_gt_atTop 0,
        hn'.eventually_ge_atTop (Real.log 2 / (c₂ / 2))] with a g1 g2 g3
      rw [div_le_iff₀ g2] at g1
      rw [div_le_iff₀ (by linarith)] at g3
      constructor <;> linarith
    filter_upwards [h1, hev (ε/2) (half_pos hε) r₀ h3.1, h9] with a h4 ⟨h5, h6, h7, h8⟩ ⟨h10, h11⟩ S z₀ hz₀ hcard ρ' hρ' w hw
      hwE q hq
    have h12 : 2 * Real.exp (-(c₂ * n a)) ≤ Real.exp (-2 * b a) := by
      have h13 : 2 * Real.exp (-(c₂ * n a)) = Real.exp (Real.log 2 + -(c₂ * n a)) := by rw [Real.exp_add, Real.exp_log two_pos]
      rw [h13]
      exact Real.exp_le_exp.2 (by linarith)
    obtain ⟨g1, g2, g3⟩ := (S.second (Real.exp_pos _) hz₀ (Real.exp_pos _) h12 hρ').2.2.1 w hwE
    rw [mul_assoc 2]
    refine h4 w hw (fun i h => ?_) _ ?_ q hq
    · have := g1 i
      rw [h, dist_self] at this
      exact absurd this (not_le.2 (Real.exp_pos _))
    · have h13 := cost_le_scale₂ h6 h5 h7 h3.2 (by nlinarith) g2 g1 (s := m₀) fun r hr => (g3 r hr).trans hcard
      linarith [h13.1, h13.2]

end General

/-! ### The three functions φ -/

section Cases
variable {Λ : Type*} {F : Filter Λ} {n : Λ → ℕ} {K U : Set ℂ} {ι : Λ → Type*} [∀ a, Fintype (ι a)] {p : ∀ a, ι a → ℂ}
  {A : Finset (ℂ × ℕ × ℕ)} {γ : ℝ} {b : Λ → ℝ}

theorem Qline_diff {m : ℕ} (r : Fin m → OnePoint ℂ) : Differentiable ℂ (Qline r) := by
  unfold Qline
  refine Differentiable.fun_finsetProd fun i _ => ?_
  generalize r i = p
  induction p using OnePoint.rec with
  | infty => exact differentiable_const _
  | coe w' => simp only [OnePoint.elim_some]; fun_prop

/-- N⁻¹ log|Q| is the potential up to a constant wherever Q does not vanish, φ(w) = w/2. -/
theorem Qline_pot (N : ℕ) {m : ℕ} (r : Fin m → OnePoint ℂ) {w : ℂ} (hw : Qline r w ≠ 0) :
    lg N (Qline r w) = pot LogQuad.kerInf (rootM N r) w + κline N r := by
  refine (Qline_lg N r fun i hi => hw ?_).2
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [hi]
  simp

/-- The exponent of the edge l at Δ = 1 is 𝓛_β(x), β = Im w + 2l. -/
theorem expo_line (μ : Measure (OnePoint ℂ)) (l : ℕ) (w : ℂ) :
    expo id Complex.I 1 (pot LogQuad.kerInf μ) l w = edgeLine (VL μ) w.re (w.im + 2*l) := by
  have e1 : w/2 + l * Complex.I = ((w.re : ℂ) + ((w.im + 2*l : ℝ) : ℂ) * Complex.I) / 2 := by
    apply Complex.ext <;> simp <;> ring
  have e2 : w + sh 1 l = (w.re : ℂ) + ((w.im + 2*l - 1 : ℝ) : ℂ) * Complex.I := by
    unfold sh; apply Complex.ext <;> simp; ring
  have e3 : w + sh 1 (l+1) = (w.re : ℂ) + ((w.im + 2*l + 1 : ℝ) : ℂ) * Complex.I := by
    unfold sh; apply Complex.ext <;> simp; ring
  unfold expo edgeLine
  rw [e2, e3, id, e1]
  rfl

/-- **The terms on the common contours at Δ = 1** (13b_precision.tex:205-250, 335-347).  The measures of the roots converge weakly
to μ₀, and for the triples (τ,k,l) of a finite list 𝓛_β(x) - 𝓛_β'(x) ≥ γ, x = Re(w+τ), β = Im(w+τ) + 2k, β' = Im(w+τ) + 2l, for
almost every w in a neighbourhood U of the compact set K, x ≠ 0 on U.  The points p contain the zeros in U of the translates
Q_v(·+τ) at the vertices v of the edges k and l, with multiplicity. -/
theorem contours_line (e : Ends) (hn : Tendsto n F atTop) {M : Λ → ℕ} (r : ∀ a, Fin (M a) → OnePoint ℂ)
    {μ₀ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ₀]
    (hμ : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun a => ∫ y, f y ∂(rootM (e.r * n a) (r a))) F (𝓝 (∫ y, f y ∂μ₀)))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (h0 : ∀ q ∈ A, ∀ w ∈ U, (w + q.1).re ≠ 0)
    (hD : ∀ q ∈ A, ∀ᵐ w : ℂ, w ∈ U →
      γ ≤ edgeLine (VL μ₀) (w + q.1).re ((w + q.1).im + 2*q.2.1) - edgeLine (VL μ₀) (w + q.1).re ((w + q.1).im + 2*q.2.2))
    (hp : ∀ᶠ a in F, ∀ q ∈ A, ∀ v ∈ verts q, ∀ u ∈ U,
      analyticOrderAt (fun z => Qline (r a) (z + q.1 + sh 1 v)) u ≤ mul (p a) u)
    (hb : Tendsto b F atTop) (hb' : Tendsto (fun a => b a / n a) F (𝓝 0)) :
    OffDiscs F n b p K (e.r * γ) fun a ε w => ∀ q ∈ A,
      ‖term (e.h id (fun _ => 1) Complex.I (n a)) (Qline (r a)) 1 q.2.2 (w + q.1)‖ ≤
        ε * ‖term (e.h id (fun _ => 1) Complex.I (n a)) (Qline (r a)) 1 q.2.1 (w + q.1)‖ := by
  refine offDiscs_of (Y := fun a => term (e.h id (fun _ => 1) Complex.I (n a)) (Qline (r a)) 1) e.r_pos hn hb hb' fun γ' hγ => ?_
  refine edges (η := Complex.I) (logKer_line one_pos) e differentiable_id (differentiable_const _) Complex.I_re hn
    (μ := fun a => rootM (e.r * n a) (r a)) (μ₀ := μ₀) hμ (fun a => Qline_diff (r a))
    (κ := fun a => κline (e.r * n a) (r a)) (fun a z hz => Qline_pot (e.r * n a) (r a) hz) hK hU hKU
    (fun q hq w hw => reg_line (h0 q hq w hw)) (fun q hq => ?_) hp hγ
  refine (hD q hq).mono fun w hw hwU => ?_
  rw [expo_line, expo_line]
  exact hw hwU

theorem Qcirc_diff {m : ℕ} (r : Fin m → ℂ ⊕ Bool) : Differentiable ℂ (Qcirc r) := by
  unfold Qcirc
  refine Differentiable.fun_finsetProd fun i _ => ?_
  rcases r i with w' | b
  · change Differentiable ℂ fun w => Complex.sin ((w - w') / 2); fun_prop
  · change Differentiable ℂ fun w => Complex.exp (cond b 1 (-1) * (Complex.I * w / 2)); fun_prop

/-- N⁻¹ log|Q| is the potential up to a constant wherever Q does not vanish, φ(w) = sin(w/2). -/
theorem Qcirc_pot (N : ℕ) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) {w : ℂ} (hw : Qcirc r w ≠ 0) :
    lg N (Qcirc r w) = pot (fun w c => kerCyl (w.re : Circ) w.im c) (rootM N (cyl ∘ r)) w + κcirc N r := by
  have h0 : ∀ i, facC w (r i) ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 hw i (Finset.mem_univ i)
  have h1 : ∀ i, Real.log ‖facC w (r i)‖ = kerCyl (w.re : Circ) w.im (cyl (r i)) +
      Sum.elim (fun w' : ℂ => |w'.im| / 2 - Real.log 2) (fun _ => 0) (r i) := fun i => by
    rcases r i with w' | b
    · change Real.log ‖Complex.sin ((w - w') / 2)‖ =
        UCirc ((w.re : Circ) - (w'.re : Circ)) (w.im - w'.im) - (|w'.im| / 2 - Real.log 2) + (|w'.im| / 2 - Real.log 2)
      rw [sub_add_cancel, ← AddCircle.coe_sub, ← Complex.sub_re, ← Complex.sub_im, UCirc_log]
    · have h2 := (facC_log (p := (w.re, w.im)) (c := .inr b) (by simp)).2
      have h3 : wL (w.re, w.im) = w := Complex.re_add_im w
      rw [h3] at h2
      exact h2
  unfold Qcirc
  rw [lg_prod _ _ _ fun i _ => h0 i]
  unfold pot κcirc
  rw [integral_rootM N _ (meas_kerCyl _ _), ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => h1 i

/-- The exponent of the edge l for Δ > 1 is 𝓛_β(x), β = Im w + 2lt. -/
theorem expo_circ (μ : Measure Cyl) (t : ℝ) (l : ℕ) (w : ℂ) :
    expo Complex.sin ((t:ℝ) * Complex.I) t (pot (fun w c => kerCyl (w.re : Circ) w.im c) μ) l w =
      edgeCirc t (VC μ) w.re (w.im + 2*l*t) := by
  have e1 : w/2 + l * ((t:ℝ) * Complex.I) = ((w.re : ℂ) + ((w.im + 2*l*t : ℝ) : ℂ) * Complex.I) / 2 := by
    apply Complex.ext <;> simp <;> ring
  have e2 : (w + sh t l).re = w.re ∧ (w + sh t l).im = w.im + 2*l*t - t := by
    unfold sh; constructor <;> simp; ring
  have e3 : (w + sh t (l+1)).re = w.re ∧ (w + sh t (l+1)).im = w.im + 2*l*t + t := by
    unfold sh; constructor <;> simp; ring
  unfold expo edgeCirc pot
  beta_reduce
  rw [e2.1, e2.2, e3.1, e3.2, e1]
  rfl

/-- **The terms on the common contours for Δ > 1** (13b_precision.tex:205-250, 335-347), φ(w) = sin(w/2), t > 0, as in
`contours_line`, for a neighbourhood U of K on which Re(w+τ) is not in πℤ. -/
theorem contours_circ (e : Ends) (t : ℝ) (hn : Tendsto n F atTop) {M : Λ → ℕ} (r : ∀ a, Fin (M a) → ℂ ⊕ Bool)
    {μ₀ : Measure Cyl} [IsFiniteMeasure μ₀]
    (hμ : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun a => ∫ y, f (zeta y) ∂(rootM (e.r * n a) (cyl ∘ r a))) F
      (𝓝 (∫ y, f (zeta y) ∂μ₀)))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (h0 : ∀ q ∈ A, ∀ w ∈ U, Real.sin (w + q.1).re ≠ 0)
    (hD : ∀ q ∈ A, ∀ᵐ w : ℂ, w ∈ U →
      γ ≤ edgeCirc t (VC μ₀) (w + q.1).re ((w + q.1).im + 2*q.2.1*t) -
        edgeCirc t (VC μ₀) (w + q.1).re ((w + q.1).im + 2*q.2.2*t))
    (hp : ∀ᶠ a in F, ∀ q ∈ A, ∀ v ∈ verts q, ∀ u ∈ U,
      analyticOrderAt (fun z => Qcirc (r a) (z + q.1 + sh t v)) u ≤ mul (p a) u)
    (hb : Tendsto b F atTop) (hb' : Tendsto (fun a => b a / n a) F (𝓝 0)) :
    OffDiscs F n b p K (e.r * γ) fun a ε w => ∀ q ∈ A,
      ‖term (e.h Complex.sin Complex.cos ((t:ℝ) * Complex.I) (n a)) (Qcirc (r a)) t q.2.2 (w + q.1)‖ ≤
        ε * ‖term (e.h Complex.sin Complex.cos ((t:ℝ) * Complex.I) (n a)) (Qcirc (r a)) t q.2.1 (w + q.1)‖ := by
  refine offDiscs_of (Y := fun a => term (e.h Complex.sin Complex.cos ((t:ℝ) * Complex.I) (n a)) (Qcirc (r a)) t) e.r_pos hn hb
    hb' fun γ' hγ => ?_
  refine edges logKer_circ e Complex.differentiable_sin Complex.differentiable_cos ?_ hn
    (μ := fun a => rootM (e.r * n a) (cyl ∘ r a)) (μ₀ := μ₀) hμ (fun a => Qcirc_diff (r a))
    (κ := fun a => κcirc (e.r * n a) (r a)) (fun a z hz => Qcirc_pot (e.r * n a) (r a) hz) hK hU hKU
    (fun q hq w hw => reg_circ (h0 q hq w hw)) (fun q hq => ?_) hp hγ
  · rw [Complex.sin_mul_I, ← Complex.ofReal_sinh, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  · refine (hD q hq).mono fun w hw hwU => ?_
    rw [expo_circ, expo_circ]
    exact hw hwU

/-- 𝓛_θ(x) = log|φ(x+iθ)| - V(x+i(θ-t)) - V(x+i(θ+t)), φ(w) = sinh(w/2), t = πα, for the potential V(θ,x) = `VC` of a measure on
the cylinder with its two ends. -/
def edgePlane (t : ℝ) (V : Circ → ℝ → ℝ) (x θ : ℝ) : ℝ :=
  Real.log ‖Complex.sinh (((x:ℂ) + θ * Complex.I) / 2)‖ - V ((θ - t : ℝ) : Circ) x - V ((θ + t : ℝ) : Circ) x

theorem Qplane_diff {m : ℕ} (r : Fin m → ℂ ⊕ Bool) : Differentiable ℂ (Qplane r) := by
  unfold Qplane
  refine Differentiable.fun_finsetProd fun i _ => ?_
  rcases r i with w' | b
  · change Differentiable ℂ fun w => Complex.sinh ((w - w') / 2); fun_prop
  · change Differentiable ℂ fun w => Complex.exp (cond b (-1) 1 * (w / 2)); fun_prop

/-- N⁻¹ log|Q| is the potential up to a constant wherever Q does not vanish, φ(w) = sinh(w/2). -/
theorem Qplane_pot (N : ℕ) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) {w : ℂ} (hw : Qplane r w ≠ 0) :
    lg N (Qplane r w) = pot (fun w c => kerCyl (w.im : Circ) w.re c) (rootM N (cylP ∘ r)) w + κplane N r := by
  have h0 : ∀ i, facP w (r i) ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 hw i (Finset.mem_univ i)
  have h1 : ∀ i, Real.log ‖facP w (r i)‖ = kerCyl (w.im : Circ) w.re (cylP (r i)) +
      Sum.elim (fun w' : ℂ => |w'.re| / 2 - Real.log 2) (fun _ => 0) (r i) := fun i => by
    rcases r i with w' | b
    · change Real.log ‖Complex.sinh ((w - w') / 2)‖ =
        UCirc ((w.im : Circ) - (w'.im : Circ)) (w.re - w'.re) - (|w'.re| / 2 - Real.log 2) + (|w'.re| / 2 - Real.log 2)
      rw [sub_add_cancel, ← AddCircle.coe_sub, ← Complex.sub_re, ← Complex.sub_im, ← log_sinh, Complex.re_add_im]
    · have h2 := (facP_log (x := w.re) (u := w.im) (c := .inr b) (by simp)).2
      rw [Complex.re_add_im] at h2
      exact h2
  unfold Qplane
  rw [lg_prod _ _ _ fun i _ => h0 i]
  unfold pot κplane
  rw [integral_rootM N _ (meas_kerCyl _ _), ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => h1 i

/-- The exponent of the edge l for |Δ| < 1 is 𝓛_θ(x), θ = Im w + 2lt. -/
theorem expo_plane (μ : Measure Cyl) (t : ℝ) (l : ℕ) (w : ℂ) :
    expo Complex.sinh ((t:ℝ) * Complex.I) t (pot (fun w c => kerCyl (w.im : Circ) w.re c) μ) l w =
      edgePlane t (VC μ) w.re (w.im + 2*l*t) := by
  have e1 : w/2 + l * ((t:ℝ) * Complex.I) = ((w.re : ℂ) + ((w.im + 2*l*t : ℝ) : ℂ) * Complex.I) / 2 := by
    apply Complex.ext <;> simp <;> ring
  have e2 : (w + sh t l).re = w.re ∧ (w + sh t l).im = w.im + 2*l*t - t := by
    unfold sh; constructor <;> simp; ring
  have e3 : (w + sh t (l+1)).re = w.re ∧ (w + sh t (l+1)).im = w.im + 2*l*t + t := by
    unfold sh; constructor <;> simp; ring
  unfold expo edgePlane pot
  beta_reduce
  rw [e2.1, e2.2, e3.1, e3.2, e1]
  rfl

/-- **The terms on the common contours for |Δ| < 1** (13b_precision.tex:205-250, 335-347), φ(w) = sinh(w/2), t = πα, as in
`contours_line`. -/
theorem contours_plane (e : Ends) (t : ℝ) (hn : Tendsto n F atTop) {M : Λ → ℕ} (r : ∀ a, Fin (M a) → ℂ ⊕ Bool)
    {μ₀ : Measure Cyl} [IsFiniteMeasure μ₀]
    (hμ : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun a => ∫ y, f (zeta y) ∂(rootM (e.r * n a) (cylP ∘ r a))) F
      (𝓝 (∫ y, f (zeta y) ∂μ₀)))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (h0 : ∀ q ∈ A, ∀ w ∈ U, (w + q.1).re ≠ 0)
    (hD : ∀ q ∈ A, ∀ᵐ w : ℂ, w ∈ U →
      γ ≤ edgePlane t (VC μ₀) (w + q.1).re ((w + q.1).im + 2*q.2.1*t) -
        edgePlane t (VC μ₀) (w + q.1).re ((w + q.1).im + 2*q.2.2*t))
    (hp : ∀ᶠ a in F, ∀ q ∈ A, ∀ v ∈ verts q, ∀ u ∈ U,
      analyticOrderAt (fun z => Qplane (r a) (z + q.1 + sh t v)) u ≤ mul (p a) u)
    (hb : Tendsto b F atTop) (hb' : Tendsto (fun a => b a / n a) F (𝓝 0)) :
    OffDiscs F n b p K (e.r * γ) fun a ε w => ∀ q ∈ A,
      ‖term (e.h Complex.sinh Complex.cosh ((t:ℝ) * Complex.I) (n a)) (Qplane (r a)) t q.2.2 (w + q.1)‖ ≤
        ε * ‖term (e.h Complex.sinh Complex.cosh ((t:ℝ) * Complex.I) (n a)) (Qplane (r a)) t q.2.1 (w + q.1)‖ := by
  refine offDiscs_of (Y := fun a => term (e.h Complex.sinh Complex.cosh ((t:ℝ) * Complex.I) (n a)) (Qplane (r a)) t) e.r_pos hn
    hb hb' fun γ' hγ => ?_
  refine edges logKer_plane e Complex.differentiable_sinh Complex.differentiable_cosh ?_ hn
    (μ := fun a => rootM (e.r * n a) (cylP ∘ r a)) (μ₀ := μ₀) hμ (fun a => Qplane_diff (r a))
    (κ := fun a => κplane (e.r * n a) (r a)) (fun a z hz => Qplane_pot (e.r * n a) (r a) hz) hK hU hKU
    (fun q hq w hw => reg_plane (h0 q hq w hw)) (fun q hq => ?_) hp hγ
  · rw [Complex.sinh_mul_I, ← Complex.ofReal_sin, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  · refine (hD q hq).mono fun w hw hwU => ?_
    rw [expo_plane, expo_plane]
    exact hw hwU

end Cases

#print axioms OffDiscs.arc
#print axioms vertex_ne
#print axioms contours_line
#print axioms contours_circ
#print axioms contours_plane

end XXZ.AnnalsGibbs.TBA.Trunc
end
