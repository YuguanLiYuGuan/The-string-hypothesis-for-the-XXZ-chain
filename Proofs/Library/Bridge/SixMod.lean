import AnnalsGibbs.ClaudeTBATruncN

/-!
The modulus of the functions Ψ_U on the real axis, 13b_precision.tex:45-58, from the common contours.

The reflection of the row in the real axis exchanges the two edges whose terms dominate, hence conj Ψ(conj z) · Ψ(z) = 1 + O(ε) at
every point z such that z and conj z lie outside the discs, and the maximum principle on the components of the union of the discs
and their conjugates gives |Ψ_U(x)| = 1 + O(e^{-cL}) for all real x of the interval.  No rate for Proposition 3.2 is used.

Main results: `refl_ordinary`, `refl_terminal`, `modulus_contours`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Set Filter Metric
open scoped Topology Real ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Trunc Lim Inv
open Har (PsiO PsiT EdgeReg Rect Rect_open)
open Seg (Yr)

/-! ### The maximum principle -/

/-- A component of a closed bounded set is compact. -/
theorem comp_compact {E : Set ℂ} (hE : IsClosed E) (hb : Bornology.IsBounded E) (z : ℂ) :
    IsCompact (connectedComponentIn E z) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ (hb.subset (connectedComponentIn_subset E z))
  by_cases hz : z ∈ E
  · exact isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hz)) (closure_minimal (connectedComponentIn_subset _ _) hE))
  · rw [connectedComponentIn_eq_empty hz]; exact isClosed_empty

/-- A bound outside the interior of a finite union of discs holds at every point whose distance from the complement of the domain
is larger than the sum of the diameters. -/
theorem max_comp {κ : Type*} {T : Finset κ} {c : κ → ℂ} {r : κ → ℝ} (h0 : ∀ k ∈ T, 0 ≤ r k) {U : Set ℂ} {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G U) {δ : ℝ} (h : ∀ z ∈ U, z ∉ interior (discs T c r) → ‖G z‖ ≤ δ) {x : ℂ}
    (hx : closedBall x (∑ k ∈ T, 2 * r k) ⊆ U) : ‖G x‖ ≤ δ := by
  have hxU : x ∈ U := hx (mem_closedBall_self (Finset.sum_nonneg fun k hk => by have := h0 k hk; positivity))
  by_cases h1 : x ∈ interior (discs T c r)
  · set C := connectedComponentIn (discs T c r) x with hC
    have hxC : x ∈ C := mem_connectedComponentIn (interior_subset h1)
    have hCU : C ⊆ U := fun y hy => hx (by
      rw [mem_closedBall]
      exact dist_le_sum isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hy hxC h0)
    have hCc : IsCompact C := comp_compact discs_closed discs_bounded x
    have hf : ∀ z ∈ frontier C, ‖G z‖ ≤ δ := fun z hz => h z (hCU (hCc.isClosed.frontier_subset hz)) (by
      have h3 := frontier_comp discs_closed x hz
      rw [discs_closed.frontier_eq] at h3
      exact h3.2)
    by_cases h2 : x ∈ interior C
    · refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := interior C) (hCc.isBounded.subset interior_subset) ?_
        (fun z hz => hf z (frontier_interior_subset hz)) (subset_closure h2)
      exact (hG.mono ((closure_mono interior_subset).trans (hCc.isClosed.closure_eq.subset.trans hCU))).diffContOnCl
    · exact hf x ⟨subset_closure hxC, h2⟩
  · exact h x hxU h1

/-- |f(x)| at real x if conj f(conj z) · f(z) = 1 + O(δ) at the points z such that z and conj z lie outside the discs. -/
theorem modulus_of {ι : Type*} [Fintype ι] {p : ι → ℂ} {N m δ₀ r₀ : ℝ} (S : Discs p N m δ₀ r₀) (hδ : 0 < δ₀) {f : ℂ → ℂ}
    {x₁ x₂ τ δ : ℝ} (hδ1 : δ ≤ 1/2) (hf : DifferentiableOn ℂ f (Rect x₁ x₂ 0 τ))
    (h : ∀ z ∈ Rect x₁ x₂ 0 τ, z ∉ interior S.E → conj z ∉ interior S.E → ‖conj (f (conj z)) * f z - 1‖ ≤ δ)
    (hs : 2 * ∑ k ∈ S.idx, 2 * S.rad k < τ) {x : ℝ} (hx : x ∈ Icc x₁ x₂) : |Real.log ‖f x‖| ≤ δ := by
  let T' := S.idx.disjSum S.idx
  let c' : ((ℂ × ℝ) ⊕ ι) ⊕ ((ℂ × ℝ) ⊕ ι) → ℂ := Sum.elim (Discs.cen p) fun k => conj (Discs.cen p k)
  let r' : ((ℂ × ℝ) ⊕ ι) ⊕ ((ℂ × ℝ) ⊕ ι) → ℝ := Sum.elim S.rad S.rad
  have hr : ∀ k ∈ T', 0 ≤ r' k := fun k hk => by
    rcases Finset.mem_disjSum.1 hk with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;> exact S.rad_nonneg hδ b hb
  have hsum : ∑ k ∈ T', 2 * r' k = 2 * ∑ k ∈ S.idx, 2 * S.rad k := by
    rw [Finset.sum_disjSum, two_mul]; rfl
  have hR : ∀ z, z ∈ Rect x₁ x₂ 0 τ → conj z ∈ Rect x₁ x₂ 0 τ := fun z hz => by
    refine ⟨by rw [Complex.conj_re]; exact hz.1, ?_⟩
    rw [Complex.conj_im, add_zero, abs_neg]; simpa using hz.2
  have hE1 : S.E ⊆ discs T' c' r' := by
    rw [S.E_eq]
    intro z hz
    obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨.inl k, Finset.inl_mem_disjSum.2 hk, hz⟩
  have hE2 : ∀ z, conj z ∈ S.E → z ∈ discs T' c' r' := by
    rw [S.E_eq]
    intro z hz
    obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
    refine mem_iUnion₂.2 ⟨.inr k, Finset.inr_mem_disjSum.2 hk, ?_⟩
    rw [mem_closedBall] at hz ⊢
    rw [← Complex.dist_conj_conj]
    change dist (conj z) (conj (conj _)) ≤ _
    rwa [Complex.conj_conj]
  have hE3 : ∀ z, z ∉ interior (discs T' c' r') → z ∉ interior S.E ∧ conj z ∉ interior S.E := fun z hz =>
    ⟨fun h1 => hz (interior_mono hE1 h1), fun h1 => hz (interior_maximal (fun y hy => hE2 y (interior_subset hy))
      (isOpen_interior.preimage Complex.continuous_conj) h1)⟩
  have hd : DifferentiableOn ℂ (fun z => conj (f (conj z)) * f z - 1) (Rect x₁ x₂ 0 τ) := fun z hz => by
    have h1 : DifferentiableAt ℂ f (conj z) := (hf _ (hR z hz)).differentiableAt ((Rect_open _ _ _ _).mem_nhds (hR z hz))
    have h2 := h1.conj_conj
    rw [Complex.conj_conj] at h2
    exact ((h2.mul ((hf z hz).differentiableAt ((Rect_open _ _ _ _).mem_nhds hz))).sub_const 1).differentiableWithinAt
  have h3 := max_comp (T := T') (c := c') (r := r') hr hd (fun z hz hz' => h z hz (hE3 z hz').1 (hE3 z hz').2) (x := (x:ℂ)) (by
    rw [hsum]
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have a1 := (Complex.abs_re_le_norm (w - x)).trans hw
    have a2 := (Complex.abs_im_le_norm (w - x)).trans hw
    rw [Complex.sub_re, Complex.ofReal_re] at a1
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at a2
    have a3 := abs_le.1 a1
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by rw [add_zero]; linarith⟩)
  rw [Complex.conj_ofReal, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h3
  have h4 := abs_le.1 h3
  have h5 : 0 < ‖f x‖^2 := by linarith
  have h6 : Real.log (‖f x‖^2) = 2 * Real.log ‖f x‖ := by rw [Real.log_pow]; norm_num
  have h7 := Real.log_le_sub_one_of_pos h5
  have h8 := Real.one_sub_inv_le_log_of_pos h5
  have h9 : 1 - (‖f x‖^2)⁻¹ ≥ -(2 * δ) := by
    have : (‖f x‖^2)⁻¹ ≤ 1 + 2 * δ := by
      rw [inv_le_iff_one_le_mul₀ h5]
      nlinarith
    linarith
  have h10 : 0 ≤ δ := (abs_nonneg _).trans h3
  rw [abs_le]
  constructor <;> linarith

/-! ### The reflection -/

section Refl
variable {s c : ℂ → ℂ} {t φ : ℝ} {ε₀ : ℂ} {E : Set ℝ} {Q : ℂ → ℂ}

/-- The reflection of the row at a midpoint line exchanges the edges i and D - i: conj(Y_i/Y_{D-i})(w) · (Y_i/Y_{D-i})(w') = 1 at
two points with conj w = w' + 2Dη - 2iφ. -/
theorem ratio_refl (G : MidGeo s c t φ ε₀ E Q) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c)
    (hη : (s (t * Complex.I)).re = 0) (e : Ends) (he : UnitTwist e) (L : ℕ) {D i : ℕ} (hi : i ≤ D) {w w' : ℂ}
    (h1 : w'.re = w.re) (h2 : w.im + w'.im = 2 * φ - 2 * D * t) (h0 : w.re ∉ E) (hq : ∀ l ≤ D+1, Q (w' + sh t l) ≠ 0) :
    conj (term (e.h s c (t * Complex.I) L) Q t i w / term (e.h s c (t * Complex.I) L) Q t (D-i) w) *
      (term (e.h s c (t * Complex.I) L) Q t i w' / term (e.h s c (t * Complex.I) L) Q t (D-i) w') = 1 := by
  obtain ⟨θ, hθ, hQ⟩ := G.refl
  have hw := conj_pt h1 h2
  have hit : conj ((t : ℂ) * Complex.I) = -(t * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hr : EdgeReg s c (t * Complex.I) w' := G.reg w' (by rw [h1]; exact h0)
  set κ := ε₀ ^ (e.r * L) * mirror s c (t * Complex.I) e D w' with hκ
  have hh : ∀ l ≤ D, conj (e.h s c (t * Complex.I) L l w) = κ * e.h s c (t * Complex.I) L (D-l) w' :=
    fun l hl => h_conj G.sym hit e he L hl hw hr
  have hQ' : ∀ l ≤ D+1, conj (Q (w + sh t l)) = θ * Q (w' + sh t (D+1-l)) := fun l hl => by
    rw [hQ]
    congr 2
    unfold sh
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, hw, Nat.cast_sub hl]
    push_cast; ring
  have hT : ∀ l ≤ D, conj (term (e.h s c (t * Complex.I) L) Q t l w) =
      κ * (θ * θ)⁻¹ * term (e.h s c (t * Complex.I) L) Q t (D-l) w' := fun l hl => by
    unfold term Yr
    rw [map_div₀, map_mul, hh l hl, hQ' l (by omega), hQ' (l+1) (by omega), show D+1-(l+1) = D-l by omega,
      show D+1-l = D-l+1 by omega, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv, mul_inv, mul_inv]
    ring
  have hne : ∀ l, e.h s c (t * Complex.I) L l w' ≠ 0 := fun l => Trunc.h_ne e hs hc hη hr L l
  have hκ0 : κ ≠ 0 := fun h => by
    have h3 := hh 0 (Nat.zero_le _)
    rw [h, zero_mul, map_eq_zero] at h3
    exact Trunc.h_ne e hs hc hη (G.reg w h0) L 0 h3
  have hT0 : ∀ l ≤ D, term (e.h s c (t * Complex.I) L) Q t l w' ≠ 0 := fun l hl =>
    div_ne_zero (hne l) (mul_ne_zero (hq l (by omega)) (hq (l+1) (by omega)))
  rw [map_div₀, hT i hi, hT (D-i) (by omega), show D - (D-i) = i by omega]
  have h3 := hT0 i hi
  have h4 := hT0 (D-i) (by omega)
  field_simp

end Refl

/-- If Ψ = R(1+O(ε)) at two points and conj R · R' = 1, then conj Ψ · Ψ' = 1 + O(3ε). -/
theorem near_one {R R' Ψ Ψ' : ℂ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hR : conj R * R' = 1) (h : ‖Ψ - R‖ ≤ ε * ‖R‖)
    (h' : ‖Ψ' - R'‖ ≤ ε * ‖R'‖) : ‖conj Ψ * Ψ' - 1‖ ≤ 3 * ε := by
  have a1 : ‖R‖ * ‖R'‖ = 1 := by rw [← Complex.norm_conj R, ← norm_mul, hR, norm_one]
  have a2 : conj Ψ * Ψ' - 1 = conj (Ψ - R) * R' + conj R * (Ψ' - R') + conj (Ψ - R) * (Ψ' - R') := by
    rw [← hR, map_sub]; ring
  have a3 := norm_nonneg R
  have a4 := norm_nonneg R'
  rw [a2]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  have b1 : ‖Ψ - R‖ * ‖R'‖ ≤ ε * ‖R‖ * ‖R'‖ := mul_le_mul_of_nonneg_right h a4
  have b2 : ‖R‖ * ‖Ψ' - R'‖ ≤ ‖R‖ * (ε * ‖R'‖) := mul_le_mul_of_nonneg_left h' a3
  have b3 : ‖Ψ - R‖ * ‖Ψ' - R'‖ ≤ ε * ‖R‖ * (ε * ‖R'‖) := mul_le_mul h h' (norm_nonneg _) (mul_nonneg h0 a3)
  have b4 : ε * ‖R‖ * ‖R'‖ = ε := by rw [mul_assoc, a1, mul_one]
  have b5 : ‖R‖ * (ε * ‖R'‖) = ε := by rw [mul_left_comm, a1, mul_one]
  have b6 : ε * ‖R‖ * (ε * ‖R'‖) = ε * ε := by rw [mul_assoc, b5]
  nlinarith

/-! ### |Ψ_U| on the real interval -/

section Main
variable {s c : ℂ → ℂ} {t φ : ℝ} {ε₀ : ℂ} {E : Set ℝ} {Q : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} {ε ε' η : ℝ} {u v : ℕ} {a z : ℂ}

/-- An ordinary row at the reflected points z and conj z. -/
theorem refl_ordinary (G : MidGeo s c t φ ε₀ E Q) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c)
    (hη : (s (t * Complex.I)).re = 0) (e : Ends) (he : UnitTwist e) (L : ℕ) (ha : a.re = 0) (ha' : a.im = φ - (u+2*v : ℕ) * t)
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hz : z.re ∉ E) (H : LocalO (e.h s c (t * Complex.I) L) Q F t u v ε η (z + a))
    (H' : LocalO (e.h s c (t * Complex.I) L) Q F t u v ε η (conj z + a)) :
    ‖conj (PsiO (e.h s c (t * Complex.I) L) F u v (conj z + a)) * PsiO (e.h s c (t * Complex.I) L) F u v (z + a) - 1‖ ≤
      3 * ε := by
  have h := ratio_refl G hs hc hη e he L (D := u+2*v) (i := v) (by omega) (w := conj z + a) (w' := z + a) (by simp)
    (by rw [Complex.add_im, Complex.add_im, ha', Complex.conj_im]; ring) (by simpa [ha] using hz) fun l hl => H.1.1 l hl
  rw [show u + 2*v - v = u + v by omega] at h
  exact near_one h0 h1 h H'.2.psi H.2.psi

/-- A type of the terminal pair at the reflected points z and conj z. -/
theorem refl_terminal (G : MidGeo s c t φ ε₀ E Q) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c)
    (hη : (s (t * Complex.I)).re = 0) (e : Ends) (he : UnitTwist e) (L : ℕ) (hv : 1 ≤ v) (ha : a.re = 0)
    (ha' : a.im = φ - (u : ℕ) * t) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hz : z.re ∉ E) {ς : ℂ}
    (H : LocalT (e.h s c (t * Complex.I) L) Q F t ς u v ε η (z + a))
    (H' : LocalT (e.h s c (t * Complex.I) L) Q F t ς u v ε η (conj z + a)) :
    ‖conj (PsiT ς F u v (conj z + a)) * PsiT ς F u v (z + a) - 1‖ ≤ 3 * ε := by
  have h := ratio_refl G hs hc hη e he L (D := u) (i := 0) (Nat.zero_le _) (w := conj z + a) (w' := z + a) (by simp)
    (by rw [Complex.add_im, Complex.add_im, ha', Complex.conj_im]; ring) (by simpa [ha] using hz)
    fun l hl => H.1.1 l (by omega)
  rw [Nat.sub_zero] at h
  exact near_one h0 h1 h H'.2.psi H.2.psi

/-- **|Ψ| = 1 + O(e^{-cL}) on the real interval, from the common contours** (13b_precision.tex:45-58).  Let f(a) be holomorphic
in the rectangle, and let conj f(conj z) f(z) = 1 + O(3ε) at every point z such that the premises G(a,ε,η,·) of the contours hold
at z and at conj z.  Then |log|f(a,x)|| ≤ 3e^{-cL} on [x₁,x₂] for some c > 0. -/
theorem modulus_contours {Λ : Type*} {F : Filter Λ} {n : Λ → ℕ} {h₀ : Λ → ℝ} (hn : Tendsto n F atTop) (hh : Tendsto h₀ F atTop)
    (hh' : Tendsto (fun a => h₀ a / n a) F (𝓝 0)) {ι : Λ → Type*} [∀ a, Fintype (ι a)] {p : ∀ a, ι a → ℂ} {x₁ x₂ τ γ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) {G : Λ → ℝ → ℝ → ℂ → Prop} (H : Contours F n h₀ p (CRect x₁ x₂ 0 τ) γ G) {f : Λ → ℂ → ℂ}
    (hf : ∀ᶠ a in F, DifferentiableOn ℂ (f a) (Rect x₁ x₂ 0 τ))
    (hG : ∀ᶠ a in F, ∀ ε z, 0 ≤ ε → ε ≤ 1 → z ∈ Rect x₁ x₂ 0 τ → G a ε 1 z → G a ε 1 (conj z) →
      ‖conj (f a (conj z)) * f a z - 1‖ ≤ 3 * ε) :
    ∀ᶠ a in F, ∀ x ∈ Icc x₁ x₂, |Real.log ‖f a x‖| ≤ 3 * Real.exp (-(γ/2 * n a)) := by
  obtain ⟨⟨C₀, hN⟩, H⟩ := H
  have hn' : Tendsto (fun a => (n a : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hn
  have hr1 : Tendsto (fun r₀ : ℝ => 32 * C₀ * (r₀ * Real.log (1 / r₀) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r₀ : ℝ => r₀ * Real.log (1 / r₀) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h2 := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_inv_nhdsGT_zero
      refine h2.congr fun r₀ => ?_
      simp only [Function.comp, id, one_div, div_inv_eq_mul]
      rw [mul_comm]
    simpa using h1.const_mul (32 * C₀)
  obtain ⟨r₀, h1, h2, h3⟩ := ((H (γ/2) (by linarith) (by linarith) 1 one_pos).and
    ((hr1.eventually_le_const (show (0:ℝ) < τ/4 by linarith)).and (Ioo_mem_nhdsGT (Real.exp_pos (-2))))).exists
  have hδ : Tendsto (fun a => 8 * C₀ * Real.exp (-2 * h₀ a)) F (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (hh.const_mul_atTop_of_neg (show (-2:ℝ) < 0 by norm_num))).const_mul (8 * C₀)
    simpa using this
  have hδ' : Tendsto (fun a => Real.exp (-2 * bL (h₀ a) (n a))) F (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((bL_scales hn hh hh').1.const_mul_atTop_of_neg (show (-2:ℝ) < 0 by norm_num))
  filter_upwards [(h1 1 one_pos).1 0, hN, hf, hG, n_delta hn hh hh', hδ.eventually_le_const (show (0:ℝ) < τ/4 by linarith),
    hδ'.eventually_le_const h3.1, hn'.eventually_gt_atTop 0, ev_exp hn (show 0 < γ/2 by linarith)
      (show (0:ℝ) < 1/6 by norm_num)] with a a1 a2 a3 a4 a5 a6 a7 a8 a9 x hx
  obtain ⟨S, -, b1, -⟩ := a1
  have hR : ∀ z, z ∈ Rect x₁ x₂ 0 τ → z ∈ CRect x₁ x₂ 0 τ ∧ conj z ∈ CRect x₁ x₂ 0 τ := fun z hz => by
    have c1 := abs_lt.1 hz.2
    rw [add_zero] at c1
    refine ⟨⟨⟨hz.1.1.le, hz.1.2.le⟩, ?_⟩, ⟨?_, ?_⟩⟩
    · exact ⟨by linarith, by linarith⟩
    · rw [mem_preimage, Complex.conj_re]; exact ⟨hz.1.1.le, hz.1.2.le⟩
    · rw [mem_preimage, Complex.conj_im]; exact ⟨by linarith, by linarith⟩
  refine modulus_of S (Real.exp_pos _) (by linarith) a3 (fun z hz h4 h5 => a4 _ z (Real.exp_pos _).le (by linarith) hz
    (b1 z (hR z hz).1 h4) (b1 _ (hR z hz).2 h5)) ?_ hx
  have c1 := S.all_diam (Real.exp_pos _) a8 (Real.sqrt_nonneg _) a7 h3.2
  have c2 : (Fintype.card (ι a) : ℝ) / n a ≤ C₀ := (div_le_iff₀ a8).2 a2
  have c3 : 0 ≤ r₀ * Real.log (1 / r₀) ^ 2 := mul_nonneg h3.1.le (sq_nonneg _)
  have c4 : 16 * ((Fintype.card (ι a) : ℝ) / n a) * (r₀ * Real.log (1 / r₀) ^ 2) ≤
      16 * C₀ * (r₀ * Real.log (1 / r₀) ^ 2) := by gcongr
  have c0 : 0 ≤ C₀ := (div_nonneg (Nat.cast_nonneg _) a8.le).trans c2
  have c5 : 4 * (Fintype.card (ι a) : ℝ) * Real.exp (-2 * bL (h₀ a) (n a)) ≤ 4 * C₀ * Real.exp (-2 * h₀ a) := by
    calc 4 * (Fintype.card (ι a) : ℝ) * Real.exp (-2 * bL (h₀ a) (n a))
        ≤ 4 * (C₀ * n a) * Real.exp (-2 * bL (h₀ a) (n a)) := by gcongr
      _ = 4 * C₀ * (n a * Real.exp (-2 * bL (h₀ a) (n a))) := by ring
      _ ≤ _ := by gcongr
  linarith

end Main

/-- The common contours on a smaller compact set. -/
theorem contours_sub {Λ : Type*} {F : Filter Λ} {n : Λ → ℕ} {h₀ : Λ → ℝ} {ι : Λ → Type*} [∀ a, Fintype (ι a)]
    {p : ∀ a, ι a → ℂ} {K K' : Set ℂ} {γ : ℝ} {G : Λ → ℝ → ℝ → ℂ → Prop} (H : Contours F n h₀ p K γ G) (hK : K' ⊆ K) :
    Contours F n h₀ p K' γ G := ⟨H.1, fun c h1 h2 ε h4 =>
  (H.2 c h1 h2 ε h4).mono fun _ h0 η h3 => ⟨fun C => ((h0 η h3).1 C).mono fun _ ⟨S, a1, a2, a3⟩ =>
    ⟨S, a1, fun w hw hwE => a2 w (hK hw) hwE, a3⟩,
      fun s c₂ h7 h8 => ((h0 η h3).2 s c₂ h7 h8).mono fun _ h9 S z₀ hz hs => by
        obtain ⟨ρ', b1, b2, b3, b4, b5, b6⟩ := h9 S z₀ hz hs
        exact ⟨ρ', b1, b2, b3, b4, b5, fun w hw hwE => b6 w (hK hw) hwE⟩⟩⟩

#print axioms refl_ordinary
#print axioms refl_terminal
#print axioms modulus_contours
#print axioms contours_sub

end XXZ.AnnalsGibbs.TBA.Bridge.Six
