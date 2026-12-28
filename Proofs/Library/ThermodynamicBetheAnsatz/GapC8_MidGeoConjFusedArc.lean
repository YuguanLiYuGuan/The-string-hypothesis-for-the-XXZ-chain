import AnnalsGibbs.ClaudeTBAGapC2
import AnnalsGibbs.ClaudeTBASplitB2

/-!
The modulus of Ψ_U on the real interval (13b_precision.tex:45-58).

Let conj w = w + 2Dη - 2iφ, that is, let w be the midpoint of the arc of the edges 0,...,D.  Conjugation reverses the edges:
conj h_l = κh_{D-l} with |κ| = 1 (`Inv.h_conj`, `Inv.mirror_norm`), and conj F_ij = κF_{D+1-j,D+1-i} for every arc (i,j) inside
(0,D+1) (`Inv.MidGeo.conj_fused_arc`).  With p_ij = F_ij F_{i+1,j+1}/(h_ih_j) this gives

  |F_ij|² = |p_ij||h_ih_j|  if (i,j) has the midpoint w (`Har.norm_mid_rel`),
  |Ψ_U|² = |p_U||p_Z|       for an ordinary row (`Har.norm_psiO`), because |W₊| = |W₋|, |h_{u+v}| = |h_{-v}|, |h_u| = |h_0|,
  |Ψ_U|² = |p_U|/|p_V|      for the terminal pair (`Har.norm_psiT`), where |m| = 1.

So |p - 1| ≤ δ for the two arcs implies ||Ψ_U| - 1| ≤ δ and ||Ψ_U| - 1| ≤ 2δ, respectively.  With Proposition 3.2, where
δ = O(e^{-c₀L}), this is |Ψ_U| = 1 + O(e^{-c₀L}) (`Har.norm_psiO_likely`, `Har.norm_psiT_likely`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Inv
open Lim Seg Axis Har

/-! ### Reversal of the edges for every arc -/

/-- Reversal of the sum in (2.8): if conj Q_l = θQ'_{D+1-l} for l ≤ D+1 and conj h_l = κh'_{D-l} for l ≤ D, then
conj F_ij = κF'_{D+1-j,D+1-i} for all 0 ≤ i ≤ j ≤ D+1. -/
theorem Fu_conj_arc {h h' Q Q' : ℕ → ℂ} {D i j : ℕ} {θ κ : ℂ} (hθ : θ ≠ 0) (hQ : ∀ l ≤ D+1, conj (Q l) = θ * Q' (D+1-l))
    (hh : ∀ l ≤ D, conj (h l) = κ * h' (D-l)) (hij : i ≤ j) (hj : j ≤ D+1) :
    conj (Fu h Q i j) = κ * Fu h' Q' (D+1-j) (D+1-i) := by
  have e1 : ∀ l ∈ Finset.Ico i j, conj (Yr h Q l) = κ * (θ * θ)⁻¹ * Yr h' Q' (D-l) := fun l hl => by
    have hl' : l + 1 ≤ D + 1 := (Nat.succ_le_of_lt (Finset.mem_Ico.1 hl).2).trans hj
    unfold Yr
    rw [map_div₀, map_mul, hh l (by omega), hQ l (by omega), hQ (l+1) hl', show D+1-(l+1) = D-l by omega,
      show D+1-l = D-l+1 by omega, show θ * Q' (D-l+1) * (θ * Q' (D-l)) = θ * θ * (Q' (D-l) * Q' (D-l+1)) by ring,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv (θ * θ)]
    ring
  have e2 := Finset.sum_Ico_reflect (Yr h' Q') i hj
  unfold Fu
  rw [map_mul, map_mul, map_sum, Finset.sum_congr rfl e1, ← Finset.mul_sum, e2, hQ i (hij.trans hj), hQ j hj]
  field_simp

section Mid
variable {s c : ℂ → ℂ} {t φ : ℝ} {ε : ℂ} {E : Set ℝ} {Q : ℂ → ℂ}

theorem conj_it (t : ℝ) : conj ((t : ℂ) * Complex.I) = -(t * Complex.I) := by
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

/-- conj F_ij(w) = κF_{D+1-j,D+1-i}(w) at a midpoint w = x + iφ - Dη of the arc (0,D), for all arcs (i,j) inside (0,D+1).  Up to a
sign κ is the factor `mirror`, which has modulus one. -/
theorem MidGeo.conj_fused_arc (G : MidGeo s c t φ ε E Q) (e : Ends) (he : UnitTwist e) (L : ℕ) {D i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ D+1) {w : ℂ} (hm : w.im = φ - D * t) (h0 : w.re ∉ E) :
    conj (fused (e.h s c (t * Complex.I) L) Q t i j w) =
      ε ^ (e.r * L) * mirror s c (t * Complex.I) e D w * fused (e.h s c (t * Complex.I) L) Q t (D+1-j) (D+1-i) w := by
  obtain ⟨θ, hθ, hQ⟩ := G.refl
  have hw := conj_pt (w := w) (w' := w) (D := D) (t := t) (φ := φ) rfl (by rw [hm]; ring)
  refine Fu_conj_arc hθ (fun l hl => ?_) (fun l hl => h_conj G.sym (conj_it t) e he L hl hw (G.reg w h0)) hij hj
  rw [hQ]
  congr 2
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, hw, Nat.cast_sub hl]
  push_cast; ring

/-- |F_ij| = |F_{D+1-j,D+1-i}| at a midpoint of the arc (0,D), for the sums (2.8). -/
theorem MidGeo.norm_fused_arc (G : MidGeo s c t φ ε E Q) (e : Ends) (he : UnitTwist e) (L : ℕ) {D i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ D+1) {w : ℂ} (hm : w.im = φ - D * t) (h0 : w.re ∉ E) :
    ‖fused (e.h s c (t * Complex.I) L) Q t i j w‖ = ‖fused (e.h s c (t * Complex.I) L) Q t (D+1-j) (D+1-i) w‖ := by
  rw [← Complex.norm_conj, G.conj_fused_arc e he L hij hj hm h0, norm_mul, norm_mul, norm_pow, G.sym.norm_eps, one_pow,
    one_mul, G.mirror_mid e he D hm h0, one_mul]

/-- |h_l| = |h_{D-l}| at a midpoint of the arc (0,D): conj(h_{D-l})/h_l has modulus one. -/
theorem MidGeo.norm_h (G : MidGeo s c t φ ε E Q) (e : Ends) (he : UnitTwist e) (L : ℕ) {D l : ℕ} (hl : l ≤ D) {w : ℂ}
    (hm : w.im = φ - D * t) (h0 : w.re ∉ E) :
    ‖e.h s c (t * Complex.I) L l w‖ = ‖e.h s c (t * Complex.I) L (D-l) w‖ := by
  have hw := conj_pt (w := w) (w' := w) (D := D) (t := t) (φ := φ) rfl (by rw [hm]; ring)
  rw [← Complex.norm_conj, h_conj G.sym (conj_it t) e he L hl hw (G.reg w h0), norm_mul, norm_mul, norm_pow, G.sym.norm_eps,
    one_pow, one_mul, G.mirror_mid e he D hm h0, one_mul]

/-- |F_ij| = |F_{D+1-j,D+1-i}| at a midpoint of the arc (0,D), for functions that are continuous on an open set U and equal to the
sums (2.8) wherever the Baxter polynomials at the vertices do not vanish. -/
theorem MidGeo.norm_arc (G : MidGeo s c t φ ε E Q) (e : Ends) (he : UnitTwist e) (L : ℕ) {S : Finset (ℕ × ℕ)} {U : Set ℂ}
    (hU : IsOpen U) {F : ℕ → ℕ → ℂ → ℂ} (hF : ContExt (e.h s c (t * Complex.I) L) Q t S U F) {D i j i' j' : ℕ}
    (h1 : (i,j) ∈ S) (h2 : (i',j') ∈ S) (hij : i ≤ j) (hj : j ≤ D+1) (ei : i' = D+1-j) (ej : j' = D+1-i) {w : ℂ} (hw : w ∈ U)
    (hm : w.im = φ - D * t) : ‖F i j w‖ = ‖F i' j' w‖ := by
  obtain ⟨c0, e0⟩ := hF _ h1
  obtain ⟨c1, e1⟩ := hF _ h2
  have d : Continuous fun x : ℝ => w + x := by fun_prop
  have hV : IsOpen ((fun x : ℝ => w + x) ⁻¹' U) := hU.preimage d
  have k0 := (c0.comp d.continuousOn (mapsTo_preimage _ U)).norm
  have k1 := (c1.comp d.continuousOn (mapsTo_preimage _ U)).norm
  have hZ : ((fun x : ℝ => w.re + x) ⁻¹' E ∪
      {x : ℝ | ¬ ∀ l : ℕ, Q (w + x + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0}).Countable :=
    (G.count.preimage fun x y hxy => add_left_cancel hxy).union (countable_line G.zeros t w)
  have h := eq_of_countable hV k0 k1 hZ (fun x hx hxZ => ?_) (x := 0) (by simpa using hw)
  · simpa using h
  · rw [mem_union, not_or] at hxZ
    have h3 : ∀ l : ℕ, Q (w + x + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0 := not_not.1 hxZ.2
    change ‖F i j (w + x)‖ = ‖F i' j' (w + x)‖
    rw [e0 _ hx h3, e1 _ hx h3, ei, ej]
    exact G.norm_fused_arc e he L hij hj (by simp [hm]) (by simpa using hxZ.1)

end Mid
end XXZ.AnnalsGibbs.TBA.Inv

namespace XXZ.AnnalsGibbs.TBA.Har
open Lim Seg Axis Inv Ang Plane

/-! ### The modulus of Ψ_U -/

/-- p_ij = F_ij F_{i+1,j+1}/(h_i h_j), the function p of Proposition 3.2 for the arc from the edge i to the edge j. -/
def relP (h : ℕ → ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (i j : ℕ) (w : ℂ) : ℂ := F i j w * F (i+1) (j+1) w / (h i w * h j w)

/-- The arcs U, Z, W₊, W₋ of `PsiO` and the translates of U and Z by one edge. -/
def arcsR (u v : ℕ) : Finset (ℕ × ℕ) := {(v, u+v), (v+1, u+v+1), (0, u+2*v), (1, u+2*v+1), (u+v+1, u+2*v+1), (0, v)}

/-- The arcs U and V of `PsiT` and their translates by one edge. -/
def arcsTR (u v : ℕ) : Finset (ℕ × ℕ) := {(0, u), (1, u+1), (u, u+v), (u+1, u+v+1)}

theorem sq_near {x a b δ : ℝ} (hx : 0 ≤ x) (hδ : δ ≤ 1) (ha : |a - 1| ≤ δ) (hb : |b - 1| ≤ δ) (h : x^2 = a * b) :
    |x - 1| ≤ δ := by
  have h0 : 0 ≤ δ := (abs_nonneg _).trans ha
  rw [abs_le] at ha hb ⊢
  constructor
  · by_contra hc
    have h1 : x < 1 - δ := by linarith
    have h2 : x^2 < (1 - δ)^2 := by nlinarith
    have h3 : (1 - δ)^2 ≤ a * b := by nlinarith [ha.1, hb.1]
    linarith
  · by_contra hc
    have h1 : 1 + δ < x := by linarith
    have h2 : (1 + δ)^2 < x^2 := by nlinarith
    have h3 : a * b ≤ (1 + δ)^2 := by nlinarith [ha.1, hb.1, ha.2, hb.2]
    linarith

theorem sq_near_div {x a b δ : ℝ} (hx : 0 ≤ x) (hδ : δ ≤ 1/2) (ha : |a - 1| ≤ δ) (hb : |b - 1| ≤ δ) (h : x^2 = a / b) :
    |x - 1| ≤ 2 * δ := by
  have h0 : 0 ≤ δ := (abs_nonneg _).trans ha
  rw [abs_le] at ha hb ⊢
  have hb0 : 0 < b := by linarith [hb.1]
  have h4 : x^2 * b = a := by rw [h, div_mul_cancel₀ _ hb0.ne']
  have h5 : 4 * δ^3 ≤ 2 * δ := by nlinarith [mul_nonneg h0 (sub_nonneg.2 hδ), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hδ)]
  constructor
  · by_contra hc
    have h1 : x < 1 - 2*δ := by linarith
    have h2 : x^2 < (1 - 2*δ)^2 := by nlinarith
    have h3 : x^2 * b ≤ (1 - 2*δ)^2 * (1 + δ) := by
      refine mul_le_mul h2.le (by linarith [hb.2]) hb0.le (sq_nonneg _)
    have h6 : x^2 * b < (1 - 2*δ)^2 * b := mul_lt_mul_of_pos_right h2 hb0
    have h7 : (1 - 2*δ)^2 * b ≤ (1 - 2*δ)^2 * (1 + δ) := mul_le_mul_of_nonneg_left (by linarith [hb.2]) (sq_nonneg _)
    nlinarith [ha.1]
  · by_contra hc
    have h1 : 1 + 2*δ < x := by linarith
    have h2 : (1 + 2*δ)^2 < x^2 := by nlinarith
    have h6 : (1 + 2*δ)^2 * b < x^2 * b := mul_lt_mul_of_pos_right h2 hb0
    have h7 : (1 + 2*δ)^2 * (1 - δ) ≤ (1 + 2*δ)^2 * b := mul_le_mul_of_nonneg_left (by linarith [hb.1]) (sq_nonneg _)
    nlinarith [ha.2]

theorem norm_near {z : ℂ} {δ : ℝ} (h : ‖z - 1‖ ≤ δ) : |‖z‖ - 1| ≤ δ := by
  have h1 := abs_norm_sub_norm_le z 1
  rw [norm_one] at h1
  exact h1.trans h

/-- (a²b²m²)/(h²k²m²) in terms of a² = pg h, b² = qkk', where g = h and k' = k. -/
theorem psi_sq {a b m m' h k g k' p q : ℝ} (ha : a^2 = p * (g * h)) (hb : b^2 = q * (k' * k)) (hm : m = m') (hg : g = h)
    (hk : k' = k) (h0 : h ≠ 0) (k0 : k ≠ 0) (m0 : m' ≠ 0) : (a * b * m / (h * k * m'))^2 = p * q := by
  subst hm hg hk
  rw [div_pow, mul_pow, mul_pow, ha, hb]
  field_simp

section Gen
variable {s c : ℂ → ℂ} {t φ : ℝ} {ε : ℂ} {E : Set ℝ} {Q : ℂ → ℂ}

theorem h_ne (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) {η : ℂ} (hη : (s η).re = 0) (e : Ends) (L l : ℕ) {w : ℂ}
    (hr : EdgeReg s c η w) : e.h s c η L l w ≠ 0 := by
  rw [e.h_eq]
  exact mul_ne_zero ((c₀_good e hs hc hη (U := {w}) (fun v hv => by rw [hv]; exact hr) l).1 w rfl) (pow_ne_zero _ (hr.s_ne l))

/-- **The midline moduli relative to their end factors** (13b_precision.tex:52-53): |F_ij|² = |p_ij||h_i||h_j| at a midpoint
w = x + iφ - ((i+j)/2)·2η of the arc (i,j). -/
theorem norm_mid_rel (G : MidGeo s c t φ ε E Q) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c)
    (hη : (s (t * Complex.I)).re = 0) (e : Ends) (he : UnitTwist e) (L : ℕ) {S : Finset (ℕ × ℕ)} {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℕ → ℂ → ℂ} (hF : ContExt (e.h s c (t * Complex.I) L) Q t S U F) {i j : ℕ} (hij : i ≤ j) (h1 : (i,j) ∈ S)
    (h2 : (i+1,j+1) ∈ S) {w : ℂ} (hw : w ∈ U) (hm : w.im = φ - ((i+j : ℕ):ℝ) * t) (h0 : w.re ∉ E) :
    ‖F i j w‖^2 = ‖relP (e.h s c (t * Complex.I) L) F i j w‖ *
      (‖e.h s c (t * Complex.I) L i w‖ * ‖e.h s c (t * Complex.I) L j w‖) := by
  have e1 := G.norm_arc e he L hU hF h1 h2 hij (D := i+j) (by omega) (by omega) (by omega) hw hm
  have g1 := norm_ne_zero_iff.2 (h_ne hs hc hη e L i (G.reg w h0))
  have g2 := norm_ne_zero_iff.2 (h_ne hs hc hη e L j (G.reg w h0))
  unfold relP
  rw [norm_div, norm_mul, norm_mul, ← e1]
  field_simp

/-- **|Ψ_U| on the real interval, ordinary rows** (13b_precision.tex:52-57): |Ψ_U|² = |p_U||p_Z| at the common midpoint of the
arcs U and Z, because the reflection exchanges W₊ and W₋, h_{u+v} and h_{-v}, h_u and h_0. -/
theorem norm_psiO (G : MidGeo s c t φ ε E Q) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c)
    (hη : (s (t * Complex.I)).re = 0) (e : Ends) (he : UnitTwist e) (L : ℕ) {u v : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℕ → ℂ → ℂ} (hF : ContExt (e.h s c (t * Complex.I) L) Q t (arcsR u v) U F) {w : ℂ} (hw : w ∈ U)
    (hm : w.im = φ - ((u+2*v : ℕ):ℝ) * t) (h0 : w.re ∉ E) (hne : F 0 v w ≠ 0) :
    ‖PsiO (e.h s c (t * Complex.I) L) F u v w‖^2 = ‖relP (e.h s c (t * Complex.I) L) F v (u+v) w‖ *
      ‖relP (e.h s c (t * Complex.I) L) F 0 (u+2*v) w‖ := by
  have a1 := norm_mid_rel G hs hc hη e he L hU hF (i := v) (j := u+v) (by omega) (by simp [arcsR]) (by simp [arcsR]) hw
    (by rw [hm]; congr 3; omega) h0
  have a2 := norm_mid_rel G hs hc hη e he L hU hF (i := 0) (j := u+2*v) (by omega) (by simp [arcsR]) (by simp [arcsR]) hw
    (by rw [hm]; congr 3; omega) h0
  have a3 := G.norm_arc e he L hU hF (i := u+v+1) (j := u+2*v+1) (i' := 0) (j' := v) (by simp [arcsR]) (by simp [arcsR])
    (D := u+2*v) (by omega) (by omega) (by omega) (by omega) hw hm
  have a4 := G.norm_h e he L (D := u+2*v) (l := v) (by omega) hm h0
  have a5 := G.norm_h e he L (D := u+2*v) (l := 0) (by omega) hm h0
  rw [show u + 2*v - v = u + v by omega] at a4
  rw [Nat.sub_zero] at a5
  unfold PsiO
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
  exact psi_sq a1 a2 a3 a4 a5 (norm_ne_zero_iff.2 (h_ne hs hc hη e L _ (G.reg w h0)))
    (norm_ne_zero_iff.2 (h_ne hs hc hη e L _ (G.reg w h0))) (norm_ne_zero_iff.2 hne)

/-- If p_U and p_Z differ from 1 by at most δ ≤ 1, then so does |Ψ_U|. -/
theorem norm_psiO_near (G : MidGeo s c t φ ε E Q) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c)
    (hη : (s (t * Complex.I)).re = 0) (e : Ends) (he : UnitTwist e) (L : ℕ) {u v : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℕ → ℂ → ℂ} (hF : ContExt (e.h s c (t * Complex.I) L) Q t (arcsR u v) U F) {w : ℂ} (hw : w ∈ U)
    (hm : w.im = φ - ((u+2*v : ℕ):ℝ) * t) (h0 : w.re ∉ E) (hne : F 0 v w ≠ 0) {δ : ℝ} (hδ : δ ≤ 1)
    (h1 : ‖relP (e.h s c (t * Complex.I) L) F v (u+v) w - 1‖ ≤ δ)
    (h2 : ‖relP (e.h s c (t * Complex.I) L) F 0 (u+2*v) w - 1‖ ≤ δ) :
    |‖PsiO (e.h s c (t * Complex.I) L) F u v w‖ - 1| ≤ δ :=
  sq_near (norm_nonneg _) hδ (norm_near h1) (norm_near h2) (norm_psiO G hs hc hη e he L hU hF hw hm h0 hne)

end Gen

/-! ### The terminal pair -/

section Terminal
variable {α : ℝ} {p m : ℤ} {u v n : ℕ} {r : Fin n → ℂ ⊕ Bool} {ς : ℂ} {U : Set ℂ} {F : ℕ → ℕ → ℂ → ℂ} {w : ℂ}

/-- **|Ψ_U| on the real interval, terminal pair** (13b_precision.tex:52-58): at the common midpoint of the arcs U = (0,u) and
V = (u,s), s = u+v, sα = p, one has |h_0| = |h_u| = |h_s|, |m| = 1 for the multiplier m = h_{i+s}/h_i, and
|Ψ_U|² = |p_U|/|p_V|. -/
theorem norm_psiT (hp : ((u+v : ℕ):ℝ) * α = p)
    (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, cylP (r (σ i)) = reflCyl (cylP (r i))) (e : Ends) (he : UnitTwist e) (L : ℕ)
    (hς : ς * ς = 1) (hU : IsOpen U)
    (hF : ContExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) (arcsTR u v) U F) (hw : w ∈ U)
    (hm : w.im = m * π - u * (π*α)) (h0 : w.re ≠ 0) :
    ‖mult e ((π*α : ℝ) * Complex.I) L p (u+v) w‖ = 1 ∧
      ‖PsiT ς F u v w‖^2 = ‖relP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F 0 u w‖ /
        ‖relP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F u (u+v) w‖ := by
  have ds := Complex.differentiable_sinh
  have dc := Complex.differentiable_cosh
  have hη := sinh_eta (π*α)
  have G := geo_plane (π*α) m hr
  have G' := geo_plane (π*α) (m+p) hr
  have h0' : w.re ∉ ({0} : Set ℝ) := h0
  have m1 : w.im = m * π - ((0+u : ℕ):ℝ) * (π*α) := by rw [Nat.zero_add]; exact hm
  have m2 : w.im = ((m+p : ℤ):ℝ) * π - ((u+(u+v) : ℕ):ℝ) * (π*α) := by
    rw [hm]; push_cast at hp ⊢; linear_combination π * hp
  have a1 := norm_mid_rel G ds dc hη e he L hU hF (Nat.zero_le u) (by simp [arcsTR]) (by simp [arcsTR]) hw m1 h0'
  have a2 := norm_mid_rel G' ds dc hη e he L hU hF (Nat.le_add_right u v) (by simp [arcsTR]) (by simp [arcsTR]) hw m2 h0'
  have b1 := G.norm_h e he L (D := 0+u) (l := 0) (Nat.zero_le _) m1 h0'
  have b2 := G'.norm_h e he L (D := u+(u+v)) (l := u) (by omega) m2 h0'
  rw [Nat.sub_zero, Nat.zero_add] at b1
  rw [Nat.add_sub_cancel_left] at b2
  have g0 := norm_ne_zero_iff.2 (h_ne ds dc hη e L 0 (reg_plane (t := π*α) h0))
  have hc := h_cycle e hp L 0 w
  rw [Nat.zero_add] at hc
  have hm1 : ‖mult e ((π*α : ℝ) * Complex.I) L p (u+v) w‖ = 1 := by
    have h1 := congrArg norm hc
    rw [norm_mul, ← b2, ← b1] at h1
    exact mul_right_cancel₀ g0 (by rw [one_mul]; exact h1.symm)
  refine ⟨hm1, ?_⟩
  have hς1 : ‖ς‖ = 1 := by
    have h1 := congrArg norm hς
    rw [norm_mul, norm_one] at h1
    nlinarith [norm_nonneg ς]
  unfold PsiT
  rw [norm_div, norm_mul, hς1, one_mul, div_pow, a1, a2, ← b2, ← b1, mul_div_mul_right _ _ (mul_ne_zero g0 g0)]

/-- If p_U and p_V differ from 1 by at most δ ≤ 1/2, then |Ψ_U| and |Ψ_V| differ from 1 by at most 2δ. -/
theorem norm_psiT_near (hp : ((u+v : ℕ):ℝ) * α = p)
    (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, cylP (r (σ i)) = reflCyl (cylP (r i))) (e : Ends) (he : UnitTwist e) (L : ℕ)
    (hς : ς * ς = 1) (hU : IsOpen U)
    (hF : ContExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) (arcsTR u v) U F) (hw : w ∈ U)
    (hm : w.im = m * π - u * (π*α)) (h0 : w.re ≠ 0) {δ : ℝ} (hδ : δ ≤ 1/2)
    (h1 : ‖relP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F 0 u w - 1‖ ≤ δ)
    (h2 : ‖relP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F u (u+v) w - 1‖ ≤ δ) :
    |‖PsiT ς F u v w‖ - 1| ≤ 2 * δ ∧ |‖PsiV ς (mult e ((π*α : ℝ) * Complex.I) L p (u+v)) F u v w‖ - 1| ≤ 2 * δ := by
  obtain ⟨m1, e1⟩ := norm_psiT hp hr e he L hς hU hF hw hm h0
  refine ⟨sq_near_div (norm_nonneg _) hδ (norm_near h1) (norm_near h2) e1, ?_⟩
  refine sq_near_div (norm_nonneg _) hδ (norm_near h2) (norm_near h1) ?_
  have f1 : F 0 u w ≠ 0 := (ne_of_p (h1.trans_lt (by linarith))).1
  have f2 : F u (u+v) w ≠ 0 := (ne_of_p (h2.trans_lt (by linarith))).1
  have h3 := congrArg norm (psiT_mul_psiV hς (m := mult e ((π*α : ℝ) * Complex.I) L p (u+v)) f1 f2)
  rw [norm_mul, norm_inv, m1, inv_one] at h3
  rw [eq_inv_of_mul_eq_one_right h3, inv_pow, e1, inv_div]

end Terminal

/-! ### With probability tending to one -/

section Prob
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))

theorem prob_two {A B C : ∀ L, Set (Ω L)} (hA : Tendsto (fun L => P L (A L)) atTop (𝓝 0))
    (hB : Tendsto (fun L => P L (B L)) atTop (𝓝 0)) (h : ∀ᶠ L in atTop, C L ⊆ A L ∪ B L) :
    Tendsto (fun L => P L (C L)) atTop (𝓝 0) := by
  have h1 := hA.add hB
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with L hL
  exact (measure_mono hL).trans (measure_union_le _ _)

/-- **|Ψ_U| = 1 + O(e^{-c₀L}) on the real interval, ordinary rows** (13b_precision.tex:45-58).  Let a = (u+2v)t - φ be the height
of the real line above the parameter of the first edge, and let [x₁,x₂] avoid the excluded lines.  If with probability tending to
one |p_U - 1| ≤ δ_L and |p_Z - 1| ≤ δ_L on [x₁,x₂] - ia, as in Proposition 3.2 with δ_L = Ce^{-c₀L}, and W₋ has no zero there,
then with probability tending to one ||Ψ_U| - 1| ≤ δ_L on [x₁,x₂] - ia.  The rate is that of Proposition 3.2 and enters through h1
and h2.  Other premises: the geometry of the roots, among them their invariance under conjugation (`MidGeo`); |𝔱| = 1 for periodic
chains (`UnitTwist`); F_ij are continuous extensions of the sums (2.8) (`ContExt`); δ_L ≤ 1 for large L. -/
theorem norm_psiO_likely {s c : ℂ → ℂ} {t φ : ℝ} {ε : ℂ} {E : Set ℝ} {Q : ∀ L, Ω L → ℂ → ℂ}
    (G : ∀ L ω, MidGeo s c t φ ε E (Q L ω)) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c)
    (hη : (s (t * Complex.I)).re = 0) (e : Ends) (he : UnitTwist e) {u v : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, ContExt (e.h s c (t * Complex.I) L) (Q L ω) t (arcsR u v) U (F L ω))
    {a x₁ x₂ : ℝ} (ha : a = ((u+2*v : ℕ):ℝ) * t - φ) (hE : ∀ x ∈ Icc x₁ x₂, x ∉ E)
    (hUx : ∀ x ∈ Icc x₁ x₂, (x:ℂ) - a * Complex.I ∈ U) {δ : ℕ → ℝ} (hδ : ∀ᶠ L in atTop, δ L ≤ 1)
    (hne : Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, F L ω 0 v ((x:ℂ) - a * Complex.I) = 0}) atTop (𝓝 0))
    (h1 : Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂,
      δ L < ‖relP (e.h s c (t * Complex.I) L) (F L ω) v (u+v) ((x:ℂ) - a * Complex.I) - 1‖}) atTop (𝓝 0))
    (h2 : Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂,
      δ L < ‖relP (e.h s c (t * Complex.I) L) (F L ω) 0 (u+2*v) ((x:ℂ) - a * Complex.I) - 1‖}) atTop (𝓝 0)) :
    Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂,
      δ L < |‖PsiO (e.h s c (t * Complex.I) L) (F L ω) u v ((x:ℂ) - a * Complex.I)‖ - 1|}) atTop (𝓝 0) := by
  refine prob_two P (prob_two P h1 h2 (Eventually.of_forall fun L => Subset.rfl)) hne ?_
  filter_upwards [hδ] with L hL ω hω
  obtain ⟨x, hx, h3⟩ := hω
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hcon
  obtain ⟨⟨k1, k2⟩, k3⟩ := hcon
  have hre : ((x:ℂ) - a * Complex.I).re = x := by simp
  refine absurd (norm_psiO_near (G L ω) hs hc hη e he L hU (hF L ω) (hUx x hx) ?_ ?_ (k3 x hx) hL (k1 x hx) (k2 x hx))
    (not_le.2 h3)
  · rw [show ((x:ℂ) - a * Complex.I).im = -a by simp, ha]; ring
  · rw [hre]; exact hE x hx

/-- **|Ψ_U| = 1 + O(e^{-c₀L}) and |Ψ_V| = 1 + O(e^{-c₀L}) on the real interval, terminal pair** (13b_precision.tex:45-58), with
the notation of `norm_psiO_likely` and δ_L ≤ 1/2, for the arcs U and V.  Premises: Proposition 3.2 on the two arcs with the rate
δ_L (h1, h2); the roots are invariant under conjugation with multiplicity; |𝔱| = 1 for periodic chains; F_ij are continuous
extensions of the sums (2.8) (`ContExt`); ς_L² = 1. -/
theorem norm_psiT_likely {α : ℝ} {p m : ℤ} {u v : ℕ} (hp : ((u+v : ℕ):ℝ) * α = p) {n : ∀ L, Ω L → ℕ}
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) (e : Ends)
    (he : UnitTwist e) {ς : ∀ L, Ω L → ℂ} (hς : ∀ L ω, ς L ω * ς L ω = 1) {U : Set ℂ} (hU : IsOpen U)
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, ContExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) (arcsTR u v) U (F L ω))
    {a x₁ x₂ : ℝ} (ha : a = u * (π*α) - m * π) (hE : ∀ x ∈ Icc x₁ x₂, x ≠ 0)
    (hUx : ∀ x ∈ Icc x₁ x₂, (x:ℂ) - a * Complex.I ∈ U) {δ : ℕ → ℝ} (hδ : ∀ᶠ L in atTop, δ L ≤ 1/2)
    (h1 : Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, δ L <
      ‖relP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) 0 u ((x:ℂ) - a * Complex.I) - 1‖}) atTop (𝓝 0))
    (h2 : Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, δ L <
      ‖relP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) u (u+v) ((x:ℂ) - a * Complex.I) - 1‖})
      atTop (𝓝 0)) :
    Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ¬ (|‖PsiT (ς L ω) (F L ω) u v ((x:ℂ) - a * Complex.I)‖ - 1| ≤ 2 * δ L ∧
      |‖PsiV (ς L ω) (mult e ((π*α : ℝ) * Complex.I) L p (u+v)) (F L ω) u v ((x:ℂ) - a * Complex.I)‖ - 1| ≤ 2 * δ L)})
      atTop (𝓝 0) := by
  refine prob_two P h1 h2 ?_
  filter_upwards [hδ] with L hL ω hω
  obtain ⟨x, hx, h3⟩ := hω
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hcon
  obtain ⟨k1, k2⟩ := hcon
  have hre : ((x:ℂ) - a * Complex.I).re = x := by simp
  refine h3 (norm_psiT_near (m := m) hp (hr L ω) e he L (hς L ω) hU (hF L ω) (hUx x hx) ?_ ?_ hL (k1 x hx) (k2 x hx))
  · rw [show ((x:ℂ) - a * Complex.I).im = -a by simp, ha]; ring
  · rw [hre]; exact hE x hx

end Prob

/-! ### The heights of the real line -/

/-- For an ordinary row of the easy plane the height t_u + 2va of `Har.DPsi_ordinary` is (u+2v)πα - φ with φ ∈ πℤ. -/
theorem hgtO_mid (α : ℝ) (R : ℕ) : ∃ m : ℤ, hgtO α R = (((row α R).u + 2 * (row α R).v : ℕ):ℝ) * (π*α) - m * π := by
  obtain ⟨⟨m, hm⟩, -⟩ := Plane.phase_int α R
  refine ⟨m - 1, ?_⟩
  unfold hgtO
  push_cast
  linear_combination (-π) * hm

/-- For the terminal pair the height t_u of `Har.DPsi_terminal` is uπα - φ with φ ∈ πℤ. -/
theorem hgtT_mid (α : ℝ) (J : ℕ) : ∃ m : ℤ, hgtT α J = (row α J).u * (π*α) - m * π := by
  obtain ⟨⟨m, hm⟩, -⟩ := Plane.phase_int α J
  refine ⟨m - 1, ?_⟩
  unfold hgtT
  push_cast
  linear_combination (-π) * hm

#print axioms Inv.Fu_conj_arc
#print axioms Inv.MidGeo.norm_arc
#print axioms norm_mid_rel
#print axioms norm_psiO
#print axioms norm_psiT
#print axioms norm_psiO_likely
#print axioms norm_psiT_likely
end XXZ.AnnalsGibbs.TBA.Har
end
