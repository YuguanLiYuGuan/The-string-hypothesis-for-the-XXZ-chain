import AnnalsGibbs.ClaudeTBASplitB

/-!
The reflection identity on the midline in the easy plane 0 ≤ Δ < 1 (04_inversion.tex:350-357): 𝗌 = sinh, 𝖼 = cosh, η = iπα.

The phase φ_D is a multiple mπ of π.  The shift by iφ_D multiplies sinh and cosh by the common sign (-1)^m, B has the period iπ,
and Q(w + 2πi) = ±Q(w).  These signs do not depend on the index l, so that |F_{0D}(w)| = |F_{1,D+1}(w)| at w = x + iφ_D - Dη for
real x ≠ 0.  The statements are given for every length D and every m ∈ ℤ, and for the lengths D_j = u_j + v_j of the rows of the
table with their phases φ_{D_j}, w = `Ang.wP α j (x,0)`.

For every Δ the edge functions satisfy H_0(x,y) = H_D(x,-y), H_i = log|𝗌(u_i)| (`RealSym.norm_edge`), and so H_0 = H_D on the
midline (04_inversion.tex:355-359).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter
open scoped Topology Real ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Inv
open Lim Seg Axis Har Ang Plane

/-! ### Signs -/

/-- sinh(z - iπk) = (-1)^k sinh z. -/
theorem sinh_shift (z : ℂ) (k : ℤ) : Complex.sinh (z - k * (π * Complex.I)) = (-1)^k * Complex.sinh z := by
  have h : Function.Antiperiodic Complex.sinh ((π:ℂ) * Complex.I) := Edge.sinh_pi
  rw [h.sub_int_mul_eq, Int.cast_negOnePow]

/-- cosh(z - iπk) = (-1)^k cosh z. -/
theorem cosh_shift (z : ℂ) (k : ℤ) : Complex.cosh (z - k * (π * Complex.I)) = (-1)^k * Complex.cosh z := by
  have h : Function.Antiperiodic Complex.cosh ((π:ℂ) * Complex.I) := fun z => by
    rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, Complex.sin_pi, Complex.cos_pi]; ring
  rw [h.sub_int_mul_eq, Int.cast_negOnePow]

theorem sym_plane (m : ℤ) : RealSym Complex.sinh Complex.cosh ((((m:ℝ) * π : ℝ) : ℂ) * Complex.I) ((-1)^m) where
  sc v := (Complex.sinh_conj v).symm
  cc v := (Complex.cosh_conj v).symm
  so := Complex.sinh_neg
  ce := Complex.cosh_neg
  st v := by rw [← sinh_shift]; congr 1; push_cast; ring
  ct v := by rw [← cosh_shift]; congr 1; push_cast; ring
  ee := by rw [← mul_zpow]; norm_num

/-! ### The Baxter polynomial -/

/-- conj Q(w) = ±Q(conj w) for Δ < 1. -/
theorem Qplane_conj {n : ℕ} {r : Fin n → ℂ ⊕ Bool}
    (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, cylP (r (σ i)) = reflCyl (cylP (r i))) :
    ∃ θ : ℂ, θ * θ = 1 ∧ ∀ v, conj (Qplane r v) = θ * Qplane r (conj v) := by
  obtain ⟨σ, hσ⟩ := hr
  refine prod_conj (f := facP) (σ := σ) fun i => ?_
  have h := hσ i
  generalize r (σ i) = a at h ⊢
  generalize r i = b at h ⊢
  rcases a with a | a <;> rcases b with b | b
  · have h1 : (((a.im : ℝ) : Circ), a.re) = (-((b.im : ℝ) : Circ), b.re) := Sum.inl_injective h
    have h2 : ((a.im : ℝ) : Circ) = -((b.im : ℝ) : Circ) := congrArg Prod.fst h1
    have h3 : a.re = b.re := congrArg Prod.snd h1
    rw [← AddCircle.coe_neg, ← sub_eq_zero, ← AddCircle.coe_sub] at h2
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2*π)).1 h2
    rw [zsmul_eq_mul] at hk
    have h4 : a = conj b + k * (2*π) * Complex.I := by
      apply Complex.ext
      · simp [h3]
      · simp; linarith
    refine ⟨((-1)^k : ℂ), by rw [← mul_zpow]; norm_num, fun v => ?_⟩
    change conj (Complex.sinh ((v - b)/2)) = (-1)^k * Complex.sinh ((conj v - a)/2)
    rw [← Complex.sinh_conj, h4, show (conj v - (conj b + k * (2*π) * Complex.I))/2 = conj ((v - b)/2) - k * (π * Complex.I) by
      rw [map_div₀, map_sub, map_ofNat]; ring, sinh_shift, ← mul_assoc, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul]
  · cases h
  · cases h
  · have h1 : a = b := Sum.inr_injective h
    refine ⟨1, one_mul 1, fun v => ?_⟩
    change conj (Complex.exp _) = 1 * Complex.exp _
    rw [one_mul, ← Complex.exp_conj, h1, map_mul, map_div₀, map_ofNat]
    congr 2
    cases b
    · exact map_one _
    · change conj (-1 : ℂ) = -1
      rw [map_neg, map_one]

/-- The zeros of Q are countable. -/
theorem Qplane_zeros {n : ℕ} (r : Fin n → ℂ ⊕ Bool) : {v | Qplane r v = 0}.Countable := by
  refine (countable_range fun p : Fin n × ℤ => Sum.elim id (fun _ => 0) (r p.1) - 2 * (p.2 * π) * Complex.I).mono fun v hv => ?_
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 (show ∏ i, facP v (r i) = 0 from hv)
  rcases hri : r i with b | b
  · rw [hri] at hi
    have h1 : Complex.sin ((v - b)/2 * Complex.I) = 0 := by
      rw [Complex.sin_mul_I, show Complex.sinh ((v - b)/2) = 0 from hi, zero_mul]
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h1
    refine ⟨(i, k), ?_⟩
    change Sum.elim id (fun _ => 0) (r i) - 2 * (k * π) * Complex.I = v
    rw [hri, Sum.elim_inl, id, ← hk]
    linear_combination (b - v) * Complex.I_mul_I
  · rw [hri] at hi
    exact absurd hi (Complex.exp_ne_zero _)

/-- Q(w + 2πim) = ±Q(w). -/
theorem Qplane_zper {n : ℕ} (r : Fin n → ℂ ⊕ Bool) (m : ℤ) :
    ∃ θ : ℂ, θ * θ = 1 ∧ ∀ w, Qplane r (w + m * ((2 * π : ℝ) * Complex.I)) = θ * Qplane r w := by
  obtain ⟨ς, h1, h2⟩ := Qplane_per r
  rcases mul_self_eq_one_iff.1 h1 with rfl | rfl
  · have h : Function.Periodic (Qplane r) ((2 * π : ℝ) * Complex.I) := fun w => by rw [h2, one_mul]
    exact ⟨1, one_mul 1, fun w => by rw [h.int_mul, one_mul]⟩
  · have h : Function.Antiperiodic (Qplane r) ((2 * π : ℝ) * Complex.I) := fun w => by rw [h2, neg_one_mul]
    exact ⟨(-1)^m, by rw [← mul_zpow]; norm_num, fun w => by rw [h.add_int_mul_eq, Int.cast_negOnePow]⟩

/-- The case Δ < 1: η = it, φ_D = mπ, excluded line x = 0. -/
theorem geo_plane (t : ℝ) (m : ℤ) {n : ℕ} {r : Fin n → ℂ ⊕ Bool}
    (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, cylP (r (σ i)) = reflCyl (cylP (r i))) :
    MidGeo Complex.sinh Complex.cosh t (m * π) ((-1)^m) {0} (Qplane r) where
  sym := sym_plane m
  cs := Complex.continuous_sinh
  cc := Complex.continuous_cosh
  reg w hw := reg_plane hw
  closed := isClosed_singleton
  count := countable_singleton 0
  refl := by
    obtain ⟨θ, hθ, h⟩ := Qplane_conj hr
    obtain ⟨θ', hθ', h'⟩ := Qplane_zper r m
    refine ⟨θ * θ', mul_ne_zero (left_ne_zero_of_mul_eq_one hθ) (left_ne_zero_of_mul_eq_one hθ'), fun v => ?_⟩
    rw [h, show conj v + 2 * ((((m:ℝ) * π : ℝ) : ℂ) * Complex.I) = conj v + m * ((2 * π : ℝ) * Complex.I) by push_cast; ring, h']
    linear_combination (-(θ * Qplane r (conj v))) * hθ'
  zeros := Qplane_zeros r

/-! ### The identity -/

section EasyPlane
variable (t : ℝ) (m : ℤ) {n : ℕ} {r : Fin n → ℂ ⊕ Bool}
  (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, cylP (r (σ i)) = reflCyl (cylP (r i))) (e : Ends) (he : UnitTwist e) (L D : ℕ)
include hr he

/-- **The identity on the midline before (3.15), Δ < 1, for the sums (2.8).**  Let η = it with t real, in the paper t = πα, and
let φ_D = mπ, m ∈ ℤ.  If the roots are invariant under complex conjugation with multiplicity, and |𝔱| = 1 for periodic ends,
then |F_{0D}(w)| = |F_{1,D+1}(w)| at w = x + iφ_D - Dη for every real x ≠ 0. -/
theorem norm_fused_mid_easyPlane {w : ℂ} (hm : w.im = m * π - D * t) (h0 : w.re ≠ 0) :
    ‖fused (e.h Complex.sinh Complex.cosh (t * Complex.I) L) (Qplane r) t 0 D w‖ =
      ‖fused (e.h Complex.sinh Complex.cosh (t * Complex.I) L) (Qplane r) t 1 (D+1) w‖ :=
  (geo_plane t m hr).norm_fused_mid e he L D hm h0

/-- **The identity on the midline before (3.15), Δ < 1.**  Let F_{0D} and F_{1,D+1} be continuous on an open set U and equal to
the sums (2.8) wherever the Baxter polynomials at the vertices do not vanish.  Under the hypotheses of
`norm_fused_mid_easyPlane`, |F_{0D}(w)| = |F_{1,D+1}(w)| at every point w = x + iφ_D - Dη of U. -/
theorem norm_mid_easyPlane {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : ContExt (e.h Complex.sinh Complex.cosh (t * Complex.I) L) (Qplane r) t (arcsAB D) U F) {w : ℂ} (hw : w ∈ U)
    (hm : w.im = m * π - D * t) : ‖F 0 D w‖ = ‖F 1 (D+1) w‖ :=
  (geo_plane t m hr).norm_mid e he L D hU hF hw hm

/-- The identity at two points w = x + iy + iφ_D - Dη and w' = x - iy + iφ_D - Dη, x ≠ 0, Δ < 1, for the sums (2.8):
|F_{0D}(w)| = |κ_D(w')||F_{1,D+1}(w')| with the factor κ_D of `norm_fused_refl_isotropic`. -/
theorem norm_fused_refl_easyPlane {w w' : ℂ} (h1 : w'.re = w.re) (h2 : w.im + w'.im = 2 * (m * π) - 2 * D * t) (h0 : w.re ≠ 0) :
    ‖fused (e.h Complex.sinh Complex.cosh (t * Complex.I) L) (Qplane r) t 0 D w‖ =
      ‖mirror Complex.sinh Complex.cosh (t * Complex.I) e D w'‖ *
        ‖fused (e.h Complex.sinh Complex.cosh (t * Complex.I) L) (Qplane r) t 1 (D+1) w'‖ :=
  (geo_plane t m hr).norm_fused_refl e he L D h1 h2 h0

/-- The statement of `norm_fused_refl_easyPlane` for functions F_{0D}, F_{1,D+1} as in `norm_mid_easyPlane`. -/
theorem norm_refl_easyPlane {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : ContExt (e.h Complex.sinh Complex.cosh (t * Complex.I) L) (Qplane r) t (arcsAB D) U F) {w w' : ℂ} (hw : w ∈ U)
    (hw' : w' ∈ U) (h1 : w'.re = w.re) (h2 : w.im + w'.im = 2 * (m * π) - 2 * D * t) (h0 : w.re ≠ 0) :
    ‖F 0 D w‖ = ‖mirror Complex.sinh Complex.cosh (t * Complex.I) e D w'‖ * ‖F 1 (D+1) w'‖ :=
  (geo_plane t m hr).norm_refl e he L D hU hF hw hw' h1 h2 h0

end EasyPlane

/-! ### The edge functions -/

/-- |𝗌(u_0(w))| = |𝗌(u_D(w'))| at w = x + iy + iφ - Dη and w' = x - iy + iφ - Dη, with u_j(w) = w/2 + jη and η = it.  The weights
are given by `sym_line`, `sym_circ` and `sym_plane`. -/
theorem RealSym.norm_edge {s c : ℂ → ℂ} {t φ : ℝ} {ε : ℂ} (S : RealSym s c (φ * Complex.I) ε) {D : ℕ} {w w' : ℂ}
    (h1 : w'.re = w.re) (h2 : w.im + w'.im = 2 * φ - 2 * D * t) : ‖s (w/2)‖ = ‖s (w'/2 + D * (t * Complex.I))‖ := by
  have h := conj_edge (η := t * Complex.I) (by simp) (Nat.zero_le D) (conj_pt h1 h2)
  rw [Nat.cast_zero, zero_mul, add_zero, Nat.sub_zero] at h
  rw [← Complex.norm_conj, S.sc, h, S.st, norm_mul, S.norm_eps, one_mul]

/-! ### The lengths of the rows -/

theorem wP_re (α : ℝ) (j : ℕ) (p : ℝ × ℝ) : (wP α j p).re = p.1 := by
  unfold wP; simp

theorem wP_im (α : ℝ) (j : ℕ) (p : ℝ × ℝ) :
    (wP α j p).im = Ang.phD α j + p.2 - ((row α j).u + (row α j).v : ℕ) * (π*α) := by
  unfold wP; simp

/-- |sinh(u_0)| at x + iy + iφ_D - Dη is |sinh(u_D)| at x - iy + iφ_D - Dη, for D = u_j + v_j. -/
theorem norm_edge_row (α : ℝ) (j : ℕ) (x y : ℝ) : ‖Complex.sinh (wP α j (x, y)/2)‖ =
    ‖Complex.sinh (wP α j (x, -y)/2 + ((row α j).u + (row α j).v : ℕ) * ((π*α : ℝ) * Complex.I))‖ := by
  obtain ⟨m, hm⟩ := Ang.phD_int α j
  exact (sym_plane m).norm_edge (by rw [wP_re, wP_re]) (by rw [wP_im, wP_im, hm]; ring)

section Row
variable (α : ℝ) (j : ℕ) {n : ℕ} {r : Fin n → ℂ ⊕ Bool}
  (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, cylP (r (σ i)) = reflCyl (cylP (r i))) (e : Ends) (he : UnitTwist e) (L : ℕ)
include hr he

/-- **The identity on the midline before (3.15) for the length D = u_j + v_j of the j-th row, for the sums (2.8).**  Let
η = iπα.  If the roots are invariant under complex conjugation with multiplicity, and |𝔱| = 1 for periodic ends, then
|F_{0D}(w)| = |F_{1,D+1}(w)| at w = x + iφ_D - Dη for every real x ≠ 0. -/
theorem norm_fused_mid_row {x : ℝ} (hx : x ≠ 0) :
    ‖fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) 0 ((row α j).u + (row α j).v)
        (wP α j (x, 0))‖ =
      ‖fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) 1 ((row α j).u + (row α j).v + 1)
        (wP α j (x, 0))‖ := by
  obtain ⟨m, hm⟩ := Ang.phD_int α j
  exact norm_fused_mid_easyPlane (π*α) m hr e he L _ (by rw [wP_im, hm]; ring) (by rwa [wP_re])

/-- **The identity on the midline before (3.15) for the length D = u_j + v_j of the j-th row.**  Let F_{0D} and F_{1,D+1} be
continuous on an open set U and equal to the sums (2.8) wherever the Baxter polynomials at the vertices do not vanish.  Under the
hypotheses of `norm_fused_mid_row`, |F_{0D}(w)| = |F_{1,D+1}(w)| at every point w = x + iφ_D - Dη of U. -/
theorem norm_mid_row {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : ContExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α)
      (arcsAB ((row α j).u + (row α j).v)) U F) {x : ℝ} (hw : wP α j (x, 0) ∈ U) :
    ‖F 0 ((row α j).u + (row α j).v) (wP α j (x, 0))‖ = ‖F 1 ((row α j).u + (row α j).v + 1) (wP α j (x, 0))‖ := by
  obtain ⟨m, hm⟩ := Ang.phD_int α j
  exact norm_mid_easyPlane (π*α) m hr e he L _ hU hF hw (by rw [wP_im, hm]; ring)

/-- The identity at the two points x + iy + iφ_D - Dη and x - iy + iφ_D - Dη, x ≠ 0, D = u_j + v_j, for the sums (2.8), with the
factor κ_D of `norm_fused_refl_isotropic`. -/
theorem norm_fused_refl_row {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    ‖fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) 0 ((row α j).u + (row α j).v)
        (wP α j (x, y))‖ =
      ‖mirror Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) e ((row α j).u + (row α j).v) (wP α j (x, -y))‖ *
      ‖fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) 1 ((row α j).u + (row α j).v + 1)
        (wP α j (x, -y))‖ := by
  obtain ⟨m, hm⟩ := Ang.phD_int α j
  exact norm_fused_refl_easyPlane (π*α) m hr e he L _ (by rw [wP_re, wP_re]) (by rw [wP_im, wP_im, hm]; ring) (by rwa [wP_re])

/-- The statement of `norm_fused_refl_row` for functions F_{0D}, F_{1,D+1} as in `norm_mid_row`. -/
theorem norm_refl_row {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : ContExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α)
      (arcsAB ((row α j).u + (row α j).v)) U F) {x y : ℝ} (hx : x ≠ 0) (hw : wP α j (x, y) ∈ U) (hw' : wP α j (x, -y) ∈ U) :
    ‖F 0 ((row α j).u + (row α j).v) (wP α j (x, y))‖ =
      ‖mirror Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) e ((row α j).u + (row α j).v) (wP α j (x, -y))‖ *
        ‖F 1 ((row α j).u + (row α j).v + 1) (wP α j (x, -y))‖ := by
  obtain ⟨m, hm⟩ := Ang.phD_int α j
  exact norm_refl_easyPlane (π*α) m hr e he L _ hU hF hw hw' (by rw [wP_re, wP_re]) (by rw [wP_im, wP_im, hm]; ring)
    (by rwa [wP_re])

end Row

#print axioms norm_fused_mid_easyPlane
#print axioms norm_mid_easyPlane
#print axioms norm_fused_refl_easyPlane
#print axioms norm_refl_easyPlane
#print axioms norm_fused_mid_row
#print axioms norm_mid_row
#print axioms norm_fused_refl_row
#print axioms norm_refl_row
#print axioms RealSym.norm_edge
#print axioms norm_edge_row

end XXZ.AnnalsGibbs.TBA.Inv
end
