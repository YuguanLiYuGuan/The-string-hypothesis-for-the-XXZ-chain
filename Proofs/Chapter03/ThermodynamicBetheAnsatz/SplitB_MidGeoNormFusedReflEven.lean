import AnnalsGibbs.ClaudeTBAPsiD
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
The reflection identity on the midline (04_inversion.tex:350-357).

Let w = x + iy + iφ_D - Dη and w' = x - iy + iφ_D - Dη, so that conj w = w' + 2Dη - 2iφ_D, with φ_D = 0 for Δ ≥ 1 and φ_D ∈ πℤ
in the easy plane.  If the roots of Q are invariant under complex conjugation, then conj Q_l(w) = θQ_{D+1-l}(w') with a sign θ
independent of l.  If the fields are real and |𝔱| = 1, then conj h_l(w) = κh_{D-l}(w') by (2.7), where κ does not depend
on l.  Reversal of the sum in (2.8) gives

  conj F_{0D}(w) = κ F_{1,D+1}(w').

Up to a sign, κ = 𝔱^D for periodic ends and κ = Π_{l=0}^D B(-u_l)/B(u_l), u_l = w'/2 + lη, for open ends (`mirror`).  On the
midline y = 0 the points w and w' agree and |κ| = 1, hence |F_{0D}| = |F_{1,D+1}|.  For open ends |κ| = 1 also holds for y ≠ 0
if g_- + g_+ = 0, but not for general fields; κ does not depend on the length L up to a sign.

The lines on which the edge factors have zeros or poles are x = 0, and for Δ > 1 also x = π modulo 2π.  In the last section
F_{0D} and F_{1,D+1} are replaced by continuous functions that agree with the fused sums wherever the Baxter polynomials at the
vertices do not vanish.  The identity then holds without exceptions.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter
open scoped Topology Real ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Inv
open Lim Seg Axis Har

/-! ### Reversal of the sum -/

/-- Reversal of the sum in (2.8): if conj Q_l = θQ'_{D+1-l} for l ≤ D and conj h_l = κh'_{D-l} for l < D, then
conj F_{0D} = κF'_{1,D+1}. -/
theorem Fu_conj {h h' Q Q' : ℕ → ℂ} {D : ℕ} {θ κ : ℂ} (hθ : θ ≠ 0) (hQ : ∀ l ≤ D, conj (Q l) = θ * Q' (D+1-l))
    (hh : ∀ l < D, conj (h l) = κ * h' (D-l)) : conj (Fu h Q 0 D) = κ * Fu h' Q' 1 (D+1) := by
  have e1 : ∀ l ∈ Finset.Ico 0 D, conj (Yr h Q l) = κ * (θ * θ)⁻¹ * Yr h' Q' (D-l) := fun l hl => by
    have hl' : l < D := (Finset.mem_Ico.1 hl).2
    unfold Yr
    rw [map_div₀, map_mul, hh l hl', hQ l hl'.le, hQ (l+1) hl', show D+1-(l+1) = D-l by omega, show D+1-l = D-l+1 by omega,
      show θ * Q' (D-l+1) * (θ * Q' (D-l)) = θ * θ * (Q' (D-l) * Q' (D-l+1)) by ring, div_eq_mul_inv, div_eq_mul_inv,
      mul_inv (θ * θ)]
    ring
  have e2 := Finset.sum_Ico_reflect (Yr h' Q') 0 (show D ≤ D + 1 by omega)
  rw [show D + 1 - D = 1 by omega, Nat.sub_zero] at e2
  unfold Fu
  rw [map_mul, map_mul, map_sum, Finset.sum_congr rfl e1, ← Finset.mul_sum, e2, hQ 0 (Nat.zero_le _), hQ D le_rfl, Nat.sub_zero,
    show D + 1 - D = 1 by omega]
  field_simp

/-! ### The real structure of the weights -/

/-- The symmetries of the functions 𝗌 and 𝖼: they are real, odd and even, and a shift by τ multiplies both by the same sign ε.
In the applications τ = iφ_D. -/
structure RealSym (s c : ℂ → ℂ) (τ ε : ℂ) : Prop where
  sc : ∀ v, conj (s v) = s (conj v)
  cc : ∀ v, conj (c v) = c (conj v)
  so : ∀ v, s (-v) = -s v
  ce : ∀ v, c (-v) = c v
  st : ∀ v, s (v - τ) = ε * s v
  ct : ∀ v, c (v - τ) = ε * c v
  ee : ε * ε = 1

/-- The twist has modulus one, that is the twist angle φ in 𝔱 = e^{-iφ} is real.  The fields g_± of `Ends.op` are real by
definition. -/
def UnitTwist : Ends → Prop
  | .per tw _ => ‖tw‖ = 1
  | .op _ _ => True

/-- The factor between conj F_{0D} and F_{1,D+1}, up to a sign: 𝔱^D for periodic ends, and Π_{l=0}^D B(-u_l)/B(u_l) with
u_l = w/2 + lη for open ends. -/
def mirror (s c : ℂ → ℂ) (η : ℂ) : Ends → ℕ → ℂ → ℂ
  | .per tw _ => fun D _ => tw ^ D
  | .op gm gp => fun D w => ∏ l ∈ Finset.range (D+1), BEnd s c η gm gp (-(w/2 + l*η)) / BEnd s c η gm gp (w/2 + l*η)

section Edge
variable {s c : ℂ → ℂ} {τ ε η : ℂ}

theorem RealSym.ne (S : RealSym s c τ ε) : ε ≠ 0 := left_ne_zero_of_mul_eq_one S.ee

theorem RealSym.norm_eps (S : RealSym s c τ ε) : ‖ε‖ = 1 := by
  have h := congrArg (fun z : ℂ => ‖z‖) S.ee
  beta_reduce at h
  rw [norm_mul, norm_one] at h
  nlinarith [norm_nonneg ε]

theorem RealSym.s_im (S : RealSym s c τ ε) (hη : conj η = -η) : (s η).re = 0 := by
  have h := S.sc η
  rw [hη, S.so] at h
  have h1 := congrArg Complex.re h
  rw [Complex.conj_re, Complex.neg_re] at h1
  linarith

/-- conj b(v) = b(-conj v), since [1] = 𝗌(η) is imaginary. -/
theorem RealSym.bEnd_conj (S : RealSym s c τ ε) (hη : conj η = -η) (g : ℝ) (v : ℂ) :
    conj (bEnd s c η g v) = bEnd s c η g (-conj v) := by
  unfold bEnd
  rw [map_sub, map_div₀, map_mul, map_mul, S.cc, S.sc, S.sc, hη, S.so, S.so, S.ce, Complex.conj_ofReal, map_ofNat]
  ring

/-- conj B(v) = B(-conj v). -/
theorem RealSym.BEnd_conj (S : RealSym s c τ ε) (hη : conj η = -η) (gm gp : ℝ) (v : ℂ) :
    conj (BEnd s c η gm gp v) = BEnd s c η gm gp (-conj v) := by
  unfold BEnd; rw [map_mul, S.bEnd_conj hη, S.bEnd_conj hη]

theorem RealSym.BEnd_tau (S : RealSym s c τ ε) (gm gp : ℝ) (v : ℂ) : BEnd s c η gm gp (v - τ) = BEnd s c η gm gp v := by
  have h : ∀ g : ℝ, bEnd s c η g (v - τ) = ε * bEnd s c η g v := fun g => by unfold bEnd; rw [S.st, S.ct]; ring
  unfold BEnd
  rw [h, h]
  linear_combination (bEnd s c η gm v * bEnd s c η gp v) * S.ee

theorem RealSym.BEnd_tau' (S : RealSym s c τ ε) (gm gp : ℝ) (v : ℂ) :
    BEnd s c η gm gp (-(v - τ)) = BEnd s c η gm gp (-v) := by
  have h : ∀ g : ℝ, bEnd s c η g (-(v - τ)) = ε * bEnd s c η g (-v) := fun g => by
    unfold bEnd; rw [S.so, S.ce, S.st, S.ct, S.so, S.ce]; ring
  unfold BEnd
  rw [h, h]
  linear_combination (bEnd s c η gm (-v) * bEnd s c η gp (-v)) * S.ee

/-- B(±u_j) ≠ 0 off the excluded lines. -/
theorem RealSym.BEnd_ne (S : RealSym s c τ ε) (hη : conj η = -η) {w : ℂ} (hw : EdgeReg s c η w) (gm gp : ℝ) (j : ℕ) :
    BEnd s c η gm gp (w/2 + j*η) ≠ 0 ∧ BEnd s c η gm gp (-(w/2 + j*η)) ≠ 0 :=
  ⟨mul_ne_zero (bEnd_ne (S.s_im hη) _ (hw j).1) (bEnd_ne (S.s_im hη) _ (hw j).1),
    mul_ne_zero (bEnd_ne (S.s_im hη) _ (hw j).2.1) (bEnd_ne (S.s_im hη) _ (hw j).2.1)⟩

/-- conj u_l(w) = u_{D-l}(w') - τ if conj w = w' + 2Dη - 2τ. -/
theorem conj_edge (hη : conj η = -η) {D l : ℕ} (hl : l ≤ D) {w w' : ℂ} (hw : conj w = w' + 2 * D * η - 2 * τ) :
    conj (w/2 + l*η) = (w'/2 + ((D-l : ℕ) : ℂ)*η) - τ := by
  rw [map_add, map_mul, map_div₀, map_ofNat, map_natCast, hη, hw, Nat.cast_sub hl]; ring

/-- By (2.7), conj h_l(w) = κh_{D-l}(w') for 0 ≤ l ≤ D if conj w = w' + 2Dη - 2τ, where κ does not depend on l. -/
theorem h_conj (S : RealSym s c τ ε) (hη : conj η = -η) (e : Ends) (he : UnitTwist e) (L : ℕ) {D l : ℕ} (hl : l ≤ D)
    {w w' : ℂ} (hw : conj w = w' + 2 * D * η - 2 * τ) (hr : EdgeReg s c η w') :
    conj (e.h s c η L l w) = ε ^ (e.r * L) * mirror s c η e D w' * e.h s c η L (D-l) w' := by
  have hs : conj (s (w/2 + l*η)) = ε * s (w'/2 + ((D-l : ℕ) : ℂ)*η) := by rw [S.sc, conj_edge hη hl hw, S.st]
  cases e with
  | per tw h =>
    have h1 : conj tw = tw⁻¹ := (Complex.inv_eq_conj he).symm
    have h2 : tw ^ D = tw ^ l * tw ^ (D-l) := by rw [← pow_add, Nat.add_sub_cancel' hl]
    have h3 : tw ^ (D-l) ≠ 0 := pow_ne_zero _ h
    change conj ((tw ^ l)⁻¹ * s (w/2 + l*η) ^ L) =
      ε ^ (1 * L) * tw ^ D * ((tw ^ (D-l))⁻¹ * s (w'/2 + ((D-l : ℕ) : ℂ)*η) ^ L)
    rw [map_mul, map_inv₀, map_pow, map_pow, hs, h1, inv_pow, inv_inv, h2, one_mul, mul_pow]
    field_simp
  | op gm gp =>
    have hb := fun j => S.BEnd_ne hη hr gm gp j
    set B := BEnd s c η gm gp with hB
    set u : ℕ → ℂ := fun j => w'/2 + j*η with hu
    have c1 : ∀ i ≤ D, conj (B (w/2 + i*η)) = B (-(u (D-i))) := fun i hi => by
      rw [hB, S.BEnd_conj hη, conj_edge hη hi hw, S.BEnd_tau']
    have c2 : ∀ i ≤ D, conj (B (-(w/2 + i*η))) = B (u (D-i)) := fun i hi => by
      rw [hB, S.BEnd_conj hη, map_neg, neg_neg, conj_edge hη hi hw, S.BEnd_tau]
    let ρ : ℕ → ℂ := fun i => B (-(u i)) / B (u i)
    have c3 : conj (rEnd s c η gm gp l w) = ∏ i ∈ Finset.range l, ρ (D-i) := by
      unfold rEnd
      rw [map_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i ≤ D := (Finset.mem_range.1 hi).le.trans hl
      rw [map_div₀, c1 i hi', c2 i hi']
    have c4 : (∏ i ∈ Finset.range (D-l), ρ i) * rEnd s c η gm gp (D-l) w' = 1 := by
      unfold rEnd
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      have h1 : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → b / a * (a / b) = 1 := fun a b ha hb => by field_simp
      exact h1 _ _ (hb i).1 (hb i).2
    have c5 : ∏ i ∈ Finset.range (D+1), ρ i =
        (∏ i ∈ Finset.range (D-l), ρ i) * (ρ (D-l) * ∏ i ∈ Finset.range l, ρ (D-i)) := by
      have h1 := Finset.prod_Ico_reflect ρ 0 (show l ≤ D + 1 by omega)
      rw [Nat.sub_zero, show D + 1 - l = D - l + 1 by omega, Nat.Ico_zero_eq_range] at h1
      rw [h1, ← Finset.prod_eq_prod_Ico_succ_bot (show D - l < D + 1 by omega),
        Finset.prod_range_mul_prod_Ico _ (show D - l ≤ D + 1 by omega)]
    have c6 : conj (s (2 * (w/2 + l*η))) = s (2 * u (D-l)) := by
      rw [S.sc, map_mul, map_ofNat, conj_edge hη hl hw,
        show 2 * (w'/2 + ((D-l : ℕ) : ℂ)*η - τ) = 2 * u (D-l) - τ - τ by rw [hu]; ring, S.st, S.st, ← mul_assoc, S.ee, one_mul]
    change conj (rEnd s c η gm gp l w * (s (2 * (w/2 + l*η)) * s (w/2 + l*η) ^ (2*L)) / B (-(w/2 + l*η))) =
      ε ^ (2 * L) * (∏ i ∈ Finset.range (D+1), ρ i) *
        (rEnd s c η gm gp (D-l) w' * (s (2 * u (D-l)) * s (u (D-l)) ^ (2*L)) / B (-(u (D-l))))
    rw [map_div₀, map_mul, map_mul, map_pow, c2 l hl, c3, c6, hs, c5, mul_pow]
    have c7 : ρ (D-l) / B (-(u (D-l))) = 1 / B (u (D-l)) := by
      have h1 : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → b / a / b = 1 / a := fun a b ha hb => by field_simp
      exact h1 _ _ (hb (D-l)).1 (hb (D-l)).2
    linear_combination (-(ε ^ (2*L) * (∏ i ∈ Finset.range l, ρ (D-i)) * s (2 * u (D-l)) * s (u (D-l)) ^ (2*L) *
      (ρ (D-l) / B (-(u (D-l)))))) * c4 -
      (ε ^ (2*L) * (∏ i ∈ Finset.range l, ρ (D-i)) * s (2 * u (D-l)) * s (u (D-l)) ^ (2*L)) * c7

/-- On the midline conj w = w + 2Dη - 2τ the factor `mirror` has modulus one. -/
theorem mirror_norm (S : RealSym s c τ ε) (hη : conj η = -η) (e : Ends) (he : UnitTwist e) {D : ℕ} {w : ℂ}
    (hw : conj w = w + 2 * D * η - 2 * τ) (hr : EdgeReg s c η w) : ‖mirror s c η e D w‖ = 1 := by
  cases e with
  | per tw h =>
    change ‖tw ^ D‖ = 1
    rw [norm_pow, show ‖tw‖ = 1 from he, one_pow]
  | op gm gp =>
    have hb := fun j => S.BEnd_ne hη hr gm gp j
    change ‖∏ l ∈ Finset.range (D+1), BEnd s c η gm gp (-(w/2 + l*η)) / BEnd s c η gm gp (w/2 + l*η)‖ = 1
    have h1 : ∀ i ∈ Finset.range (D+1), ‖BEnd s c η gm gp (-(w/2 + i*η))‖ = ‖BEnd s c η gm gp (w/2 + ((D+1-1-i : ℕ) : ℂ)*η)‖ :=
      fun i hi => by
        have hi' : i ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [← Complex.norm_conj, S.BEnd_conj hη, map_neg, neg_neg, conj_edge hη hi' hw, S.BEnd_tau, Nat.add_sub_cancel]
    rw [Finset.prod_div_distrib, norm_div, norm_prod, norm_prod, Finset.prod_congr rfl h1,
      Finset.prod_range_reflect (fun i => ‖BEnd s c η gm gp (w/2 + i*η)‖)]
    exact div_self (Finset.prod_ne_zero_iff.2 fun i _ => norm_ne_zero_iff.2 (hb i).1)

/-- For periodic ends and for open ends with g_- + g_+ = 0 the factor `mirror` has modulus one everywhere. -/
theorem mirror_norm_even (S : RealSym s c τ ε) (hη : conj η = -η) (e : Ends) (he : UnitTwist e)
    (h0 : ∀ gm gp, e = .op gm gp → gm + gp = 0) (D : ℕ) {w : ℂ} (hr : EdgeReg s c η w) : ‖mirror s c η e D w‖ = 1 := by
  cases e with
  | per tw h =>
    change ‖tw ^ D‖ = 1
    rw [norm_pow, show ‖tw‖ = 1 from he, one_pow]
  | op gm gp =>
    have hg : gp = -gm := by linarith [h0 gm gp rfl]
    have hb := fun j => S.BEnd_ne hη hr gm gp j
    change ‖∏ l ∈ Finset.range (D+1), BEnd s c η gm gp (-(w/2 + l*η)) / BEnd s c η gm gp (w/2 + l*η)‖ = 1
    rw [Finset.prod_eq_one fun i _ => ?_, norm_one]
    rw [show BEnd s c η gm gp (-(w/2 + i*η)) = BEnd s c η gm gp (w/2 + i*η) by
      rw [hg]; unfold BEnd bEnd; rw [S.so, S.ce]; push_cast; ring]
    exact div_self (hb i).1

/-- **04_inversion.tex:350-357 with the phase.**  Let conj w = w' + 2Dη - 2τ, η = it, and let conj Q(v) = θQ(conj v + 2τ) with a
constant θ ≠ 0.  Then conj F_{0D}(w) = κF_{1,D+1}(w'), where κ is `mirror` up to the sign ε^{rL}. -/
theorem fused_conj (S : RealSym s c τ ε) (t : ℝ) (e : Ends) (he : UnitTwist e) (L D : ℕ) {Q : ℂ → ℂ} {θ : ℂ} (hθ : θ ≠ 0)
    (hQ : ∀ v, conj (Q v) = θ * Q (conj v + 2 * τ)) {w w' : ℂ} (hw : conj w = w' + 2 * D * (t * Complex.I) - 2 * τ)
    (hr : EdgeReg s c (t * Complex.I) w') :
    conj (fused (e.h s c (t * Complex.I) L) Q t 0 D w) =
      ε ^ (e.r * L) * mirror s c (t * Complex.I) e D w' * fused (e.h s c (t * Complex.I) L) Q t 1 (D+1) w' := by
  have hη : conj ((t : ℂ) * Complex.I) = -(t * Complex.I) := by rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  refine Fu_conj hθ (fun l hl => ?_) fun l hl => h_conj S hη e he L hl.le hw hr
  rw [hQ]
  congr 2
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, hw, Nat.cast_sub (show l ≤ D + 1 by omega)]
  push_cast; ring

/-- |F_{0D}(w)| = |κ||F_{1,D+1}(w')| for conj w = w' + 2Dη - 2τ. -/
theorem norm_fused_conj (S : RealSym s c τ ε) (t : ℝ) (e : Ends) (he : UnitTwist e) (L D : ℕ) {Q : ℂ → ℂ} {θ : ℂ} (hθ : θ ≠ 0)
    (hQ : ∀ v, conj (Q v) = θ * Q (conj v + 2 * τ)) {w w' : ℂ} (hw : conj w = w' + 2 * D * (t * Complex.I) - 2 * τ)
    (hr : EdgeReg s c (t * Complex.I) w') :
    ‖fused (e.h s c (t * Complex.I) L) Q t 0 D w‖ =
      ‖mirror s c (t * Complex.I) e D w'‖ * ‖fused (e.h s c (t * Complex.I) L) Q t 1 (D+1) w'‖ := by
  rw [← Complex.norm_conj, fused_conj S t e he L D hθ hQ hw hr, norm_mul, norm_mul, norm_pow, S.norm_eps, one_pow, one_mul]

end Edge

/-! ### Functions equal to the fused sums off the zeros of the Baxter polynomials -/

/-- Two continuous functions on an open set of real numbers that agree off a countable set are equal. -/
theorem eq_of_countable {f g : ℝ → ℝ} {V Z : Set ℝ} (hV : IsOpen V) (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (hZ : Z.Countable) (h : ∀ x ∈ V, x ∉ Z → f x = g x) {x : ℝ} (hx : x ∈ V) : f x = g x := by
  have h1 : EqOn f g (V ∩ Zᶜ) := fun y hy => h y hy.1 hy.2
  exact h1.of_subset_closure hf hg inter_subset_left ((hZ.dense_compl ℝ).open_subset_closure_inter hV) hx

/-- A horizontal line meets the zeros of Q(w + (2l-1)η), l ∈ ℕ, in a countable set. -/
theorem countable_line {Q : ℂ → ℂ} (hQ : {v | Q v = 0}.Countable) (t : ℝ) (w : ℂ) :
    {x : ℝ | ¬ ∀ l : ℕ, Q (w + x + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0}.Countable := by
  have h1 : {x : ℝ | ¬ ∀ l : ℕ, Q (w + x + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0} =
      ⋃ l : ℕ, (fun x : ℝ => w + x + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ⁻¹' {v | Q v = 0} := by
    ext x; simp
  rw [h1]
  refine countable_iUnion fun l => hQ.preimage fun x y hxy => ?_
  have h2 := add_left_cancel (add_right_cancel hxy)
  exact_mod_cast h2

/-- For the listed arcs (i,j) the functions F_ij are continuous on U, and they are equal to the sums Q_iQ_j Σ_l h_l/(Q_lQ_{l+1})
of (2.8) wherever the Baxter polynomials at the vertices do not vanish. -/
def ContExt (h : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (t : ℝ) (S : Finset (ℕ × ℕ)) (U : Set ℂ) (F : ℕ → ℕ → ℂ → ℂ) : Prop :=
  ∀ a ∈ S, ContinuousOn (F a.1 a.2) U ∧ ∀ w ∈ U,
    (∀ l : ℕ, Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0) → F a.1 a.2 w = fused h Q t a.1 a.2 w

/-- The condition `Har.ZeroFree` used for (6.1) implies `ContExt`. -/
theorem contExt_of_zeroFree {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {t : ℝ} {S : Finset (ℕ × ℕ)} {U : Set ℂ} {F : ℕ → ℕ → ℂ → ℂ}
    (hZ : ZeroFree h Q t S U F) : ContExt h Q t S U F := fun a ha =>
  ⟨(hZ a ha).1.continuousOn, fun w hw => ((hZ a ha).2 w hw).2⟩

/-- The two arcs of p_D = F_{0D}F_{1,D+1}/(h_0h_D). -/
def arcsAB (D : ℕ) : Finset (ℕ × ℕ) := {(0, D), (1, D+1)}

/-- The properties of the weights 𝗌, 𝖼 and of a Baxter polynomial Q with conjugation invariant roots that give the reflection
identity: φ = φ_D is the phase, η = it, and E is the closed countable set of the real parts of the excluded lines. -/
structure MidGeo (s c : ℂ → ℂ) (t φ : ℝ) (ε : ℂ) (E : Set ℝ) (Q : ℂ → ℂ) : Prop where
  sym : RealSym s c (φ * Complex.I) ε
  cs : Continuous s
  cc : Continuous c
  reg : ∀ w : ℂ, w.re ∉ E → EdgeReg s c (t * Complex.I) w
  closed : IsClosed E
  count : E.Countable
  refl : ∃ θ : ℂ, θ ≠ 0 ∧ ∀ v, conj (Q v) = θ * Q (conj v + 2 * (φ * Complex.I))
  zeros : {v | Q v = 0}.Countable

section Mid
variable {s c : ℂ → ℂ} {t φ : ℝ} {ε : ℂ} {E : Set ℝ} {Q : ℂ → ℂ}

/-- conj w = w' + 2Dη - 2iφ in terms of the coordinates of w and w'. -/
theorem conj_pt {w w' : ℂ} {D : ℕ} (h1 : w'.re = w.re) (h2 : w.im + w'.im = 2 * φ - 2 * D * t) :
    conj w = w' + 2 * D * (t * Complex.I) - 2 * (φ * Complex.I) := by
  apply Complex.ext
  · simp [h1]
  · simp
    linarith

/-- The factor `mirror` is continuous off the excluded lines. -/
theorem mirror_cont (S : RealSym s c (φ * Complex.I) ε) (hs : Continuous s) (hc : Continuous c) (e : Ends) (D : ℕ) :
    ContinuousOn (mirror s c (t * Complex.I) e D) {w | EdgeReg s c (t * Complex.I) w} := by
  have hη : conj ((t : ℂ) * Complex.I) = -(t * Complex.I) := by rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  cases e with
  | per tw h => exact continuousOn_const
  | op gm gp =>
    have d : Continuous (BEnd s c (t * Complex.I) gm gp) := by unfold BEnd bEnd; fun_prop
    change ContinuousOn (fun w => ∏ l ∈ Finset.range (D+1), BEnd s c (t * Complex.I) gm gp (-(w/2 + l*(t * Complex.I))) /
      BEnd s c (t * Complex.I) gm gp (w/2 + l*(t * Complex.I))) _
    refine continuousOn_finsetProd _ fun l _ => ?_
    have d1 : Continuous fun w : ℂ => BEnd s c (t * Complex.I) gm gp (-(w/2 + l*(t * Complex.I))) := d.comp (by fun_prop)
    have d2 : Continuous fun w : ℂ => BEnd s c (t * Complex.I) gm gp (w/2 + l*(t * Complex.I)) := d.comp (by fun_prop)
    exact d1.continuousOn.div d2.continuousOn fun w hw => (S.BEnd_ne hη hw gm gp l).1

/-- |F_{0D}(x+iy+iφ_D-Dη)| = |κ||F_{1,D+1}(x-iy+iφ_D-Dη)| for the fused sums, off the excluded lines. -/
theorem MidGeo.norm_fused_refl (G : MidGeo s c t φ ε E Q) (e : Ends) (he : UnitTwist e) (L D : ℕ) {w w' : ℂ}
    (h1 : w'.re = w.re) (h2 : w.im + w'.im = 2 * φ - 2 * D * t) (h0 : w.re ∉ E) :
    ‖fused (e.h s c (t * Complex.I) L) Q t 0 D w‖ =
      ‖mirror s c (t * Complex.I) e D w'‖ * ‖fused (e.h s c (t * Complex.I) L) Q t 1 (D+1) w'‖ := by
  obtain ⟨θ, hθ, hQ⟩ := G.refl
  exact norm_fused_conj G.sym t e he L D hθ hQ (conj_pt h1 h2) (G.reg w' (by rwa [h1]))

/-- |κ| = 1 on the midline. -/
theorem MidGeo.mirror_mid (G : MidGeo s c t φ ε E Q) (e : Ends) (he : UnitTwist e) (D : ℕ) {w : ℂ} (hm : w.im = φ - D * t)
    (h0 : w.re ∉ E) : ‖mirror s c (t * Complex.I) e D w‖ = 1 :=
  mirror_norm G.sym (by rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring) e he
    (conj_pt rfl (by rw [hm]; ring)) (G.reg w h0)

/-- |F_{0D}| = |F_{1,D+1}| at w = x+iφ_D-Dη for the fused sums, off the excluded lines. -/
theorem MidGeo.norm_fused_mid (G : MidGeo s c t φ ε E Q) (e : Ends) (he : UnitTwist e) (L D : ℕ) {w : ℂ}
    (hm : w.im = φ - D * t) (h0 : w.re ∉ E) :
    ‖fused (e.h s c (t * Complex.I) L) Q t 0 D w‖ = ‖fused (e.h s c (t * Complex.I) L) Q t 1 (D+1) w‖ := by
  rw [G.norm_fused_refl e he L D (w' := w) rfl (by rw [hm]; ring) h0, G.mirror_mid e he D hm h0, one_mul]

/-- |F_{0D}(x+iy+iφ_D-Dη)| = |F_{1,D+1}(x-iy+iφ_D-Dη)| for every y if the ends are periodic or g_- + g_+ = 0. -/
theorem MidGeo.norm_fused_refl_even (G : MidGeo s c t φ ε E Q) (e : Ends) (he : UnitTwist e)
    (hg : ∀ gm gp, e = .op gm gp → gm + gp = 0) (L D : ℕ) {w w' : ℂ} (h1 : w'.re = w.re)
    (h2 : w.im + w'.im = 2 * φ - 2 * D * t) (h0 : w.re ∉ E) :
    ‖fused (e.h s c (t * Complex.I) L) Q t 0 D w‖ = ‖fused (e.h s c (t * Complex.I) L) Q t 1 (D+1) w'‖ := by
  rw [G.norm_fused_refl e he L D h1 h2 h0, mirror_norm_even G.sym
    (by rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring) e he hg D (G.reg w' (by rwa [h1])), one_mul]

/-- |F_{0D}| = |F_{1,D+1}| at every point w = x+iφ_D-Dη of an open set on which these functions are continuous. -/
theorem MidGeo.norm_mid (G : MidGeo s c t φ ε E Q) (e : Ends) (he : UnitTwist e) (L D : ℕ) {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℕ → ℂ → ℂ} (hF : ContExt (e.h s c (t * Complex.I) L) Q t (arcsAB D) U F) {w : ℂ} (hw : w ∈ U)
    (hm : w.im = φ - D * t) : ‖F 0 D w‖ = ‖F 1 (D+1) w‖ := by
  obtain ⟨c0, e0⟩ := hF (0, D) (by simp [arcsAB])
  obtain ⟨c1, e1⟩ := hF (1, D+1) (by simp [arcsAB])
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
    change ‖F 0 D (w + x)‖ = ‖F 1 (D+1) (w + x)‖
    rw [e0 _ hx h3, e1 _ hx h3]
    exact G.norm_fused_mid e he L D (by simp [hm]) (by simpa using hxZ.1)

/-- |F_{0D}(x+iy+iφ_D-Dη)| = |κ||F_{1,D+1}(x-iy+iφ_D-Dη)| off the excluded lines, for two points of an open set on which these
functions are continuous. -/
theorem MidGeo.norm_refl (G : MidGeo s c t φ ε E Q) (e : Ends) (he : UnitTwist e) (L D : ℕ) {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℕ → ℂ → ℂ} (hF : ContExt (e.h s c (t * Complex.I) L) Q t (arcsAB D) U F) {w w' : ℂ} (hw : w ∈ U) (hw' : w' ∈ U)
    (h1 : w'.re = w.re) (h2 : w.im + w'.im = 2 * φ - 2 * D * t) (h0 : w.re ∉ E) :
    ‖F 0 D w‖ = ‖mirror s c (t * Complex.I) e D w'‖ * ‖F 1 (D+1) w'‖ := by
  obtain ⟨c0, e0⟩ := hF (0, D) (by simp [arcsAB])
  obtain ⟨c1, e1⟩ := hF (1, D+1) (by simp [arcsAB])
  have d : ∀ a : ℂ, Continuous fun x : ℝ => a + x := fun a => by fun_prop
  set V : Set ℝ := ((fun x : ℝ => w + x) ⁻¹' U ∩ (fun x : ℝ => w' + x) ⁻¹' U) ∩ (fun x : ℝ => w.re + x) ⁻¹' Eᶜ with hVd
  have hV : IsOpen V := ((hU.preimage (d w)).inter (hU.preimage (d w'))).inter (G.closed.isOpen_compl.preimage (by fun_prop))
  have k0 : ContinuousOn (fun x : ℝ => ‖F 0 D (w + x)‖) V := (c0.comp (d w).continuousOn fun x (hx : x ∈ V) => hx.1.1).norm
  have k1 : ContinuousOn (fun x : ℝ => ‖F 1 (D+1) (w' + x)‖) V := (c1.comp (d w').continuousOn fun x (hx : x ∈ V) => hx.1.2).norm
  have k2 : ContinuousOn (fun x : ℝ => ‖mirror s c (t * Complex.I) e D (w' + x)‖) V :=
    ((mirror_cont G.sym G.cs G.cc e D).comp (d w').continuousOn fun x hx => G.reg _ (by
      rw [Complex.add_re, Complex.ofReal_re, h1]; exact hx.2)).norm
  have hZ := (countable_line G.zeros t w).union (countable_line G.zeros t w')
  have h := eq_of_countable hV k0 (k2.mul k1) hZ (fun x hx hxZ => ?_) (x := 0)
    ⟨⟨by simpa using hw, by simpa using hw'⟩, by simpa using h0⟩
  · simpa using h
  · rw [mem_union, not_or] at hxZ
    have h3 : ∀ l : ℕ, Q (w + x + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0 := not_not.1 hxZ.1
    have h4 : ∀ l : ℕ, Q (w' + x + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0 := not_not.1 hxZ.2
    change ‖F 0 D (w + x)‖ = ‖mirror s c (t * Complex.I) e D (w' + x)‖ * ‖F 1 (D+1) (w' + x)‖
    rw [e0 _ hx.1.1 h3, e1 _ hx.1.2 h4]
    exact G.norm_fused_refl e he L D (by simp [h1]) (by simpa using h2) (by simpa using hx.2)

end Mid

/-! ### Baxter polynomials with conjugation invariant roots -/

/-- A product over the roots, if conjugation changes the factor of r_i into the factor of r_{σ(i)} up to a sign. -/
theorem prod_conj {α : Type*} {n : ℕ} {r : Fin n → α} {f : ℂ → α → ℂ} {σ : Equiv.Perm (Fin n)}
    (h : ∀ i, ∃ θ : ℂ, θ * θ = 1 ∧ ∀ v, conj (f v (r i)) = θ * f (conj v) (r (σ i))) :
    ∃ θ : ℂ, θ * θ = 1 ∧ ∀ v, conj (∏ i, f v (r i)) = θ * ∏ i, f (conj v) (r i) := by
  choose θ hθ h using h
  refine ⟨∏ i, θ i, by rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => hθ i, fun v => ?_⟩
  rw [map_prod, ← Equiv.prod_comp σ (fun i => f (conj v) (r i)), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => h i v

/-- conj Q(w) = Q(conj w) at Δ = 1. -/
theorem Qline_conj {n : ℕ} {r : Fin n → OnePoint ℂ}
    (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, r (σ i) = OnePoint.map (starRingEnd ℂ) (r i)) (v : ℂ) :
    conj (Qline r v) = Qline r (conj v) := by
  obtain ⟨σ, hσ⟩ := hr
  unfold Qline
  rw [map_prod, ← Equiv.prod_comp σ (fun i => (r i).elim 1 fun w' => (conj v - w') / 2)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hσ i]
  generalize r i = p
  induction p using OnePoint.rec with
  | infty => simp
  | coe w' =>
    change conj ((v - w') / 2) = (conj v - conj w') / 2
    rw [map_div₀, map_sub, map_ofNat]

/-- The zeros of Q are countable. -/
theorem Qline_zeros {n : ℕ} (r : Fin n → OnePoint ℂ) : {v | Qline r v = 0}.Countable := by
  refine ((Set.finite_range r).countable.preimage (OnePoint.coe_injective (X := ℂ))).mono fun v hv => ?_
  by_contra h
  exact (Qline_lg 1 r (w := v) fun i hi => h ⟨i, hi⟩).1 hv

/-- conj Q(w) = ±Q(conj w) for Δ > 1. -/
theorem Qcirc_conj {n : ℕ} {r : Fin n → ℂ ⊕ Bool}
    (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, cyl (r (σ i)) = conjCyl (cyl (r i))) :
    ∃ θ : ℂ, θ * θ = 1 ∧ ∀ v, conj (Qcirc r v) = θ * Qcirc r (conj v) := by
  obtain ⟨σ, hσ⟩ := hr
  refine prod_conj (f := facC) (σ := σ) fun i => ?_
  have h := hσ i
  generalize r (σ i) = a at h ⊢
  generalize r i = b at h ⊢
  rcases a with a | a <;> rcases b with b | b
  · have h1 : (((a.re : ℝ) : Circ), a.im) = (((b.re : ℝ) : Circ), -b.im) := Sum.inl_injective h
    have h2 := congrArg Prod.fst h1
    have h3 : a.im = -b.im := congrArg Prod.snd h1
    change ((a.re : ℝ) : Circ) = ((b.re : ℝ) : Circ) at h2
    rw [← sub_eq_zero, ← AddCircle.coe_sub] at h2
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2*π)).1 h2
    rw [zsmul_eq_mul] at hk
    have h4 : a = conj b + k * (2*π) := by
      apply Complex.ext
      · simp; linarith
      · simp [h3]
    refine ⟨((-1)^k : ℂ), by rw [← mul_zpow]; norm_num, fun v => ?_⟩
    change conj (Complex.sin ((v - b)/2)) = (-1)^k * Complex.sin ((conj v - a)/2)
    rw [← Complex.sin_conj, h4, show (conj v - (conj b + k * (2*π)))/2 = conj ((v - b)/2) - k * π by
      rw [map_div₀, map_sub, map_ofNat]; ring, Complex.sin_antiperiodic.sub_int_mul_eq, Int.cast_negOnePow, ← mul_assoc,
      ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul]
  · cases h
  · cases h
  · have h1 : a = !b := Sum.inr_injective h
    refine ⟨1, one_mul 1, fun v => ?_⟩
    change conj (Complex.exp _) = 1 * Complex.exp _
    rw [one_mul, ← Complex.exp_conj, h1, map_mul, map_div₀, map_mul, Complex.conj_I, map_ofNat]
    congr 1
    cases b
    · change conj (-1) * (-Complex.I * conj v / 2) = 1 * (Complex.I * conj v / 2)
      rw [map_neg, map_one]; ring
    · change conj 1 * (-Complex.I * conj v / 2) = -1 * (Complex.I * conj v / 2)
      rw [map_one]; ring

/-- The zeros of Q are countable. -/
theorem Qcirc_zeros {n : ℕ} (r : Fin n → ℂ ⊕ Bool) : {v | Qcirc r v = 0}.Countable := by
  refine (countable_range fun p : Fin n × ℤ => Sum.elim id (fun _ => 0) (r p.1) + 2 * (p.2 * π)).mono fun v hv => ?_
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 (show ∏ i, facC v (r i) = 0 from hv)
  rcases hri : r i with b | b
  · rw [hri] at hi
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 (show Complex.sin ((v - b)/2) = 0 from hi)
    refine ⟨(i, k), ?_⟩
    change Sum.elim id (fun _ => 0) (r i) + 2 * (k * π) = v
    rw [hri, Sum.elim_inl, id, ← hk]; ring
  · rw [hri] at hi
    exact absurd hi (Complex.exp_ne_zero _)

/-! ### Δ ≥ 1 -/

theorem sym_line : RealSym id (fun _ => 1) (((0:ℝ):ℂ) * Complex.I) 1 := by
  constructor <;> intros <;> simp

theorem sym_circ : RealSym Complex.sin Complex.cos (((0:ℝ):ℂ) * Complex.I) 1 where
  sc v := (Complex.sin_conj v).symm
  cc v := (Complex.cos_conj v).symm
  so := Complex.sin_neg
  ce := Complex.cos_neg
  st v := by simp
  ct v := by simp
  ee := one_mul 1

/-- The case Δ = 1: η = i, φ_D = 0, excluded line x = 0. -/
theorem geo_line {n : ℕ} {r : Fin n → OnePoint ℂ}
    (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, r (σ i) = OnePoint.map (starRingEnd ℂ) (r i)) :
    MidGeo id (fun _ => 1) 1 0 1 {0} (Qline r) where
  sym := sym_line
  cs := continuous_id
  cc := continuous_const
  reg w hw := by rw [Complex.ofReal_one, one_mul]; exact reg_line hw
  closed := isClosed_singleton
  count := countable_singleton 0
  refl := ⟨1, one_ne_zero, fun v => by rw [Qline_conj hr, Complex.ofReal_zero, zero_mul, mul_zero, add_zero, one_mul]⟩
  zeros := Qline_zeros r

/-- The case Δ > 1: η = it, φ_D = 0, excluded lines x ∈ πℤ. -/
theorem geo_circ (t : ℝ) {n : ℕ} {r : Fin n → ℂ ⊕ Bool}
    (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, cyl (r (σ i)) = conjCyl (cyl (r i))) :
    MidGeo Complex.sin Complex.cos t 0 1 {x | Real.sin x = 0} (Qcirc r) where
  sym := sym_circ
  cs := Complex.continuous_sin
  cc := Complex.continuous_cos
  reg w hw := reg_circ hw
  closed := isClosed_eq Real.continuous_sin continuous_const
  count := (countable_range fun k : ℤ => (k:ℝ) * π).mono fun x hx => Real.sin_eq_zero_iff.1 hx
  refl := by
    obtain ⟨θ, hθ, h⟩ := Qcirc_conj hr
    exact ⟨θ, left_ne_zero_of_mul_eq_one hθ, fun v => by rw [h, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]⟩
  zeros := Qcirc_zeros r

section Isotropic
variable {n : ℕ} {r : Fin n → OnePoint ℂ}
  (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, r (σ i) = OnePoint.map (starRingEnd ℂ) (r i)) (e : Ends) (he : UnitTwist e) (L D : ℕ)
include hr he

/-- **The identity on the midline before (3.15), Δ = 1, for the sums (2.8).**  If the roots are invariant under complex
conjugation with multiplicity, and |𝔱| = 1 for periodic ends, then |F_{0D}(w)| = |F_{1,D+1}(w)| at w = x - Dη, η = i, for every
real x ≠ 0. -/
theorem norm_fused_mid_isotropic {w : ℂ} (hm : w.im = -(D:ℝ)) (h0 : w.re ≠ 0) :
    ‖fused (e.h id (fun _ => 1) Complex.I L) (Qline r) 1 0 D w‖ =
      ‖fused (e.h id (fun _ => 1) Complex.I L) (Qline r) 1 1 (D+1) w‖ := by
  have h := (geo_line hr).norm_fused_mid e he L D (w := w) (by rw [hm]; ring) h0
  rwa [Complex.ofReal_one, one_mul] at h

/-- **The identity on the midline before (3.15), Δ = 1.**  Let F_{0D} and F_{1,D+1} be continuous on an open set U and equal to
the sums (2.8) wherever the Baxter polynomials at the vertices do not vanish.  Under the hypotheses of
`norm_fused_mid_isotropic`, |F_{0D}(w)| = |F_{1,D+1}(w)| at every point w = x - Dη of U. -/
theorem norm_mid_isotropic {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : ContExt (e.h id (fun _ => 1) Complex.I L) (Qline r) 1 (arcsAB D) U F) {w : ℂ} (hw : w ∈ U) (hm : w.im = -(D:ℝ)) :
    ‖F 0 D w‖ = ‖F 1 (D+1) w‖ :=
  (geo_line hr).norm_mid e he L D hU (by rwa [Complex.ofReal_one, one_mul]) hw (by rw [hm]; ring)

/-- The identity at two points w = x + iy - Dη and w' = x - iy - Dη, x ≠ 0, Δ = 1, for the sums (2.8):
|F_{0D}(w)| = |κ_D(w')||F_{1,D+1}(w')|, where κ_D = 𝔱^D for periodic ends and κ_D(w') = Π_{l=0}^D B(-u_l)/B(u_l), u_l = w'/2 + lη,
for open ends. -/
theorem norm_fused_refl_isotropic {w w' : ℂ} (h1 : w'.re = w.re) (h2 : w.im + w'.im = -(2*D:ℝ)) (h0 : w.re ≠ 0) :
    ‖fused (e.h id (fun _ => 1) Complex.I L) (Qline r) 1 0 D w‖ =
      ‖mirror id (fun _ => 1) Complex.I e D w'‖ * ‖fused (e.h id (fun _ => 1) Complex.I L) (Qline r) 1 1 (D+1) w'‖ := by
  have h := (geo_line hr).norm_fused_refl e he L D h1 (by rw [h2]; ring) h0
  rwa [Complex.ofReal_one, one_mul] at h

/-- The statement of `norm_fused_refl_isotropic` for functions F_{0D}, F_{1,D+1} as in `norm_mid_isotropic`. -/
theorem norm_refl_isotropic {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : ContExt (e.h id (fun _ => 1) Complex.I L) (Qline r) 1 (arcsAB D) U F) {w w' : ℂ} (hw : w ∈ U) (hw' : w' ∈ U)
    (h1 : w'.re = w.re) (h2 : w.im + w'.im = -(2*D:ℝ)) (h0 : w.re ≠ 0) :
    ‖F 0 D w‖ = ‖mirror id (fun _ => 1) Complex.I e D w'‖ * ‖F 1 (D+1) w'‖ := by
  have h := (geo_line hr).norm_refl e he L D hU (by rwa [Complex.ofReal_one, one_mul]) hw hw' h1 (by rw [h2]; ring) h0
  rwa [Complex.ofReal_one, one_mul] at h

end Isotropic

section EasyAxis
variable (t : ℝ) {n : ℕ} {r : Fin n → ℂ ⊕ Bool}
  (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, cyl (r (σ i)) = conjCyl (cyl (r i))) (e : Ends) (he : UnitTwist e) (L D : ℕ)
include hr he

/-- **The identity on the midline before (3.15), Δ > 1, for the sums (2.8).**  Let η = it with t real, in the paper t = arcosh Δ.
If the roots are invariant under complex conjugation with multiplicity, and |𝔱| = 1 for periodic ends, then
|F_{0D}(w)| = |F_{1,D+1}(w)| at w = x - Dη for every real x with x ∉ πℤ. -/
theorem norm_fused_mid_easyAxis {w : ℂ} (hm : w.im = -(D*t)) (h0 : Real.sin w.re ≠ 0) :
    ‖fused (e.h Complex.sin Complex.cos (t * Complex.I) L) (Qcirc r) t 0 D w‖ =
      ‖fused (e.h Complex.sin Complex.cos (t * Complex.I) L) (Qcirc r) t 1 (D+1) w‖ :=
  (geo_circ t hr).norm_fused_mid e he L D (by rw [hm]; ring) h0

/-- **The identity on the midline before (3.15), Δ > 1.**  Let F_{0D} and F_{1,D+1} be continuous on an open set U and equal to
the sums (2.8) wherever the Baxter polynomials at the vertices do not vanish.  Under the hypotheses of
`norm_fused_mid_easyAxis`, |F_{0D}(w)| = |F_{1,D+1}(w)| at every point w = x - Dη of U. -/
theorem norm_mid_easyAxis {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : ContExt (e.h Complex.sin Complex.cos (t * Complex.I) L) (Qcirc r) t (arcsAB D) U F) {w : ℂ} (hw : w ∈ U)
    (hm : w.im = -(D*t)) : ‖F 0 D w‖ = ‖F 1 (D+1) w‖ :=
  (geo_circ t hr).norm_mid e he L D hU hF hw (by rw [hm]; ring)

/-- The identity at two points w = x + iy - Dη and w' = x - iy - Dη, x ∉ πℤ, Δ > 1, for the sums (2.8):
|F_{0D}(w)| = |κ_D(w')||F_{1,D+1}(w')| with the factor κ_D of `norm_fused_refl_isotropic`. -/
theorem norm_fused_refl_easyAxis {w w' : ℂ} (h1 : w'.re = w.re) (h2 : w.im + w'.im = -(2*D*t)) (h0 : Real.sin w.re ≠ 0) :
    ‖fused (e.h Complex.sin Complex.cos (t * Complex.I) L) (Qcirc r) t 0 D w‖ =
      ‖mirror Complex.sin Complex.cos (t * Complex.I) e D w'‖ *
        ‖fused (e.h Complex.sin Complex.cos (t * Complex.I) L) (Qcirc r) t 1 (D+1) w'‖ :=
  (geo_circ t hr).norm_fused_refl e he L D h1 (by rw [h2]; ring) h0

/-- The statement of `norm_fused_refl_easyAxis` for functions F_{0D}, F_{1,D+1} as in `norm_mid_easyAxis`. -/
theorem norm_refl_easyAxis {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : ContExt (e.h Complex.sin Complex.cos (t * Complex.I) L) (Qcirc r) t (arcsAB D) U F) {w w' : ℂ} (hw : w ∈ U)
    (hw' : w' ∈ U) (h1 : w'.re = w.re) (h2 : w.im + w'.im = -(2*D*t)) (h0 : Real.sin w.re ≠ 0) :
    ‖F 0 D w‖ = ‖mirror Complex.sin Complex.cos (t * Complex.I) e D w'‖ * ‖F 1 (D+1) w'‖ :=
  (geo_circ t hr).norm_refl e he L D hU hF hw hw' h1 (by rw [h2]; ring) h0

end EasyAxis

#print axioms norm_fused_mid_isotropic
#print axioms norm_mid_isotropic
#print axioms norm_fused_refl_isotropic
#print axioms norm_refl_isotropic
#print axioms norm_fused_mid_easyAxis
#print axioms norm_mid_easyAxis
#print axioms norm_fused_refl_easyAxis
#print axioms norm_refl_easyAxis
#print axioms MidGeo.norm_fused_refl_even

end XXZ.AnnalsGibbs.TBA.Inv
end
