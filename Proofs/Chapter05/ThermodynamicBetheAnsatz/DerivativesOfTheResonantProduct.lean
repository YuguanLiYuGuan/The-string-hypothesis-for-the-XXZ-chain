import AnnalsGibbs.ClaudeTBARes
import AnnalsGibbs.ClaudeTBAPsiD
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
The edge factors (2.7) at α = p/s and their variation in the anisotropy (11_resonance.tex:14-33, 198-212).

`hK e s η₀ L l κ v` is h_{l,κ}(v) of (2.7) at the anisotropy η(κ) = η₀ + κ/(2s), sη₀ = πip, for the ends `e` (a twist 𝔱, or open
ends with the fields g_±, both fixed while κ varies).

* `hK_mult`: h_s = m h_0, where m = `mult` is the multiplier (2.4).
* `lam_eq`: λ_∂ of (5.14) does not depend on the length; it is zero for twists, and for open ends it is the derivative of
  r_{s,κ}(w-κ) at κ = 0.  In particular λ_∂ = O(1).
* `Jh_eq`: J_h = h'/h = rL φ'/φ + O(1), φ(w) = sinh(w/2).
* `period_prod`: (5.22).
* `mult_eq_one_iff`: if m(w) = 1 at one point with Re w ≠ 0, then m ≡ 1 (resonance).  `mult_free`: m = 1 for free ends.
* `mult_per_deriv`, `mult_op_deriv`: at a resonant value the derivative of m in 𝔱 or in g_- is not zero.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Res
open Seg Lim Har

variable {s : ℕ} {η₀ w : ℂ} {gm gp : ℝ}

/-- The edge factor h_{l,κ}(v) of (2.7) at the anisotropy η(κ) = η₀ + κ/(2s), with fixed boundary parameters. -/
def hK (e : Ends) (s : ℕ) (η₀ : ℂ) (L l : ℕ) (κ v : ℂ) : ℂ := e.h Complex.sinh Complex.cosh (etaK s η₀ κ) L l v

/-! ### The edge factors are holomorphic in both variables -/

section An
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x₀ : X}

theorem sinh_an {f : X → ℂ} (hf : AnalyticAt ℂ f x₀) : AnalyticAt ℂ (fun x => Complex.sinh (f x)) x₀ :=
  AnalyticAt.comp (g := Complex.sinh) (f := f) Complex.analyticAt_sinh hf

theorem cosh_an {f : X → ℂ} (hf : AnalyticAt ℂ f x₀) : AnalyticAt ℂ (fun x => Complex.cosh (f x)) x₀ :=
  AnalyticAt.comp (g := Complex.cosh) (f := f) Complex.analyticAt_cosh hf

theorem etaK_an {f : X → ℂ} (hf : AnalyticAt ℂ f x₀) : AnalyticAt ℂ (fun x => etaK s η₀ (f x)) x₀ := by
  unfold etaK; exact analyticAt_const.add hf.div_const

theorem BEnd_an {η u : X → ℂ} (hη : AnalyticAt ℂ η x₀) (h0 : Complex.sinh (η x₀) ≠ 0) (hu : AnalyticAt ℂ u x₀) :
    AnalyticAt ℂ (fun x => BEnd Complex.sinh Complex.cosh (η x) gm gp (u x)) x₀ := by
  unfold BEnd bEnd
  exact ((cosh_an hu).sub ((analyticAt_const.mul (sinh_an hu)).div (sinh_an hη) h0)).mul
    ((cosh_an hu).sub ((analyticAt_const.mul (sinh_an hu)).div (sinh_an hη) h0))

end An

/-- The points where the edge factors are regular: η₀ is imaginary, sinh η₀ ≠ 0 and Re w ≠ 0. -/
structure Reg (η₀ w : ℂ) : Prop where
  im : ∃ t : ℝ, η₀ = t * Complex.I
  ne : Complex.sinh η₀ ≠ 0
  re : w.re ≠ 0

theorem Reg.edge (h : Reg η₀ w) : EdgeReg Complex.sinh Complex.cosh η₀ w := by
  obtain ⟨t, rfl⟩ := h.im
  exact reg_plane h.re

theorem Reg.sinh_re (h : Reg η₀ w) : (Complex.sinh η₀).re = 0 := by
  obtain ⟨t, rfl⟩ := h.im
  rw [Complex.sinh_mul_I, Complex.mul_I_re, ← Complex.ofReal_sin, Complex.ofReal_im, neg_zero]

theorem Reg.B_ne (h : Reg η₀ w) (gm gp : ℝ) (l : ℕ) : BEnd Complex.sinh Complex.cosh η₀ gm gp (w/2 + l*η₀) ≠ 0 :=
  mul_ne_zero (bEnd_ne h.sinh_re _ (h.edge l).1) (bEnd_ne h.sinh_re _ (h.edge l).1)

theorem Reg.B_neg_ne (h : Reg η₀ w) (gm gp : ℝ) (l : ℕ) : BEnd Complex.sinh Complex.cosh η₀ gm gp (-(w/2 + l*η₀)) ≠ 0 :=
  mul_ne_zero (bEnd_ne h.sinh_re _ (h.edge l).2.1) (bEnd_ne h.sinh_re _ (h.edge l).2.1)

theorem Reg.s_ne (h : Reg η₀ w) (l : ℕ) : Complex.sinh (w/2 + l*η₀) ≠ 0 := h.edge.s_ne l

/-- r_l at the anisotropy η(κ) along a holomorphic change of the argument. -/
theorem rEnd_an (h : Reg η₀ w) {x₀ : ℂ × ℂ} {k u : ℂ × ℂ → ℂ} (hk : AnalyticAt ℂ k x₀) (k0 : k x₀ = 0) (hu : AnalyticAt ℂ u x₀)
    (u0 : u x₀ = w) (l : ℕ) :
    AnalyticAt ℂ (fun x => rEnd Complex.sinh Complex.cosh (etaK s η₀ (k x)) gm gp l (u x)) x₀ := by
  have e0 : etaK s η₀ (k x₀) = η₀ := by rw [k0, etaK_zero]
  have h0 : Complex.sinh (etaK s η₀ (k x₀)) ≠ 0 := by rw [e0]; exact h.ne
  unfold rEnd
  refine Finset.analyticAt_fun_prod _ fun j _ => ?_
  have hv : AnalyticAt ℂ (fun x => u x / 2 + j * etaK s η₀ (k x)) x₀ := hu.div_const.add (analyticAt_const.mul (etaK_an hk))
  refine (BEnd_an (etaK_an hk) h0 hv).div (BEnd_an (etaK_an hk) h0 hv.neg) ?_
  rw [e0, u0]; exact h.B_neg_ne gm gp j

theorem hK_an (e : Ends) (h : Reg η₀ w) (L l : ℕ) : AnalyticAt ℂ (fun x : ℂ × ℂ => hK e s η₀ L l x.1 x.2) (0, w) := by
  have h1 : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1) (0, w) := analyticAt_fst
  have h2 : AnalyticAt ℂ (fun x : ℂ × ℂ => x.2) (0, w) := analyticAt_snd
  have hv : AnalyticAt ℂ (fun x : ℂ × ℂ => x.2 / 2 + l * etaK s η₀ x.1) (0, w) :=
    h2.div_const.add (analyticAt_const.mul (etaK_an h1))
  cases e with
  | per tw htw =>
    change AnalyticAt ℂ (fun x : ℂ × ℂ => (tw ^ l)⁻¹ * Complex.sinh (x.2/2 + l*etaK s η₀ x.1) ^ L) (0, w)
    exact analyticAt_const.mul ((sinh_an hv).pow L)
  | op gm gp =>
    change AnalyticAt ℂ (fun x : ℂ × ℂ => rEnd Complex.sinh Complex.cosh (etaK s η₀ x.1) gm gp l x.2 *
      (Complex.sinh (2*(x.2/2 + l*etaK s η₀ x.1)) * Complex.sinh (x.2/2 + l*etaK s η₀ x.1) ^ (2*L)) /
        BEnd Complex.sinh Complex.cosh (etaK s η₀ x.1) gm gp (-(x.2/2 + l*etaK s η₀ x.1))) (0, w)
    have h0 : Complex.sinh (etaK s η₀ ((0:ℂ), w).1) ≠ 0 := by
      change Complex.sinh (etaK s η₀ 0) ≠ 0
      rw [etaK_zero]; exact h.ne
    refine ((rEnd_an h h1 rfl h2 rfl l).mul ((sinh_an (analyticAt_const.mul hv)).mul ((sinh_an hv).pow (2*L)))).div
      (BEnd_an (etaK_an h1) h0 hv.neg) ?_
    simp only [etaK_zero]
    exact h.B_neg_ne gm gp l

theorem hK_ne (e : Ends) (h : Reg η₀ w) (L l : ℕ) : hK e s η₀ L l 0 w ≠ 0 := by
  unfold hK
  rw [etaK_zero, e.h_eq]
  exact mul_ne_zero ((c₀_good e Complex.differentiable_sinh Complex.differentiable_cosh h.sinh_re (U := {w})
    (fun v hv => by rw [mem_singleton_iff.1 hv]; exact h.edge) l).1 w rfl) (pow_ne_zero _ (h.s_ne l))

/-! ### The multiplier (2.4) and λ_∂ -/

theorem negOne_cast (p : ℤ) : (((p.negOnePow : ℤˣ) : ℤ) : ℂ) = (-1)^p := by
  rcases Int.even_or_odd p with h | h
  · rw [Int.negOnePow_even _ h, h.neg_one_zpow]; simp
  · rw [Int.negOnePow_odd _ h, h.neg_one_zpow]; simp

theorem sinh_int (v : ℂ) (p : ℤ) : Complex.sinh (v + p * (π * Complex.I)) = (-1)^p * Complex.sinh v := by
  rw [Complex.sinh_antiperiodic.add_int_mul_eq (x := v) p, negOne_cast]

theorem cosh_int (v : ℂ) (p : ℤ) : Complex.cosh (v + p * (π * Complex.I)) = (-1)^p * Complex.cosh v := by
  rw [Complex.cosh_antiperiodic.add_int_mul_eq (x := v) p, negOne_cast]

theorem neg_one_zpow_sq (p : ℤ) : ((-1:ℂ)^p) * (-1)^p = 1 := by rw [← mul_zpow]; norm_num

theorem BEnd_int (η v : ℂ) (gm gp : ℝ) (p : ℤ) :
    BEnd Complex.sinh Complex.cosh η gm gp (v + p * (π * Complex.I)) = BEnd Complex.sinh Complex.cosh η gm gp v := by
  unfold BEnd bEnd
  rw [sinh_int, cosh_int]
  linear_combination ((Complex.cosh v - 2 * gm * Complex.sinh v / Complex.sinh η) *
    (Complex.cosh v - 2 * gp * Complex.sinh v / Complex.sinh η)) * neg_one_zpow_sq p

/-- **(2.4).**  The multiplier m = h_s/h_0 at η₀ = πip/s: 𝔱^{-s}(-1)^{pL} for twists, and Π_{j<s} B(u_j)/B(-u_j), u_j = w/2 + jη₀,
for open ends. -/
def mult (e : Ends) (s : ℕ) (p : ℤ) (η₀ : ℂ) (L : ℕ) (w : ℂ) : ℂ :=
  match e with
  | .per tw _ => (tw^s)⁻¹ * ((-1)^p)^L
  | .op gm gp => rEnd Complex.sinh Complex.cosh η₀ gm gp s w

theorem etaK_half (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (κ v : ℂ) :
    (v - κ)/2 + s * etaK s η₀ κ = v/2 + p * (π * Complex.I) := by
  linear_combination (1/2) * etaK_mul (η₀ := η₀) hs κ + hp

/-- The quotient h_{s,κ}(w-κ)/h_{0,κ}(w).  The powers of the length cancel, since (w-κ)/2 + sη(κ) = w/2 + πip. -/
theorem quot_eq (e : Ends) (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (h : Reg η₀ w) (L : ℕ) :
    ∀ᶠ κ in 𝓝 (0:ℂ), hK e s η₀ L s κ (w-κ) / hK e s η₀ L 0 κ w =
      match e with
      | .per tw _ => (tw^s)⁻¹ * ((-1)^p)^L
      | .op gm gp => rEnd Complex.sinh Complex.cosh (etaK s η₀ κ) gm gp s (w-κ) := by
  have h1 : Complex.sinh (w/2) ≠ 0 := by simpa using h.s_ne 0
  have e2 := neg_one_zpow_sq p
  have hσ : ((-1:ℂ)^p) ≠ 0 := left_ne_zero_of_mul_eq_one e2
  cases e with
  | per tw htw =>
    refine Eventually.of_forall fun κ => ?_
    change (tw ^ s)⁻¹ * Complex.sinh ((w-κ)/2 + s*etaK s η₀ κ) ^ L /
      ((tw ^ 0)⁻¹ * Complex.sinh (w/2 + ((0:ℕ):ℂ)*etaK s η₀ κ) ^ L) = _
    rw [etaK_half hs hp, sinh_int, Nat.cast_zero, zero_mul, add_zero, pow_zero, inv_one, one_mul, mul_pow, ← mul_assoc,
      mul_div_cancel_right₀ _ (pow_ne_zero _ h1)]
  | op gm gp =>
    have b1 : ∀ᶠ κ in 𝓝 (0:ℂ), BEnd Complex.sinh Complex.cosh (etaK s η₀ κ) gm gp (-(w/2)) ≠ 0 := by
      have h2 : AnalyticAt ℂ (fun κ : ℂ => BEnd Complex.sinh Complex.cosh (etaK s η₀ κ) gm gp (-(w/2))) 0 :=
        BEnd_an (etaK_an (f := fun κ : ℂ => κ) analyticAt_id) (by rw [etaK_zero]; exact h.ne) analyticAt_const
      refine h2.continuousAt.eventually_ne ?_
      rw [etaK_zero]; simpa using h.B_neg_ne gm gp 0
    have h3 : Complex.sinh w ≠ 0 := by
      have h4 := (h.edge 0).2.2
      rwa [show 2 * (w/2 + ((0:ℕ):ℂ)*η₀) = w by push_cast; ring] at h4
    filter_upwards [b1] with κ hκ
    change rEnd Complex.sinh Complex.cosh (etaK s η₀ κ) gm gp s (w-κ) *
        (Complex.sinh (2*((w-κ)/2 + s*etaK s η₀ κ)) * Complex.sinh ((w-κ)/2 + s*etaK s η₀ κ) ^ (2*L)) /
          BEnd Complex.sinh Complex.cosh (etaK s η₀ κ) gm gp (-((w-κ)/2 + s*etaK s η₀ κ)) /
      (rEnd Complex.sinh Complex.cosh (etaK s η₀ κ) gm gp 0 w *
        (Complex.sinh (2*(w/2 + ((0:ℕ):ℂ)*etaK s η₀ κ)) * Complex.sinh (w/2 + ((0:ℕ):ℂ)*etaK s η₀ κ) ^ (2*L)) /
          BEnd Complex.sinh Complex.cosh (etaK s η₀ κ) gm gp (-(w/2 + ((0:ℕ):ℂ)*etaK s η₀ κ))) = _
    have e3 : Complex.sinh (2*(w/2 + p * (π * Complex.I))) = Complex.sinh w := by
      rw [show 2*(w/2 + p * (π * Complex.I)) = w + p * (π * Complex.I) + p * (π * Complex.I) by ring, sinh_int, sinh_int,
        ← mul_assoc, e2, one_mul]
    have e4 : BEnd Complex.sinh Complex.cosh (etaK s η₀ κ) gm gp (-(w/2 + p * (π * Complex.I))) =
        BEnd Complex.sinh Complex.cosh (etaK s η₀ κ) gm gp (-(w/2)) := by
      rw [← BEnd_int _ (-(w/2)) gm gp (-p)]; congr 1; push_cast; ring
    have e5 : (((-1:ℂ)^p) * Complex.sinh (w/2)) ^ (2*L) = Complex.sinh (w/2) ^ (2*L) := by
      rw [pow_mul, mul_pow, sq ((-1:ℂ)^p), e2, one_mul, ← pow_mul]
    rw [etaK_half hs hp, e3, e4, sinh_int, e5, rEnd_zero, Nat.cast_zero, zero_mul, add_zero, show 2 * (w/2) = w by ring]
    field_simp

/-- (2.4) as the quotient of the edge factors: h_s(w) = m h_0(w). -/
theorem hK_mult (e : Ends) (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (h : Reg η₀ w) (L : ℕ) :
    hK e s η₀ L s 0 w = mult e s p η₀ L w * hK e s η₀ L 0 0 w := by
  have h1 := (quot_eq e hs hp h L).self_of_nhds
  rw [sub_zero, div_eq_iff (hK_ne e h L 0)] at h1
  rw [h1]
  cases e with
  | per tw htw => rfl
  | op gm gp => simp only [etaK_zero]; rfl

/-- The function λ_∂: zero for twists; for open ends it does not depend on the length. -/
def lamB (e : Ends) (s : ℕ) (η₀ w : ℂ) : ℂ :=
  match e with
  | .per _ _ => 0
  | .op gm gp => deriv (fun κ => rEnd Complex.sinh Complex.cosh (etaK s η₀ κ) gm gp s (w-κ)) 0

/-- λ_∂ does not depend on the length, in particular λ_∂ = O(1) (11_resonance.tex:33). -/
theorem lam_eq (e : Ends) (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (h : Reg η₀ w) (L : ℕ) :
    lamE s (hK e s η₀ L) w = lamB e s η₀ w := by
  have h1 := Filter.EventuallyEq.deriv_eq (quot_eq e hs hp h L)
  unfold lamE
  rw [h1]
  cases e with
  | per tw htw => exact deriv_const _ _
  | op gm gp => rfl

theorem mult_ne (e : Ends) (p : ℤ) (h : Reg η₀ w) (L : ℕ) : mult e s p η₀ L w ≠ 0 := by
  cases e with
  | per tw htw =>
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ htw)) (pow_ne_zero _ (left_ne_zero_of_mul_eq_one (neg_one_zpow_sq p)))
  | op gm gp =>
    change rEnd Complex.sinh Complex.cosh η₀ gm gp s w ≠ 0
    unfold rEnd
    exact Finset.prod_ne_zero_iff.2 fun l _ => div_ne_zero (h.B_ne gm gp l) (h.B_neg_ne gm gp l)

theorem mult_an (e : Ends) (p : ℤ) (h : Reg η₀ w) (L : ℕ) : AnalyticAt ℂ (mult e s p η₀ L) w := by
  cases e with
  | per tw htw => exact analyticAt_const
  | op gm gp =>
    have h1 := rEnd_an (s := s) (gm := gm) (gp := gp) h (x₀ := ((0:ℂ), w)) (k := fun _ => 0) analyticAt_const rfl
      analyticAt_snd rfl s
    have h2 := AnalyticAt.comp (g := fun x : ℂ × ℂ => rEnd Complex.sinh Complex.cosh (etaK s η₀ 0) gm gp s x.2)
      (f := fun v : ℂ => ((0:ℂ), v)) h1 (analyticAt_const.prod analyticAt_id)
    rw [etaK_zero] at h2
    exact h2

/-- λ_∂ is continuous in w off the line Re w = 0. -/
theorem lamB_cont (e : Ends) (h : Reg η₀ w) : ContinuousAt (lamB e s η₀) w := by
  cases e with
  | per tw htw => exact continuousAt_const
  | op gm gp =>
    let R : ℂ × ℂ → ℂ := fun x => rEnd Complex.sinh Complex.cosh (etaK s η₀ x.1) gm gp s (x.2 - x.1)
    have h1 : AnalyticAt ℂ R (0, w) := rEnd_an h analyticAt_fst rfl (analyticAt_snd.sub analyticAt_fst) (by simp) s
    have h2 : ∀ᶠ v in 𝓝 w, lamB (.op gm gp) s η₀ v = fderiv ℂ R (0, v) (1, 0) := by
      have t : Tendsto (fun v : ℂ => ((0:ℂ), v)) (𝓝 w) (𝓝 (0, w)) := (by fun_prop : Continuous fun v : ℂ => ((0:ℂ), v)).tendsto w
      filter_upwards [t.eventually h1.eventually_analyticAt] with v hv
      exact (HasFDerivAt.comp_hasDerivAt_of_eq (f := fun κ : ℂ => (κ, v)) (0:ℂ) hv.differentiableAt.hasFDerivAt
        ((hasDerivAt_id (0:ℂ)).prodMk (hasDerivAt_const (0:ℂ) v)) rfl).deriv
    refine ContinuousAt.congr ?_ (h2.mono fun v hv => hv.symm)
    have c1 : ContinuousAt (fun v : ℂ => fderiv ℂ R (0, v)) w :=
      ContinuousAt.comp (g := fderiv ℂ R) (f := fun v : ℂ => ((0:ℂ), v)) h1.fderiv.continuousAt
        (by fun_prop : Continuous fun v : ℂ => ((0:ℂ), v)).continuousAt
    exact c1.clm_apply continuousAt_const

/-! ### J_h -/

/-- j = φ'/φ with φ(w) = sinh(w/2). -/
def jW (w : ℂ) : ℂ := Complex.cosh (w/2) / (2 * Complex.sinh (w/2))

/-- J_h = h'/h is the sum of rL·j and of a function that does not depend on the length. -/
theorem Jh_eq (e : Ends) (h : Reg η₀ w) (L : ℕ) : logDeriv (hK e s η₀ L 0 0) w =
    logDeriv (e.c₀ Complex.sinh Complex.cosh η₀ 0) w + ((e.r * L : ℕ) : ℂ) * jW w := by
  have h1 : Complex.sinh (w/2) ≠ 0 := by simpa using h.s_ne 0
  obtain ⟨g1, g2⟩ := c₀_good e Complex.differentiable_sinh Complex.differentiable_cosh h.sinh_re (U := {v | v.re ≠ 0})
    (fun v hv => (Reg.mk h.im h.ne hv).edge) 0
  have hU : IsOpen {v : ℂ | v.re ≠ 0} := isOpen_ne.preimage Complex.continuous_re
  have e1 : hK e s η₀ L 0 0 = fun v => e.c₀ Complex.sinh Complex.cosh η₀ 0 v * Complex.sinh (v/2) ^ (e.r * L) := by
    funext v
    unfold hK; rw [etaK_zero, e.h_eq]; simp
  have d1 : HasDerivAt (fun v : ℂ => Complex.sinh (v/2)) (Complex.cosh (w/2) * (1/2)) w :=
    ((hasDerivAt_id w).div_const 2).csinh
  have d2 : DifferentiableAt ℂ (fun v : ℂ => Complex.sinh (v/2) ^ (e.r * L)) w := d1.differentiableAt.fun_pow _
  rw [e1, logDeriv_fun_mul (g := fun v : ℂ => Complex.sinh (v/2) ^ (e.r * L)) w (g1 w h.re) (pow_ne_zero _ h1)
      (g2.differentiableAt (hU.mem_nhds h.re)) d2,
    logDeriv_fun_pow d1.differentiableAt, logDeriv_apply (fun v : ℂ => Complex.sinh (v/2)), d1.deriv]
  unfold jW
  congr 2
  field_simp

theorem c₀_log_cont (e : Ends) (h : Reg η₀ w) : ContinuousAt (logDeriv (e.c₀ Complex.sinh Complex.cosh η₀ 0)) w := by
  obtain ⟨g1, g2⟩ := c₀_good e Complex.differentiable_sinh Complex.differentiable_cosh h.sinh_re (U := {v | v.re ≠ 0})
    (fun v hv => (Reg.mk h.im h.ne hv).edge) 0
  have hU : IsOpen {v : ℂ | v.re ≠ 0} := isOpen_ne.preimage Complex.continuous_re
  exact ((g2.deriv hU).continuousOn.continuousAt (hU.mem_nhds h.re)).div (g2.continuousOn.continuousAt (hU.mem_nhds h.re))
    (g1 w h.re)

theorem jW_cont (h : w.re ≠ 0) : ContinuousAt jW w := by
  have h1 : Complex.sinh (w/2) ≠ 0 := sinh_ne (by simpa using h)
  unfold jW
  exact (by fun_prop : Continuous fun v : ℂ => Complex.cosh (v/2)).continuousAt.div
    (by fun_prop : Continuous fun v : ℂ => 2 * Complex.sinh (v/2)).continuousAt (mul_ne_zero two_ne_zero h1)

/-! ### (5.22) and nonresonance -/

theorem prod_root {ζ : ℂ} (hs : 1 ≤ s) (hζ : IsPrimitiveRoot ζ s) (x y : ℂ) :
    ∏ j ∈ Finset.range s, (x - ζ ^ j * y) = x ^ s - y ^ s := by
  have : NeZero s := ⟨by omega⟩
  rw [hζ.pow_sub_pow_eq_prod_sub_mul x y hs]
  refine Finset.prod_nbij (fun j => ζ ^ j) (fun j _ => ?_) (fun i hi j hj h => ?_) (fun ξ hξ => ?_) fun j _ => rfl
  · rw [Polynomial.mem_nthRootsFinset (by omega), ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · exact hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  · have h1 := (Polynomial.mem_nthRootsFinset (by omega : 0 < s) (1:ℂ)).1 hξ
    obtain ⟨i, hi, h2⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 hi), h2⟩

/-- e^{2η₀} is a primitive s-th root of unity. -/
theorem prim_root (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (hc : IsCoprime p (s:ℤ)) :
    IsPrimitiveRoot (Complex.exp (2*η₀)) s := by
  have hs0 : (s:ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have h1 := (Complex.isPrimitiveRoot_exp s (by omega)).zpow_of_gcd_eq_one p (by rwa [← Int.isCoprime_iff_gcd_eq_one])
  rw [← Complex.exp_int_mul] at h1
  convert h1 using 2
  field_simp
  linear_combination hp

/-- t = -2g/[1], the coefficient of the boundary factor b(v) = cosh v + t sinh v (11_resonance.tex:201). -/
def tB (η₀ : ℂ) (g : ℝ) : ℂ := -2 * g / Complex.sinh η₀

theorem bEnd_exp (g : ℝ) (v : ℂ) : bEnd Complex.sinh Complex.cosh η₀ g v =
    Complex.exp (-v) / 2 * ((1 - tB η₀ g) - Complex.exp (2*v) * (-(1 + tB η₀ g))) := by
  have h1 : Complex.exp (2*v) = Complex.exp v * Complex.exp v := by rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-v) * Complex.exp v = 1 := by rw [← Complex.exp_add]; simp
  unfold bEnd tB Complex.cosh Complex.sinh
  rw [h1]
  linear_combination (-(1/2) * (1 + -2 * g / ((Complex.exp η₀ - Complex.exp (-η₀)) / 2)) * Complex.exp v) * h2

theorem tB_neg (η₀ : ℂ) (g : ℝ) : tB η₀ (-g) = -tB η₀ g := by unfold tB; push_cast; ring

theorem bEnd_neg (η v : ℂ) (g : ℝ) : bEnd Complex.sinh Complex.cosh η g (-v) = bEnd Complex.sinh Complex.cosh η (-g) v := by
  unfold bEnd; rw [Complex.sinh_neg, Complex.cosh_neg]; push_cast; ring

/-- The product over a period of one boundary factor. -/
theorem bEnd_prod (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (hc : IsCoprime p (s:ℤ)) (g : ℝ) (w : ℂ) :
    ∏ j ∈ Finset.range s, bEnd Complex.sinh Complex.cosh η₀ g (w/2 + j*η₀) =
      (∏ j ∈ Finset.range s, Complex.exp (-(w/2 + j*η₀)) / 2) * ((1 - tB η₀ g)^s - (-(1 + tB η₀ g) * Complex.exp w)^s) := by
  rw [← prod_root hs (prim_root hs hp hc), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [bEnd_exp, ← Complex.exp_nat_mul, show 2 * (w/2 + j*η₀) = j * (2*η₀) + w by ring, Complex.exp_add]
  ring

/-- The square of the product of the exponentials: (Π_j e^{-u_j}/2)² = 4^{-s} (-1)^{p(s-1)} e^{-sw}. -/
theorem exp_prod (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (w : ℂ) :
    (∏ j ∈ Finset.range s, Complex.exp (-(w/2 + j*η₀)) / 2) ^ 2 = (1/4)^s * (-1)^(p*((s:ℤ)-1)) * Complex.exp (-(s*w)) := by
  have h1 : ∏ j ∈ Finset.range s, (Complex.exp (-(w/2 + j*η₀)) / 2) =
      Complex.exp (∑ j ∈ Finset.range s, -(w/2 + j*η₀)) * (1/2)^s := by
    rw [Complex.exp_sum, ← Finset.card_range s, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  have h2 : (∑ j ∈ Finset.range s, (j:ℂ)) * 2 = s * (s - 1) := by
    have h3 := Finset.sum_range_id_mul_two s
    have h4 : ((∑ i ∈ Finset.range s, i : ℕ) : ℂ) * 2 = ((s * (s-1) : ℕ) : ℂ) := by exact_mod_cast h3
    rw [Nat.cast_mul, Nat.cast_sub hs, Nat.cast_sum] at h4
    simpa using h4
  have h5 : 2 * ∑ j ∈ Finset.range s, -(w/2 + j*η₀) = -(s*w) + ((-(p * ((s:ℤ)-1)) : ℤ) : ℂ) * (π * Complex.I) := by
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul, nsmul_eq_mul]
    push_cast
    linear_combination (-η₀) * h2 - (s - 1) * hp
  have h6 : ∀ n : ℤ, Complex.exp (n * (π * Complex.I)) = (-1)^n := fun n => by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [h1, mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat, h5, Complex.exp_add, h6, zpow_neg, ← inv_zpow, inv_neg_one, ← pow_mul,
    mul_comm s 2, pow_mul]
  norm_num
  ring

/-- A_± = ¼ Π_ℓ (1 ± t_ℓ), the extreme coefficients of B (11_resonance.tex:201-202). -/
def Apm (η₀ : ℂ) (gm gp : ℝ) : ℂ := (1 + tB η₀ gm) * (1 + tB η₀ gp) / 4

/-- **(5.22).**  Π_j B(u_j) - Π_j B(-u_j) = (-1)^{p(s-1)} (A_+^s - A_-^s)(e^{sw} - e^{-sw}); A_- is A_+ with the signs of the
fields reversed. -/
theorem period_prod (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (hc : IsCoprime p (s:ℤ)) (gm gp : ℝ) (w : ℂ) :
    ∏ j ∈ Finset.range s, BEnd Complex.sinh Complex.cosh η₀ gm gp (w/2 + j*η₀) -
      ∏ j ∈ Finset.range s, BEnd Complex.sinh Complex.cosh η₀ gm gp (-(w/2 + j*η₀)) =
      (-1)^(p*((s:ℤ)-1)) * (Apm η₀ gm gp ^ s - Apm η₀ (-gm) (-gp) ^ s) * (Complex.exp (s*w) - Complex.exp (-(s*w))) := by
  have h1 := exp_prod hs hp w
  have h2 : Complex.exp w ^ s = Complex.exp (s*w) := (Complex.exp_nat_mul w s).symm
  have h3 : Complex.exp (-(s*w)) * Complex.exp (s*w) = 1 := by rw [← Complex.exp_add]; simp
  have h4 : ((-1:ℂ)^s) * (-1)^s = 1 := by rw [← mul_pow]; norm_num
  unfold BEnd Apm
  simp only [bEnd_neg, Finset.prod_mul_distrib, bEnd_prod hs hp hc, tB_neg]
  set E := ∏ j ∈ Finset.range s, Complex.exp (-(w/2 + j*η₀)) / 2
  set X := Complex.exp (s*w)
  have h5 : ∀ t : ℂ, (-(1 + t) * Complex.exp w)^s = (-1)^s * (1+t)^s * X := fun t => by
    rw [mul_pow, h2, neg_pow (1+t)]
  simp only [h5]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg, div_pow, mul_pow]
  set a := (1 - tB η₀ gm)^s
  set a' := (1 + tB η₀ gm)^s
  set b := (1 - tB η₀ gp)^s
  set b' := (1 + tB η₀ gp)^s
  have h6 : (1/4:ℂ)^s = 1/4^s := by rw [one_div_pow]
  rw [h6] at h1
  linear_combination ((a'*b' - a*b) * (X^2 - 1)) * h1 + (E^2 * X^2 * (a'*b' - a*b)) * h4 +
    (1/4^s * (-1)^(p*((s:ℤ)-1)) * (a'*b' - a*b) * X) * h3

/-- t_ℓ is imaginary, hence 1 + t_ℓ ≠ 0. -/
theorem one_add_tB (h : Reg η₀ w) (g : ℝ) : 1 + tB η₀ g ≠ 0 := fun h0 => by
  have h1 : (tB η₀ g).re = 0 := by
    unfold tB
    rw [show (-2 * (g:ℂ)) = ((-2 * g : ℝ) : ℂ) by push_cast; ring, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re,
      h.sinh_re, zero_div, mul_zero]
  have h2 := congrArg Complex.re h0
  rw [Complex.add_re, Complex.one_re, h1, add_zero, Complex.zero_re] at h2
  exact one_ne_zero h2

theorem Apm_ne (h : Reg η₀ w) (gm gp : ℝ) : Apm η₀ gm gp ≠ 0 :=
  div_ne_zero (mul_ne_zero (one_add_tB h gm) (one_add_tB h gp)) (by norm_num)

theorem exp_sub_ne (hs : 1 ≤ s) (hw : w.re ≠ 0) : Complex.exp (s*w) - Complex.exp (-(s*w)) ≠ 0 := fun h0 => by
  have h1 := congrArg norm (sub_eq_zero.1 h0)
  rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp, Complex.neg_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at h1
  have h2 : (s:ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  exact mul_ne_zero h2 hw (by linarith)

/-- m - 1 for open ends, from (5.22). -/
theorem mult_op_sub (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (hc : IsCoprime p (s:ℤ)) (h : Reg η₀ w)
    (gm gp : ℝ) (L : ℕ) : mult (.op gm gp) s p η₀ L w =
      1 + (-1)^(p*((s:ℤ)-1)) * (Apm η₀ gm gp ^ s - Apm η₀ (-gm) (-gp) ^ s) * (Complex.exp (s*w) - Complex.exp (-(s*w))) /
        ∏ j ∈ Finset.range s, BEnd Complex.sinh Complex.cosh η₀ gm gp (-(w/2 + j*η₀)) := by
  have h1 : ∏ j ∈ Finset.range s, BEnd Complex.sinh Complex.cosh η₀ gm gp (-(w/2 + j*η₀)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => h.B_neg_ne gm gp l
  rw [← period_prod hs hp hc]
  change rEnd Complex.sinh Complex.cosh η₀ gm gp s w = _
  unfold rEnd
  rw [Finset.prod_div_distrib, sub_div, div_self h1, add_sub_cancel]

/-- Resonance (2.4), m ≡ 1. -/
def Resonant (e : Ends) (s : ℕ) (p : ℤ) (η₀ : ℂ) (L : ℕ) : Prop := ∀ w : ℂ, w.re ≠ 0 → mult e s p η₀ L w = 1

/-- Open ends are resonant if and only if A_+^s = A_-^s. -/
theorem resonant_op (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (hc : IsCoprime p (s:ℤ)) (h : Reg η₀ w)
    (gm gp : ℝ) (L : ℕ) : mult (.op gm gp) s p η₀ L w = 1 ↔ Apm η₀ gm gp ^ s = Apm η₀ (-gm) (-gp) ^ s := by
  have h1 : ∏ j ∈ Finset.range s, BEnd Complex.sinh Complex.cosh η₀ gm gp (-(w/2 + j*η₀)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => h.B_neg_ne gm gp l
  rw [mult_op_sub hs hp hc h, add_eq_left, div_eq_zero_iff, or_iff_left h1, mul_eq_zero, or_iff_left (exp_sub_ne hs h.re),
    mul_eq_zero, or_iff_right (left_ne_zero_of_mul_eq_one (neg_one_zpow_sq _)), sub_eq_zero]

/-- **Nonresonance gives m ≠ 1 for x ≠ 0** (11_resonance.tex:209): if m(w) = 1 at one point with Re w ≠ 0 then m ≡ 1. -/
theorem mult_eq_one_iff (e : Ends) (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (hc : IsCoprime p (s:ℤ))
    (h : Reg η₀ w) (L : ℕ) : mult e s p η₀ L w = 1 ↔ Resonant e s p η₀ L := by
  refine ⟨fun h1 v hv => ?_, fun h1 => h1 w h.re⟩
  cases e with
  | per tw htw => exact h1
  | op gm gp => exact (resonant_op hs hp hc ⟨h.im, h.ne, hv⟩ gm gp L).2 ((resonant_op hs hp hc h gm gp L).1 h1)

/-- For free ends m = 1. -/
theorem mult_free (h : Reg η₀ w) (p : ℤ) (L : ℕ) : mult (.op 0 0) s p η₀ L w = 1 := by
  change rEnd Complex.sinh Complex.cosh η₀ 0 0 s w = 1
  unfold rEnd
  refine Finset.prod_eq_one fun l _ => ?_
  rw [div_eq_one_iff_eq (h.B_neg_ne 0 0 l)]
  unfold BEnd bEnd
  rw [Complex.cosh_neg]; simp

/-- For twists m'(𝔱) = -sm/𝔱 (11_resonance.tex:212). -/
theorem mult_per_deriv (p : ℤ) (L : ℕ) {tw : ℂ} (htw : tw ≠ 0) :
    HasDerivAt (fun t : ℂ => (t^s)⁻¹ * ((-1:ℂ)^p)^L) (-(s * ((tw^s)⁻¹ * ((-1:ℂ)^p)^L) / tw)) tw := by
  have h1 := ((hasDerivAt_pow s tw).fun_inv (pow_ne_zero s htw)).mul_const (((-1:ℂ)^p)^L)
  refine h1.congr_deriv ?_
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    field_simp
    ring

/-- **At resonance ∂m/∂g_- ≠ 0** (11_resonance.tex:210). -/
theorem mult_op_deriv (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (hc : IsCoprime p (s:ℤ)) (h : Reg η₀ w)
    (L : ℕ) (h1 : mult (.op gm gp) s p η₀ L w = 1) :
    ∃ m' : ℂ, m' ≠ 0 ∧ HasDerivAt (fun g : ℝ => mult (.op g gp) s p η₀ L w) m' gm := by
  have hR := (resonant_op hs hp hc h gm gp L).1 h1
  set σ : ℂ := (-1)^(p*((s:ℤ)-1)) with hσ
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one (neg_one_zpow_sq _)
  have hX := exp_sub_ne hs h.re
  set X := Complex.exp (s*w) - Complex.exp (-(s*w))
  let Dn : ℝ → ℂ := fun g => ∏ j ∈ Finset.range s, BEnd Complex.sinh Complex.cosh η₀ g gp (-(w/2 + j*η₀))
  have hD0 : Dn gm ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => h.B_neg_ne gm gp l
  -- the derivatives in the field
  have t1 : ∀ g : ℝ, HasDerivAt (fun g : ℝ => tB η₀ g) (-2 / Complex.sinh η₀) g := fun g => by
    have := ((Complex.ofRealCLM.hasDerivAt (x := g)).const_mul (-2:ℂ)).div_const (Complex.sinh η₀)
    unfold tB
    exact this.congr_deriv (by simp)
  have a1 : HasDerivAt (fun g : ℝ => Apm η₀ g gp) (-2 / Complex.sinh η₀ * (1 + tB η₀ gp) / 4) gm := by
    unfold Apm
    exact (((t1 gm).const_add 1).mul_const _).div_const 4
  have a2 : HasDerivAt (fun g : ℝ => Apm η₀ (-g) (-gp)) (-(-2 / Complex.sinh η₀) * (1 - tB η₀ gp) / 4) gm := by
    unfold Apm
    simp only [tB_neg, ← sub_eq_add_neg]
    exact (((t1 gm).const_sub 1).mul_const _).div_const 4
  have dD : DifferentiableAt ℝ Dn gm := by
    refine DifferentiableAt.fun_finsetProd fun j _ => ?_
    unfold BEnd bEnd
    have : DifferentiableAt ℝ (fun g : ℝ => (g:ℂ)) gm := Complex.ofRealCLM.differentiableAt
    fun_prop
  have K1 := ((a1.fun_pow s).fun_sub (a2.fun_pow s)).const_mul σ |>.mul_const X
  have K2 := (K1.fun_div dD.hasDerivAt hD0).const_add 1
  have e1 : (fun g : ℝ => mult (.op g gp) s p η₀ L w) =
      fun g => 1 + σ * (Apm η₀ g gp ^ s - Apm η₀ (-g) (-gp) ^ s) * X / Dn g := funext fun g => mult_op_sub hs hp hc h g gp L
  rw [e1]
  refine ⟨_, ?_, K2⟩
  have hR' : Apm η₀ gm gp ^ s - Apm η₀ (-gm) (-gp) ^ s = 0 := sub_eq_zero.2 hR
  have b1 := one_add_tB h gm
  have b2 := one_add_tB h (-gm)
  have b3 := h.ne
  have b4 := Apm_ne h gm gp
  have b5 : (s:ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have c1 : Apm η₀ gm gp ^ k * (1 + tB η₀ gp) / 4 = Apm η₀ gm gp ^ (k+1) / (1 + tB η₀ gm) := by
    rw [eq_div_iff b1, pow_succ]; unfold Apm; ring
  have c2 : Apm η₀ (-gm) (-gp) ^ k * (1 - tB η₀ gp) / 4 = Apm η₀ gm gp ^ (k+1) / (1 + tB η₀ (-gm)) := by
    rw [eq_div_iff b2, hR, pow_succ]; unfold Apm; rw [tB_neg, tB_neg]; ring
  have c3 : (((k+1:ℕ):ℂ) * Apm η₀ gm gp ^ (k+1-1) * (-2 / Complex.sinh η₀ * (1 + tB η₀ gp) / 4) -
      ((k+1:ℕ):ℂ) * Apm η₀ (-gm) (-gp) ^ (k+1-1) * (-(-2 / Complex.sinh η₀) * (1 - tB η₀ gp) / 4)) =
      ((k+1:ℕ):ℂ) * (-2 / Complex.sinh η₀) * Apm η₀ gm gp ^ (k+1) * (1 / (1 + tB η₀ gm) + 1 / (1 + tB η₀ (-gm))) := by
    rw [Nat.add_sub_cancel]
    linear_combination (((k+1:ℕ):ℂ) * (-2 / Complex.sinh η₀)) * (c1 + c2)
  have c4 : 1 / (1 + tB η₀ gm) + 1 / (1 + tB η₀ (-gm)) ≠ 0 := by
    rw [div_add_div _ _ b1 b2]
    refine div_ne_zero ?_ (mul_ne_zero b1 b2)
    rw [tB_neg]
    ring_nf
    norm_num
  refine div_ne_zero ?_ (pow_ne_zero 2 hD0)
  rw [hR', mul_zero, zero_mul, zero_mul, sub_zero, c3]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hσ0 (mul_ne_zero (mul_ne_zero (mul_ne_zero b5 (div_ne_zero (by norm_num) b3))
    (pow_ne_zero _ b4)) c4)) hX) hD0

#print axioms hK_mult
#print axioms lam_eq
#print axioms Jh_eq
#print axioms period_prod
#print axioms mult_eq_one_iff
#print axioms mult_per_deriv
#print axioms mult_op_deriv

end XXZ.AnnalsGibbs.TBA.Res
