import AnnalsGibbs.ClaudeTBARes4
import AnnalsGibbs.ClaudeTBARes6
import AnnalsGibbs.ClaudeTBASplitB

/-!
# The limit (5.23) at a resonant value of the boundary parameter

Let λ be the twist 𝔱 or the field g_- at the left end, and let λ₀ be a value at which the multiplier (2.4) is identically one for
the lengths of one parity.  There 𝐍_* = 0, and (5.23) follows from the first derivative in λ (11_resonance.tex:198-263).

* `lam₀`, `PhysE`, `atE`: the value of λ in given ends, its physical values |𝔱| = 1 or g_- ∈ ℝ, and the ends with another
  value of λ.
* `mult_lam_deriv`: ∂m/∂λ ≠ 0 at a resonant value.
* `mult_rat`: 1 - m is a rational function of λ with a denominator independent of the length.
* `hK_lam`, `psE_lam`: the edge factors (2.7) and p_s converge as λ → λ₀ at a fixed length.
* `OpChain`, `OpChain.eig`: the operators of Section 5.3 on one sector, and (5.16) for 𝐍_*.
* `ResIn`: the inputs at the values λ ≠ λ₀, among them (5.19) in the norm of the state at λ.
* `ResIn.mean`, `ResIn.van`: (5.23) at the resonant value, in the mean with the factor p_s, and in measure.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Res
open Seg Lim Inv Har

/-! ### The boundary parameter λ -/

/-- The value of the boundary parameter λ, the twist 𝔱 or the left field g_- (11_resonance.tex:198-199). -/
def lam₀ : Ends → ℂ
  | .per tw _ => tw
  | .op gm _ => gm

/-- The physical values of λ: |𝔱| = 1, or g_- real. -/
def PhysE : Ends → Set ℂ
  | .per _ _ => {l | ‖l‖ = 1}
  | .op _ _ => {l | l.im = 0}

/-- The ends e with λ as the value of the boundary parameter; g_+ is not changed. -/
def atE : Ends → ℂ → Ends
  | .per tw h, l => if h' : l = 0 then .per tw h else .per l h'
  | .op _ gp, l => .op l.re gp

theorem atE_per {tw : ℂ} (h : tw ≠ 0) {l : ℂ} (hl : l ≠ 0) : atE (.per tw h) l = .per l hl := by
  unfold atE; simp only [hl, dite_false]

theorem atE_lam₀ (e : Ends) : atE e (lam₀ e) = e := by
  cases e with
  | per tw h => exact atE_per h h
  | op gm gp => simp [atE, lam₀]

theorem atE_r (e : Ends) (l : ℂ) : (atE e l).r = e.r := by
  cases e with
  | per tw h =>
    by_cases hl : l = 0
    · subst hl; simp [atE]
    · rw [atE_per h hl]; rfl
  | op gm gp => rfl

theorem Phys_ne {tw : ℂ} {h : tw ≠ 0} {l : ℂ} (hl : l ∈ PhysE (.per tw h)) : l ≠ 0 := fun h0 => by
  have h1 : ‖l‖ = 1 := hl
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

theorem lam₀_mem {e : Ends} (he : UnitTwist e) : lam₀ e ∈ PhysE e := by
  cases e with
  | per tw h => exact he
  | op gm gp => exact Complex.ofReal_im gm

theorem atE_unit {e : Ends} {l : ℂ} (hl : l ∈ PhysE e) : UnitTwist (atE e l) := by
  cases e with
  | per tw h => rw [atE_per h (Phys_ne hl)]; exact hl
  | op gm gp => trivial

/-- The physical values accumulate at λ₀. -/
theorem Phys_acc {e : Ends} (he : UnitTwist e) : NeBot (𝓝[PhysE e \ {lam₀ e}] lam₀ e) := by
  cases e with
  | per tw h =>
    have h1 : Tendsto (fun θ : ℝ => tw * Complex.exp (θ * Complex.I)) (𝓝[>] 0) (𝓝[PhysE (.per tw h) \ {tw}] tw) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 := ((by fun_prop : Continuous fun θ : ℝ => tw * Complex.exp (θ * Complex.I)).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h2
      · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
        refine ⟨?_, fun h2 => ?_⟩
        · change ‖tw * Complex.exp (θ * Complex.I)‖ = 1
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact he
        · have h3 : Complex.exp (θ * Complex.I) = 1 := mul_left_cancel₀ h (by rw [mul_one]; exact h2)
          have h4 := congrArg Complex.im h3
          rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at h4
          exact (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne' h4
    exact h1.neBot
  | op gm gp =>
    have h1 : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] gm) (𝓝[PhysE (.op gm gp) \ {(gm:ℂ)}] gm) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto gm).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact ⟨Complex.ofReal_im x, fun h2 => (ne_of_gt hx) (Complex.ofReal_injective h2)⟩
    exact h1.neBot

/-- A function of a real variable as a function on the real axis in ℂ. -/
theorem deriv_axis {f : ℝ → ℂ} {f' : ℂ} {g : ℝ} (h : HasDerivAt f f' g) :
    HasDerivWithinAt (fun l : ℂ => f l.re) f' {l | l.im = 0} (g:ℂ) := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  rw [hasDerivAt_iff_tendsto_slope] at h
  have h1 : Tendsto Complex.re (𝓝[{l : ℂ | l.im = 0} \ {(g:ℂ)}] (g:ℂ)) (𝓝[≠] g) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_re.tendsto (g:ℂ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with l hl h2
    exact hl.2 (Complex.ext h2 (by rw [Complex.ofReal_im]; exact hl.1))
  refine (h.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  have h2 : l = (l.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hl.1)
  change slope f g l.re = slope (fun l : ℂ => f l.re) (g:ℂ) l
  rw [slope_def_module, slope_def_module, Complex.ofReal_re]
  conv_rhs => rw [h2]
  rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.coe_smul]

variable {s : ℕ} {η₀ w : ℂ}

/-- **At resonance ∂m/∂λ ≠ 0** (11_resonance.tex:210-212), for the derivative along the physical values of λ. -/
theorem mult_lam_deriv {e : Ends} (he : UnitTwist e) (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I))
    (hc : IsCoprime p (s:ℤ)) (h : Reg η₀ w) (L : ℕ) (h1 : mult e s p η₀ L w = 1) :
    ∃ m' : ℂ, m' ≠ 0 ∧ HasDerivWithinAt (fun l => mult (atE e l) s p η₀ L w) m' (PhysE e) (lam₀ e) := by
  cases e with
  | per tw htw =>
    have h2 : (tw^s)⁻¹ * ((-1:ℂ)^p)^L = 1 := h1
    refine ⟨_, ?_, ((mult_per_deriv (s := s) p L htw).hasDerivWithinAt (s := PhysE (.per tw htw))).congr (fun l hl => ?_) ?_⟩
    · rw [h2]
      have h3 : (s:ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      exact neg_ne_zero.2 (div_ne_zero (mul_ne_zero h3 one_ne_zero) htw)
    · rw [atE_per htw (Phys_ne hl)]; rfl
    · change mult (atE (.per tw htw) (lam₀ (.per tw htw))) s p η₀ L w = _
      rw [atE_lam₀]; rfl
  | op gm gp =>
    obtain ⟨m', h2, h3⟩ := mult_op_deriv hs hp hc h L h1
    exact ⟨m', h2, deriv_axis h3⟩

/-! ### 1 - m as a rational function of λ -/

/-- The boundary factor b(v) = cosh v - 2g sinh v/[1] as a polynomial in g. -/
def bPol (η₀ v : ℂ) : Polynomial ℂ :=
  Polynomial.C (Complex.cosh v) - Polynomial.C (2 * Complex.sinh v / Complex.sinh η₀) * Polynomial.X

theorem bPol_eval (η₀ v : ℂ) (g : ℝ) : (bPol η₀ v).eval (g:ℂ) = bEnd Complex.sinh Complex.cosh η₀ g v := by
  unfold bPol bEnd
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem bPol_deg (η₀ v : ℂ) : (bPol η₀ v).natDegree ≤ 1 := by
  unfold bPol
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; exact zero_le_one)
    ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))

/-- Π_{j<s} B(±u_j) as a polynomial in g_-, u_j = w/2 + jη₀. -/
def BPol (s : ℕ) (η₀ : ℂ) (gp : ℝ) (u : ℕ → ℂ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range s, bPol η₀ (u j) * Polynomial.C (bEnd Complex.sinh Complex.cosh η₀ gp (u j))

theorem BPol_eval (s : ℕ) (η₀ : ℂ) (gp : ℝ) (u : ℕ → ℂ) (g : ℝ) :
    (BPol s η₀ gp u).eval (g:ℂ) = ∏ j ∈ Finset.range s, BEnd Complex.sinh Complex.cosh η₀ g gp (u j) := by
  unfold BPol BEnd
  rw [Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [Polynomial.eval_mul, bPol_eval, Polynomial.eval_C]

theorem BPol_deg (s : ℕ) (η₀ : ℂ) (gp : ℝ) (u : ℕ → ℂ) : (BPol s η₀ gp u).natDegree ≤ s := by
  unfold BPol
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp))
  exact (Polynomial.natDegree_mul_C_le _ _).trans (bPol_deg η₀ _)

/-- 1 - m is a rational function of λ whose denominator does not depend on the length and does not vanish at λ₀
(11_resonance.tex:222-230). -/
theorem mult_rat {e : Ends} (h : Reg η₀ w) (p : ℤ) : ∃ Dm : Polynomial ℂ, Dm.eval (lam₀ e) ≠ 0 ∧
    Dm.natDegree ≤ s ∧ ∀ L : ℕ, ∃ Y : Polynomial ℂ, Y.natDegree ≤ s ∧
      ∀ l ∈ PhysE e, Dm.eval l * (1 - mult (atE e l) s p η₀ L w) = Y.eval l := by
  cases e with
  | per tw htw =>
    refine ⟨Polynomial.X ^ s, ?_, Polynomial.natDegree_X_pow_le s, fun L =>
      ⟨Polynomial.X ^ s - Polynomial.C (((-1:ℂ)^p)^L), ?_, fun l hl => ?_⟩⟩
    · rw [Polynomial.eval_pow, Polynomial.eval_X]; exact pow_ne_zero s htw
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le s)
        (by rw [Polynomial.natDegree_C]; exact Nat.zero_le s))
    · have h1 : l ^ s ≠ 0 := pow_ne_zero s (Phys_ne hl)
      rw [atE_per htw (Phys_ne hl)]
      change _ * (1 - (l^s)⁻¹ * ((-1:ℂ)^p)^L) = _
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      field_simp
  | op gm gp =>
    have h0 : ∀ g : ℝ, ∏ j ∈ Finset.range s, BEnd Complex.sinh Complex.cosh η₀ g gp (-(w/2 + j*η₀)) ≠ 0 := fun g =>
      Finset.prod_ne_zero_iff.2 fun j _ => h.B_neg_ne g gp j
    refine ⟨BPol s η₀ gp fun j => -(w/2 + j*η₀), ?_, BPol_deg _ _ _ _, fun L =>
      ⟨BPol s η₀ gp (fun j => -(w/2 + j*η₀)) - BPol s η₀ gp fun j => w/2 + j*η₀, ?_, fun l hl => ?_⟩⟩
    · change (BPol s η₀ gp fun j => -(w/2 + j*η₀)).eval (gm:ℂ) ≠ 0
      rw [BPol_eval]; exact h0 gm
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (BPol_deg _ _ _ _) (BPol_deg _ _ _ _))
    · have h2 : l = (l.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hl)
      have h3 : mult (atE (.op gm gp) l) s p η₀ L w = ∏ j ∈ Finset.range s,
          BEnd Complex.sinh Complex.cosh η₀ l.re gp (w/2 + j*η₀) /
            BEnd Complex.sinh Complex.cosh η₀ l.re gp (-(w/2 + j*η₀)) := rfl
      have h4 : ∀ u : ℕ → ℂ, (BPol s η₀ gp u).eval l = ∏ j ∈ Finset.range s, BEnd Complex.sinh Complex.cosh η₀ l.re gp (u j) :=
        fun u => by have := BPol_eval s η₀ gp u l.re; rwa [← h2] at this
      rw [h3, Polynomial.eval_sub, h4, h4, Finset.prod_div_distrib, mul_sub, mul_one, mul_div_cancel₀ _ (h0 l.re)]

/-! ### The limits λ → λ₀ at a fixed length -/

/-- The edge factors (2.7) are continuous in λ at λ₀. -/
theorem hK_lam (e : Ends) (h : Reg η₀ w) (L j : ℕ) :
    Tendsto (fun l => hK (atE e l) s η₀ L j 0 w) (𝓝[PhysE e] lam₀ e) (𝓝 (hK e s η₀ L j 0 w)) := by
  simp only [hK, etaK_zero]
  cases e with
  | per tw htw =>
    have h1 : ContinuousAt (fun l : ℂ => (l^j)⁻¹ * Complex.sinh (w/2 + j*η₀) ^ L) tw :=
      ((continuousAt_id.pow j).inv₀ (pow_ne_zero j htw)).mul continuousAt_const
    refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    rw [atE_per htw (Phys_ne hl)]; rfl
  | op gm gp =>
    have cB : ∀ u, ContinuousAt (fun g : ℝ => BEnd Complex.sinh Complex.cosh η₀ g gp u) gm := fun u => by
      unfold BEnd bEnd; fun_prop
    have h1 : ContinuousAt (fun g : ℝ => hOpen Complex.sinh Complex.cosh η₀ g gp L j w) gm := by
      unfold hOpen rEnd
      exact ((tendsto_finsetProd _ fun l _ => (cB _).div (cB _) (h.B_neg_ne gm gp l)).mul tendsto_const_nhds).div (cB _)
        (h.B_neg_ne gm gp j)
    have h2 : Tendsto Complex.re (𝓝[PhysE (.op gm gp)] (gm:ℂ)) (𝓝 gm) := by
      have := (Complex.continuous_re.tendsto (gm:ℂ)).mono_left (nhdsWithin_le_nhds (s := PhysE (.op gm gp)))
      rwa [Complex.ofReal_re] at this
    exact h1.tendsto.comp h2

/-- The sum (2.8) at κ = 0 in terms of q_0. -/
theorem FK_at (q : ℂ → ℂ → ℂ) (h : ℕ → ℂ → ℂ → ℂ) (i j : ℕ) (v : ℂ) : FK s η₀ q h i j 0 v =
    q 0 (v + 2*i*η₀) * q 0 (v + 2*j*η₀) * ∑ l ∈ Finset.Ico i j, h l 0 v / (q 0 (v + 2*l*η₀) * q 0 (v + 2*(l+1:ℕ)*η₀)) := by
  unfold FK Fu Yr
  simp only [etaK_zero]

/-- The sums (2.8) converge as λ → λ₀ if the values of the Baxter polynomials converge to numbers different from zero. -/
theorem FK_lam {α : Type*} {𝔊 : Filter α} {q : α → ℂ → ℂ → ℂ} {q₀ : ℂ → ℂ → ℂ} {h : α → ℕ → ℂ → ℂ → ℂ} {h₀ : ℕ → ℂ → ℂ → ℂ}
    (hq : ∀ l : ℕ, Tendsto (fun x => q x 0 (w + 2*l*η₀)) 𝔊 (𝓝 (q₀ 0 (w + 2*l*η₀))))
    (hh : ∀ l : ℕ, Tendsto (fun x => h x l 0 w) 𝔊 (𝓝 (h₀ l 0 w))) (i j : ℕ) (h0 : ∀ l ≤ j, q₀ 0 (w + 2*l*η₀) ≠ 0) :
    Tendsto (fun x => FK s η₀ (q x) (h x) i j 0 w) 𝔊 (𝓝 (FK s η₀ q₀ h₀ i j 0 w)) := by
  simp only [FK_at]
  refine ((hq i).mul (hq j)).mul (tendsto_finsetSum _ fun l hl => ?_)
  have h1 := (Finset.mem_Ico.1 hl).2
  exact (hh l).div ((hq l).mul (hq (l+1))) (mul_ne_zero (h0 l (by omega)) (h0 (l+1) (by omega)))

/-- p_s converges as λ → λ₀. -/
theorem psE_lam {α : Type*} {𝔊 : Filter α} {e : Ends} {E : α → Ends} {L : ℕ} (h : Reg η₀ w) {q : α → ℂ → ℂ → ℂ} {q₀ : ℂ → ℂ → ℂ}
    (hq : ∀ l : ℕ, Tendsto (fun x => q x 0 (w + 2*l*η₀)) 𝔊 (𝓝 (q₀ 0 (w + 2*l*η₀))))
    (hh : ∀ l : ℕ, Tendsto (fun x => hK (E x) s η₀ L l 0 w) 𝔊 (𝓝 (hK e s η₀ L l 0 w))) (h0 : NV s η₀ q₀ w) :
    Tendsto (fun x => psE (E x) s η₀ L (q x) w) 𝔊 (𝓝 (psE e s η₀ L q₀ w)) := by
  unfold psE pS
  simp only [smul_eq_mul]
  exact (((hh 0).mul (hh s)).inv₀ (mul_ne_zero (hK_ne e h L 0) (hK_ne e h L s))).mul
    ((FK_lam hq hh 0 s fun l hl => h0 l (by omega)).mul (FK_lam hq hh 1 (s+1) fun l hl => h0 l hl))

/-- p_s is continuous in w wherever no factor vanishes. -/
theorem Line.psE_cont {Q : ℂ → ℂ} {ω : ℂ} {q : ℂ → ℂ → ℂ} {e : Ends} {L : ℕ} (l : Line s η₀ Q ω q) (hs : 1 ≤ s) {p : ℤ}
    (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (h : Reg η₀ w) (h0 : NV s η₀ q w) : ContinuousAt (psE e s η₀ L q) w := by
  have b := l.branch (e := e) (L := L) hs hp h h0
  have a := fun i j (hj : j ≤ s+1) => (isF_FK (i := i) b hj fun k hk => h0 k ((Finset.mem_Icc.1 hk).2.trans hj)).1
  have c : ∀ {G : ℂ → ℂ → ℂ}, AnalyticAt ℂ (fun x : ℂ × ℂ => G x.1 x.2) (0, w) → ContinuousAt (G 0) w := fun hG =>
    ContinuousAt.comp (f := fun v : ℂ => ((0:ℂ), v)) hG.continuousAt
      (by fun_prop : Continuous fun v : ℂ => ((0:ℂ), v)).continuousAt
  have c1 := ((c (hK_an (s := s) e h L 0)).mul (c (hK_an (s := s) e h L s))).inv₀
    (mul_ne_zero (hK_ne (s := s) e h L 0) (hK_ne (s := s) e h L s))
  exact c1.mul ((c (a 0 s (by omega))).mul (c (a 1 (s+1) le_rfl)))

/-! ### The operators of one sector -/

/-- The operators of Section 5.3 on one sector of the chain of length L with the ends e (11_resonance.tex:11-52).  The operators
𝐀 = 𝐅_{0s}, 𝐁_* = 𝐅_{1,s+1}, 𝐂 = 𝐅_{1s} and 𝐃 = 𝐅_{0,s+1} are functions of (κ,w), κ being the coefficient in
η(κ) = η₀ + κ/(2s).  They have common eigenvectors ψ_a(κ), which are differentiable at κ = 0 and span the space at κ = 0, and the
eigenvalues on ψ_a(κ) are the sums (2.8) of the Baxter polynomial q_a wherever its factors do not vanish. -/
structure OpChain {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (s : ℕ) (η₀ : ℂ) (e : Ends) (L : ℕ) (ω : ℂ)
    (A B C D : ℂ → ℂ → V →L[ℂ] V) (ψ : ι → ℂ → V) (Q : ι → ℂ → ℂ) (q : ι → ℂ → ℂ → ℂ) : Prop where
  line : ∀ a, Line s η₀ (Q a) ω (q a)
  dA : ∀ w : ℂ, w.re ≠ 0 → DifferentiableAt ℂ (fun x : ℂ × ℂ => A x.1 x.2) (0, w)
  dC : ∀ w : ℂ, w.re ≠ 0 → DifferentiableAt ℂ (fun x : ℂ × ℂ => C x.1 x.2) (0, w)
  dD : ∀ w : ℂ, w.re ≠ 0 → DifferentiableAt ℂ (fun x : ℂ × ℂ => D x.1 x.2) (0, w)
  dψ : ∀ a, DifferentiableAt ℂ (ψ a) 0
  span : Submodule.span ℂ (range fun a => ψ a 0) = ⊤
  eA : ∀ a (w : ℂ), w.re ≠ 0 → NV s η₀ (q a) w → Eig w A (FK s η₀ (q a) (hK e s η₀ L) 0 s) (ψ a)
  eB : ∀ a (w : ℂ), w.re ≠ 0 → NV s η₀ (q a) w → Eig w B (FK s η₀ (q a) (hK e s η₀ L) 1 (s+1)) (ψ a)
  eC : ∀ a (w : ℂ), w.re ≠ 0 → NV s η₀ (q a) w → Eig w C (FK s η₀ (q a) (hK e s η₀ L) 1 s) (ψ a)
  eD : ∀ a (w : ℂ), w.re ≠ 0 → NV s η₀ (q a) w → Eig w D (FK s η₀ (q a) (hK e s η₀ L) 0 (s+1)) (ψ a)

/-- 𝐍_* of (5.15) for the chain with the ends e; m is the multiplier (2.4). -/
def Nop {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (e : Ends) (s : ℕ) (p : ℤ) (η₀ : ℂ) (L : ℕ) (ω : ℂ)
    (A B C D : ℂ → ℂ → V →L[ℂ] V) (w : ℂ) : V →L[ℂ] V :=
  Nst s ω (mult e s p η₀ L w) (hK e s η₀ L) A B C D w

/-- At a point where no factor of the Baxter polynomials vanishes, the operators satisfy the assumptions of Lemma 5.4. -/
theorem OpChain.family {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {e : Ends} {L : ℕ} {ω : ℂ}
    {A B C D : ℂ → ℂ → V →L[ℂ] V} {ψ : ι → ℂ → V} {Q : ι → ℂ → ℂ} {q : ι → ℂ → ℂ → ℂ} (O : OpChain s η₀ e L ω A B C D ψ Q q)
    (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (h : Reg η₀ w) (h0 : ∀ a, NV s η₀ (q a) w) :
    Family s η₀ ω (mult e s p η₀ L w) (hK e s η₀ L) w A B C D ψ q (fun a => FK s η₀ (q a) (hK e s η₀ L) 0 s)
      (fun a => FK s η₀ (q a) (hK e s η₀ L) 1 (s+1)) (fun a => FK s η₀ (q a) (hK e s η₀ L) 1 s)
      (fun a => FK s η₀ (q a) (hK e s η₀ L) 0 (s+1)) := by
  have b := fun a => (O.line a).branch (e := e) (L := L) hs hp h (h0 a)
  have g := fun a i j (hj : j ≤ s+1) => isF_FK (i := i) (b a) hj fun l hl => h0 a l ((Finset.mem_Icc.1 hl).2.trans hj)
  exact ⟨O.dA w h.re, O.dC w h.re, O.dD w h.re, O.dψ, O.span, b, fun a => g a 0 s (by omega), fun a => g a 1 (s+1) le_rfl,
    fun a => g a 1 s (by omega), fun a => g a 0 (s+1) le_rfl, fun a => O.eA a w h.re (h0 a), fun a => O.eB a w h.re (h0 a),
    fun a => O.eC a w h.re (h0 a), fun a => O.eD a w h.re (h0 a)⟩

/-- **(5.16)** for the operators of one sector, at a point where no factor of the Baxter polynomials vanishes:
𝐍_* ψ_a = (1-m) p_s P_a ψ_a with P_a(w) = Q_a'(w-η₀)/Q_a(w-η₀). -/
theorem OpChain.eig {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {e : Ends} {L : ℕ} {ω : ℂ}
    {A B C D : ℂ → ℂ → V →L[ℂ] V} {ψ : ι → ℂ → V} {Q : ι → ℂ → ℂ} {q : ι → ℂ → ℂ → ℂ} (O : OpChain s η₀ e L ω A B C D ψ Q q)
    (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (h : Reg η₀ w) (h0 : ∀ a, NV s η₀ (q a) w) (a : ι) :
    Nop e s p η₀ L ω A B C D w (ψ a 0) =
      ((1 - mult e s p η₀ L w) * (psE e s η₀ L (q a) w * logDeriv (Q a) (w - η₀))) • ψ a 0 := by
  have F := O.family hs hp h h0
  have h3 : logDeriv (q a 0) w = logDeriv (Q a) (w - η₀) := by
    have h4 : q a 0 = fun v => Q a (v - η₀) := funext (O.line a).zero
    rw [logDeriv_apply, logDeriv_apply, h4, deriv_comp_sub_const]
  unfold Nop
  rw [F.N_star a, h3, mul_assoc]
  rfl

/-! ### (5.23) at resonance -/

theorem Line.Q_diff {Q : ℂ → ℂ} {ω : ℂ} {q : ℂ → ℂ → ℂ} (l : Line s η₀ Q ω q) : Differentiable ℂ Q := fun v => by
  have h1 : Q = fun v => q 0 (v + η₀) := funext fun v => by rw [l.zero, add_sub_cancel_right]
  rw [h1]
  exact DifferentiableAt.comp (g := fun x : ℂ × ℂ => q x.1 x.2) (f := fun v : ℂ => ((0:ℂ), v + η₀)) v
    (l.hol (v + η₀)).differentiableAt (by fun_prop)

/-- The factors Q(w + (2l-1)η₀), l ≤ s+1, do not vanish at almost every point. -/
theorem NV_ae {Q : ℂ → ℂ} (hz : {v | Q v = 0}.Countable) :
    ∀ᵐ x : ℝ × ℝ, NV s η₀ (fun _ v => Q (v - η₀)) (wp x) := by
  have h1 : ∀ l : ℕ, ∀ᵐ x : ℝ × ℝ, Q (wp x + 2*l*η₀ - η₀) ≠ 0 := fun l => by
    filter_upwards [ae_wp (hz.preimage (add_left_injective (2*l*η₀ - η₀)))] with x hx h2
    refine hx ?_
    change Q (wp x + (2*l*η₀ - η₀)) = 0
    rw [← h2]; congr 1; ring
  filter_upwards [ae_all_iff.2 h1] with x hx l _
  exact hx l

/-- If a property holds for every λ near λ₀ at almost every point, then at almost every point it holds for values λ arbitrarily
close to λ₀. -/
theorem ae_frequently {X : Type*} [MeasurableSpace X] {μ : Measure X} {𝔏 : Filter ℂ} [NeBot 𝔏] [𝔏.IsCountablyGenerated]
    {R : ℂ → X → Prop} (h : ∀ᶠ l in 𝔏, ∀ᵐ x ∂μ, R l x) : ∀ᵐ x ∂μ, ∃ᶠ l in 𝔏, R l x := by
  obtain ⟨u, hu⟩ := 𝔏.exists_seq_tendsto
  have h1 : ∀ᵐ x ∂μ, ∀ n, (∀ᵐ x ∂μ, R (u n) x) → R (u n) x := ae_all_iff.2 fun n => by
    by_cases h2 : ∀ᵐ x ∂μ, R (u n) x
    · filter_upwards [h2] with x hx _ using hx
    · exact Eventually.of_forall fun x h3 => absurd h3 h2
  filter_upwards [h1] with x hx
  exact hu.frequently ((hu.eventually h).frequently.mono fun n hn => hx n hn)

/-- The Baxter polynomial is entire. -/
theorem Qr_diff {n : ℕ} (r : Fin n → ℂ ⊕ Bool) : Differentiable ℂ (Qplane r) := by
  unfold Qplane
  refine Differentiable.fun_finsetProd fun i _ => ?_
  rcases r i with w' | b
  · change Differentiable ℂ fun w => Complex.sinh ((w - w') / 2)
    fun_prop
  · change Differentiable ℂ fun w => Complex.exp (cond b (-1) 1 * (w / 2))
    fun_prop

/-- Since Q(w+2πip) = ω_* Q(w), the constant family is a branch in the anisotropy in the sense of `Line`.  Only the value of the
branch at κ = 0 enters the sums (2.8) at α = p/s. -/
theorem line_const {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {p : ℤ} {α : ℝ} (hα : (s:ℝ) * α = p) :
    ∃ ω : ℂ, Line s (eta0 α) (Qplane r) ω fun _ v => Qplane r (v - eta0 α) := by
  obtain ⟨θ, h1, h2⟩ := Inv.Qplane_zper r p
  refine ⟨θ, h1, Eventually.of_forall fun κ v => ?_, fun v => ?_, fun v => rfl⟩
  · rw [← h2]
    congr 1
    have := eta0_per hα
    push_cast
    linear_combination 2 * this
  · have h3 : AnalyticAt ℂ (Qplane r) (v - eta0 α) := (Qr_diff r).analyticAt _
    exact AnalyticAt.comp (g := Qplane r) (f := fun x : ℂ × ℂ => x.2 - eta0 α) h3 (analyticAt_snd.sub analyticAt_const)

section Resonance
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, Fintype (Ω L)] {V : ℕ → Type*} [∀ L, NormedAddCommGroup (V L)]
  [∀ L, InnerProductSpace ℂ (V L)] [∀ L, CompleteSpace (V L)]

/-- The inputs of 11_resonance.tex:214-257 at the value λ₀ of the boundary parameter in the ends e, for the lengths L of parity k.
The space V_L is the sector of the chain of length L, and λ runs over the physical values different from λ₀ near λ₀.

`op`: the operators 𝐀, 𝐁_*, 𝐂, 𝐃 at the value λ with their eigenvectors ψ_a(κ) and Baxter polynomials Q_a.
`vec`, `pol`: at each length, along a filter 𝔊_L that converges to λ₀, the eigenvectors ψ_a at κ = 0 converge to an orthonormal
basis b_a, and the Baxter polynomials, suitably normalized, converge to the polynomials with the roots r_L(a), locally uniformly
(02_spectrum.tex:205-211).
`state`: the normalized sector state ρ₀ at λ₀ is diagonal in the basis b_a, and P_L is its distribution on the basis.
`pos`, `cut`: the sector states ρ_λ are positive and invertible, and ρ₀ ≤ c ρ_λ with c independent of the length
(03_gibbs.tex:177-178).
`rat`: 𝐍_*(λ) has a common denominator D(λ), D(λ₀) ≠ 0, and D(λ)𝐍_*(λ) is a polynomial in λ of degree at most d, with D and d
independent of the length (11_resonance.tex:222-230).
`nav`: (5.19) at every nonresonant value λ near λ₀, in the norm of its own state, at almost every w. -/
structure ResIn (s : ℕ) (p : ℤ) (α : ℝ) (e : Ends) (k : ℕ) (P : ∀ L, Measure (Ω L)) {n : ∀ L, Ω L → ℕ}
    (r : ∀ L a, Fin (n L a) → ℂ ⊕ Bool) (b : ∀ L, OrthonormalBasis (Ω L) ℂ (V L)) (ρ : ∀ L, ℂ → V L →L[ℂ] V L) (ω : ℕ → ℂ)
    (A B C D : ∀ L, ℂ → ℂ → ℂ → V L →L[ℂ] V L) (ψ : ∀ L, ℂ → Ω L → ℂ → V L) (Q : ∀ L, ℂ → Ω L → ℂ → ℂ)
    (q : ∀ L, ℂ → Ω L → ℂ → ℂ → ℂ) (𝔊 : ℕ → Filter ℂ) (U μ₀ μ₁ : ℂ → ℂ) : Prop where
  op : ∀ L, L % 2 = k → ∀ᶠ l in 𝓝[PhysE e \ {lam₀ e}] lam₀ e,
    OpChain s (eta0 α) (atE e l) L (ω L) (A L l) (B L l) (C L l) (D L l) (ψ L l) (Q L l) (q L l)
  bot : ∀ L, L % 2 = k → NeBot (𝔊 L)
  near : ∀ L, L % 2 = k → 𝔊 L ≤ 𝓝[PhysE e \ {lam₀ e}] lam₀ e
  vec : ∀ L, L % 2 = k → ∀ a, Tendsto (fun l => ψ L l a 0) (𝔊 L) (𝓝 (b L a))
  pol : ∀ L, L % 2 = k → ∀ a, TendstoLocallyUniformly (fun l => Q L l a) (Qplane (r L a)) (𝔊 L)
  state : ∀ L, L % 2 = k → ∀ a, ρ L (lam₀ e) (b L a) = (((P L {a}).toReal : ℝ) : ℂ) • b L a
  pos : ∀ᶠ l in 𝓝[PhysE e \ {lam₀ e}] lam₀ e, ∀ L, L % 2 = k → 0 ≤ ρ L l ∧ IsUnit (ρ L l)
  cut : ∀ᶠ l in 𝓝[PhysE e \ {lam₀ e}] lam₀ e, ∃ c : ℝ, 0 ≤ c ∧ ∀ L, L % 2 = k → ρ L (lam₀ e) ≤ (c:ℂ) • ρ L l
  rat : ∀ᵐ x : ℝ × ℝ, x ∈ Dom s → ∃ (Dn : Polynomial ℂ) (d : ℕ) (X : ∀ L, ℕ → V L →L[ℂ] V L), Dn.eval (lam₀ e) ≠ 0 ∧
    ∀ᶠ l in 𝓝[PhysE e \ {lam₀ e}] lam₀ e, ∀ L, L % 2 = k →
      Dn.eval l • Nop (atE e l) s p (eta0 α) L (ω L) (A L l) (B L l) (C L l) (D L l) (wp x) = polV d (X L) l
  nav : ∀ᶠ l in 𝓝[PhysE e \ {lam₀ e}] lam₀ e, ¬ Resonant (atE e l) s p (eta0 α) k → ∀ᵐ x : ℝ × ℝ, x ∈ Dom s →
    Tendsto (fun L => wN (ρ L l) ((((e.r*L : ℕ) : ℝ) : ℂ)⁻¹ •
        Nop (atE e l) s p (eta0 α) L (ω L) (A L l) (B L l) (C L l) (D L l) (wp x) -
      (mult (atE e l) s p (eta0 α) L (wp x) * μ₀ (wp x) + μ₁ (wp x) - (1 + mult (atE e l) s p (eta0 α) L (wp x)) / 2 * jW (wp x) +
        U (wp x)) • 1)) (Par k) (𝓝 0)

variable {p : ℤ} {α : ℝ} {e : Ends} {k : ℕ} {P : ∀ L, Measure (Ω L)} {n : ∀ L, Ω L → ℕ}
  {r : ∀ L a, Fin (n L a) → ℂ ⊕ Bool} {b : ∀ L, OrthonormalBasis (Ω L) ℂ (V L)} {ρ : ∀ L, ℂ → V L →L[ℂ] V L} {ω : ℕ → ℂ}
  {A B C D : ∀ L, ℂ → ℂ → ℂ → V L →L[ℂ] V L} {ψ : ∀ L, ℂ → Ω L → ℂ → V L} {Q : ∀ L, ℂ → Ω L → ℂ → ℂ}
  {q : ∀ L, ℂ → Ω L → ℂ → ℂ → ℂ} {𝔊 : ℕ → Filter ℂ} {U μ₀ μ₁ : ℂ → ℂ}

theorem Par_mem (k : ℕ) : {L : ℕ | L % 2 = k} ∈ Par k := mem_inf_of_right (mem_principal_self _)

/-- **(5.23) at resonance, in the mean**: E_L|p_s P/(rL) - 𝒫| → 0 along the lengths of the resonant parity, at almost every w,
with 𝒫 = (U + μ_s - μ_0)/2. -/
theorem ResIn.mean [∀ L, MeasurableSingletonClass (Ω L)] [∀ L, IsProbabilityMeasure (P L)]
    (R : ResIn s p α e k P r b ρ ω A B C D ψ Q q 𝔊 U μ₀ μ₁) (he : UnitTwist e) (hs : 1 < s) (hα : (s:ℝ) * α = p)
    (hc : IsCoprime p (s:ℤ)) (hη : Complex.sinh (eta0 α) ≠ 0) (hr : Resonant e s p (eta0 α) k)
    (h20 : ∀ w ∈ Str s, μ₀ w + μ₁ w = jW w - U w) :
    ∀ᵐ x : ℝ × ℝ, x ∈ Dom s → Tendsto (fun L => ∫⁻ a, ‖psE e s (eta0 α) L (fun _ v => Qplane (r L a) (v - eta0 α)) (wp x) *
      (logDeriv (Qplane (r L a)) (wp x - eta0 α) / (((e.r*L : ℕ) : ℝ) : ℂ)) -
        (U (wp x) + μ₁ (wp x) - μ₀ (wp x)) / 2‖ₑ ∂P L) (Par k) (𝓝 0) := by
  have hp := eta0_per hα
  have good : ∀ᵐ x : ℝ × ℝ, ∀ L, ∀ a : Ω L, NV s (eta0 α) (fun _ v => Qplane (r L a) (v - eta0 α)) (wp x) :=
    ae_all_iff.2 fun L => ae_all_iff.2 fun a => NV_ae (Qplane_zeros (r L a))
  have : ∀ L, FiniteDimensional ℂ (V L) := fun L => (b L).toBasis.finiteDimensional_of_finite
  have := Phys_acc he
  have nav := ae_frequently (R.nav.mono fun l h => (eventually_imp_distrib_left (f := ae (volume : Measure (ℝ × ℝ)))).2 h)
  filter_upwards [good, R.rat, nav] with x hg hrat hnav hx
  have hw := wp_mem.2 hx
  have reg : Reg (eta0 α) (wp x) := ⟨⟨π*α, rfl⟩, hη, hw.2⟩
  set w := wp x with hwx
  have g1 : ∀ L, L % 2 = k → 𝔊 L ≤ 𝓝[PhysE e] lam₀ e := fun L hL => (R.near L hL).trans (nhdsWithin_mono _ sdiff_subset)
  -- the multiplier as a function of λ
  obtain ⟨m', hm', hm⟩ := mult_lam_deriv he hs.le hp hc reg k (hr w reg.re)
  have m0 : mult (atE e (lam₀ e)) s p (eta0 α) k w = 1 := by rw [atE_lam₀]; exact hr w reg.re
  set Pw : ℂ := (U w + μ₁ w - μ₀ w) / 2 with hPw
  let N : ∀ L, ℂ → V L →L[ℂ] V L := fun L l => Nop (atE e l) s p (eta0 α) L (ω L) (A L l) (B L l) (C L l) (D L l) w
  let E : ∀ L, ℂ → V L →L[ℂ] V L := fun L l =>
    (((e.r*L : ℕ) : ℝ) : ℂ)⁻¹ • N L l - ((1 - mult (atE e l) s p (eta0 α) k w) * Pw) • 1
  -- the common denominator
  obtain ⟨Dn, d, X, Dn0, hX⟩ := hrat hx
  obtain ⟨Dm, Dm0, Dmd, hY⟩ := mult_rat (s := s) (e := e) reg p
  obtain ⟨Y, Yd, hY⟩ := hY k
  have hpol : ∀ L, IsPol (s + d + Dn.natDegree) fun l => Dm.eval l • ((((e.r*L : ℕ) : ℝ) : ℂ)⁻¹ • polV d (X L) l) +
      (Dn * Y).eval l • (-(Pw • (1 : V L →L[ℂ] V L))) := fun L => by
    have p1 : IsPol d fun l => (((e.r*L : ℕ) : ℝ) : ℂ)⁻¹ • polV d (X L) l := by
      refine ⟨fun j => (((e.r*L : ℕ) : ℝ) : ℂ)⁻¹ • X L j, fun l => ?_⟩
      unfold polV
      beta_reduce
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    have p2 : (Dn * Y).natDegree ≤ Dn.natDegree + s := Polynomial.natDegree_mul_le.trans (by omega)
    exact ((IsPol.smul Dmd p1).mono (by omega)).add ((IsPol.smul p2 (IsPol.const _)).mono (by omega))
  choose x' hx' using hpol
  have hD : ∀ᶠ l in 𝓝[PhysE e \ {lam₀ e}] lam₀ e, ∀ L ∈ {L : ℕ | L % 2 = k}, (Dm.eval l * Dn.eval l) • E L l =
      polV (s + d + Dn.natDegree) (x' L) l := by
    filter_upwards [hX, self_mem_nhdsWithin] with l h1 h2 L hL
    rw [← hx' L l]
    beta_reduce
    rw [← h1 L hL, Polynomial.eval_mul, ← hY l h2.1]
    simp only [E, N]
    module
  -- the eigenvalues at λ and their limits
  let q₀ : ∀ L, Ω L → ℂ → ℂ → ℂ := fun L a _ v => Qplane (r L a) (v - eta0 α)
  let v : ∀ L, Ω L → ℂ → ℂ := fun L a l => psE (atE e l) s (eta0 α) L (q L l a) w *
    (logDeriv (Q L l a) (w - eta0 α) / (((e.r*L : ℕ) : ℝ) : ℂ)) - Pw
  let v₀ : ∀ L, Ω L → ℂ := fun L a => psE e s (eta0 α) L (q₀ L a) w *
    (logDeriv (Qplane (r L a)) (w - eta0 α) / (((e.r*L : ℕ) : ℝ) : ℂ)) - Pw
  have hq : ∀ L, L % 2 = k → ∀ a (j : ℕ), Tendsto (fun l => q L l a 0 (w + 2*j*eta0 α)) (𝔊 L)
      (𝓝 (q₀ L a 0 (w + 2*j*eta0 α))) := fun L hL a j => by
    refine ((tendstoLocallyUniformlyOn_univ.2 (R.pol L hL a)).tendsto_at (mem_univ (w + 2*j*eta0 α - eta0 α))).congr' ?_
    filter_upwards [R.near L hL (R.op L hL)] with l hl
    exact ((hl.line a).zero _).symm
  have hv : ∀ L, L % 2 = k → ∀ a, Tendsto (v L a) (𝔊 L) (𝓝 (v₀ L a)) := fun L hL a => by
    have := R.bot L hL
    have h1 := psE_lam (E := atE e) (L := L) reg (hq L hL a) (fun j => (hK_lam e reg L j).mono_left (g1 L hL)) (hg L a)
    have h2 := Complex.logDeriv_tendsto isOpen_univ (mem_univ (w - eta0 α))
      (tendstoLocallyUniformlyOn_univ.2 (R.pol L hL a))
      (by filter_upwards [R.near L hL (R.op L hL)] with l hl; exact (hl.line a).Q_diff.differentiableOn)
      (by simpa using hg L a 0 (by omega))
    exact (h1.mul (h2.div_const _)).sub_const Pw
  have hNV : ∀ L, L % 2 = k → ∀ᶠ l in 𝔊 L, ∀ a, NV s (eta0 α) (q L l a) w := fun L hL => by
    refine eventually_all.2 fun a => ?_
    have h1 : ∀ j ∈ Finset.range (s+2), ∀ᶠ l in 𝔊 L, q L l a 0 (w + 2*j*eta0 α) ≠ 0 := fun j hj =>
      (hq L hL a j).eventually_ne (hg L a j (by have := Finset.mem_range.1 hj; omega))
    filter_upwards [(Finset.eventually_all _).2 h1] with l hl j hj
    exact hl j (Finset.mem_range.2 (by omega))
  have hmL : ∀ L, L % 2 = k → ∀ e : Ends, mult e s p (eta0 α) L = mult e s p (eta0 α) k := fun L hL e => by
    rw [mult_mod, hL]
  -- (5.16) at the values λ ≠ λ₀
  have hE1 : ∀ L, L % 2 = k → ∀ a, ∀ᶠ l in 𝔊 L, E L l (ψ L l a 0) =
      ((1 - mult (atE e l) s p (eta0 α) k w) * v L a l) • ψ L l a 0 := fun L hL a => by
    filter_upwards [R.near L hL (R.op L hL), hNV L hL] with l h1 h2
    have h3 := h1.eig hs.le hp reg h2 a
    rw [hmL L hL (atE e l)] at h3
    simp only [E, N, v]
    rw [sub_apply, smul_apply, h3, smul_apply, one_apply_eq_self]
    module
  -- (5.19) in the norm of the state at λ₀
  have hE2 : ∃ᶠ l in 𝓝[PhysE e \ {lam₀ e}] lam₀ e, Tendsto (fun L => wN (ρ L (lam₀ e)) (E L l)) (Par k) (𝓝 0) := by
    refine (hnav.and_eventually (R.pos.and (R.cut.and (hm.eventually_ne hm' (c := 1))))).mono
      fun l ⟨h1, h2, ⟨c, c0, h3⟩, h4⟩ => ?_
    have h5 : ¬ Resonant (atE e l) s p (eta0 α) k := fun h6 => h4 (h6 w reg.re)
    have h6 := (h1 h5 hx).const_mul c
    rw [mul_zero] at h6
    refine squeeze_zero' (Eventually.of_forall fun L => trN_nonneg _) (mem_of_superset (Par_mem k) fun L hL => ?_) h6
    have h7 : 0 ≤ ρ L (lam₀ e) := by
      rw [eq_diagB (b L) (R.state L hL)]; exact diagB_nonneg _ fun a => ENNReal.toReal_nonneg
    refine (sand h7 (h2 L hL).1 (h2 L hL).2 c0 (h3 L hL) (E L l)).trans_eq ?_
    congr 2
    simp only [E, N]
    rw [hmL L hL (atE e l)]
    congr 2
    have h8 := h20 w hw
    rw [hPw]
    linear_combination -(1 + mult (atE e l) s p (eta0 α) k w) / 2 * h8
  -- the argument at the resonant value
  have D0 : Dm.eval (lam₀ e) * Dn.eval (lam₀ e) ≠ 0 := mul_ne_zero Dm0 Dn0
  have h9 := resonance_mean (𝔉 := Par k) b (Par_mem k) (Λ := PhysE e) (l₀ := lam₀ e) (ρ₀ := fun L => ρ L (lam₀ e))
    (p := fun L a => (P L {a}).toReal) (fun L a => ENNReal.toReal_nonneg) R.state (E := E)
    (D := fun l => Dm.eval l * Dn.eval l) (by fun_prop) D0 hD hm m0 hm' (𝔊 := 𝔊) R.bot R.near
    (ψ := fun L a l => ψ L l a 0) R.vec (v := v) (v₀ := v₀) hv hE1 hE2
  have h10 := ENNReal.tendsto_ofReal h9
  rw [ENNReal.ofReal_zero] at h10
  refine h10.congr fun L => ?_
  rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _), ofReal_norm, mul_comm]

/-- **(5.23) at resonance** (11_resonance.tex:214-263), along the lengths of the resonant parity: (rL)⁻¹ Q'(w-η₀)/Q(w-η₀) →
𝒫(w) = (U + μ_s - μ_0)/2 in measure on compact subsets of |y| < π/s, x ≠ 0.  In addition to the inputs at the values λ ≠ λ₀ it
uses Proposition 3.2 at the last level for the chain at λ₀, which gives p_s → 1. -/
theorem ResIn.van [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, IsProbabilityMeasure (P L)]
    (R : ResIn s p α e k P r b ρ ω A B C D ψ Q q 𝔊 U μ₀ μ₁) (he : UnitTwist e) (hs : 1 < s) (hα : (s:ℝ) * α = p)
    (hc : IsCoprime p (s:ℤ)) (hη : Complex.sinh (eta0 α) ≠ 0) (hr : Resonant e s p (eta0 α) k)
    (h20 : ∀ w ∈ Str s, μ₀ w + μ₁ w = jW w - U w) (cU : ContinuousOn U (Str s)) (c₀ : ContinuousOn μ₀ (Str s))
    (c₁ : ContinuousOn μ₁ (Str s)) {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L a, HolExt (e.h Complex.sinh Complex.cosh (eta0 α) L) (Qplane (r L a)) (π*α) {0} (F L a))
    (h32 : ProbZero P (Str s) fun L a w => F L a 1 s w / e.h Complex.sinh Complex.cosh (eta0 α) L 0 w) :
    Van (Par k) (Dom s) P fun L a x => logDeriv (Qplane (r L a)) (wp x - eta0 α) / (((e.r*L : ℕ) : ℝ) : ℂ) -
      (U (wp x) + μ₁ (wp x) - μ₀ (wp x)) / 2 := by
  choose ω' hl using fun L a => line_const (s := s) (r L a) hα
  have cP : ContinuousOn (fun x => (U (wp x) + μ₁ (wp x) - μ₀ (wp x)) / 2) (Dom s) :=
    ContinuousOn.div_const (((cU.comp wp_cont.continuousOn (wp_maps s)).add (c₁.comp wp_cont.continuousOn (wp_maps s))).sub
      (c₀.comp wp_cont.continuousOn (wp_maps s))) 2
  refine Van.div_one (LocB.of_cont cP) (van_ps hl hF h32 hs hα hη (Par_le k) (mult_par e s p _ k)) ?_
  refine Van.of_mean (Dom_open s).measurableSet (fun L a => aemeas_of_cont ?_)
    (R.mean he hs hα hc hη hr h20)
  filter_upwards [NV_ae (s := s) (η₀ := eta0 α) (Qplane_zeros (r L a))] with x hx hD
  have hw := wp_mem.2 hD
  have h2 := (hl L a).psE_cont (e := e) (L := L) hs.le (eta0_per hα) ⟨⟨π*α, rfl⟩, hη, hw.2⟩ hx
  have hQ := (hl L a).Q_diff
  have h4 : ContinuousAt (logDeriv (Qplane (r L a))) (wp x - eta0 α) :=
    ((hQ.contDiff (n := 1)).continuous_deriv le_rfl).continuousAt.div hQ.continuous.continuousAt
      (by simpa using hx 0 (by omega))
  exact ((ContinuousAt.comp (f := wp) h2 wp_cont.continuousAt).mul
    ((ContinuousAt.comp (f := fun x => wp x - eta0 α) h4 (wp_cont.sub continuous_const).continuousAt).div_const _)).sub
    (cP.continuousAt ((Dom_open s).mem_nhds hD))

end Resonance

#print axioms mult_lam_deriv
#print axioms mult_rat
#print axioms OpChain.eig
#print axioms ResIn.mean
#print axioms ResIn.van

end XXZ.AnnalsGibbs.TBA.Res
