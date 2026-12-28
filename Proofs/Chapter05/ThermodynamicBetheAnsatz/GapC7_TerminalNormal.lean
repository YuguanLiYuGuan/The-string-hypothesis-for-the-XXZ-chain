import AnnalsGibbs.ClaudeTBAGapC6
import AnnalsGibbs.ClaudeTBAPsi

/-!
The two potentials at the exit height of the terminal pair, α = p/s, D_J = s (13_matching.tex:41-57).

t_u = π(1 - σ/s) is the exit height.  For σy > 0 the point t_u + y is the closest edge and (5.27) gives V(x + i(t_u + y ∓ a)).
For σy < 0 one starts at -t_u + y and uses the segments of the lengths u and v (`Ang.terminal_pot`).  `Ang.exitN` and
`Ang.exitU`, `Ang.exitV` are the potentials without the term -G and without the constant.

`Ang.terminal_normal`: the one-sided normal derivatives of these functions at y = 0, and their jumps divided by 2π:
½(K_c + σC_cX_s - σX_u) = T - H/2 and ½(K_c - σC_cX_s + σX_v) = H/2 at every point of the line.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg
open scoped LogQuad

variable {α : ℝ} {J : ℕ}

/-! ### The potentials at the exit height -/

/-- ½(ℋ(x + i(t_u + y)) + εI_s(x, y - σπ/s)), the expression for V(x + i(t_u + y ∓ a)), ε = ±1, on the side σy > 0. -/
def exitN (α : ℝ) (H : ℕ → ℝ → ℝ) (J : ℕ) (ε x y : ℝ) : ℝ :=
  1/2 * (Real.log ‖Complex.sinh (wL (x, tU α J + y) / 2)‖ + ε * JD α H J x (y - (row α J).σ * π * (row α J).c))

/-- ½(ℋ(x + i(-t_u + y)) - I_s(x, y + σπ/s)) + I_u(x,y), the expression for V(x + i(t_u + y - a)) on the side σy < 0. -/
def exitU (α : ℝ) (H : ℕ → ℝ → ℝ) (J : ℕ) (x y : ℝ) : ℝ :=
  1/2 * (Real.log ‖Complex.sinh (wL (x, -tU α J + y) / 2)‖ - JD α H J x (y + (row α J).σ * π * (row α J).c)) + JU α H J x y

/-- ½(ℋ(x + i(-t_u + y)) + I_s(x, y + σπ/s)) - I_v(x,y), the expression for V(x + i(t_u + y + a)) on the side σy < 0. -/
def exitV (α : ℝ) (H : ℕ → ℝ → ℝ) (J : ℕ) (x y : ℝ) : ℝ :=
  1/2 * (Real.log ‖Complex.sinh (wL (x, -tU α J + y) / 2)‖ + JD α H J x (y + (row α J).σ * π * (row α J).c)) - JV α H J x y

theorem log_near (x s : ℝ) : Real.log ‖Complex.sinh (wL (x, π + s) / 2)‖ = Th x s := log_sinh_Th x s

theorem log_exit (α : ℝ) (J : ℕ) (hA : (row α J).A = (row α J).c) (x y : ℝ) :
    Real.log ‖Complex.sinh (wL (x, tU α J + y) / 2)‖ = Th x (y - (row α J).σ * π * (row α J).c) := by
  rw [← log_near]
  congr 6
  unfold tU
  rw [hA]; ring

theorem log_entrance (α : ℝ) (J : ℕ) (hA : (row α J).A = (row α J).c) (x y : ℝ) :
    Real.log ‖Complex.sinh (wL (x, -tU α J + y) / 2)‖ = Th x (y + (row α J).σ * π * (row α J).c) := by
  rw [← Th_per x _ (-1), ← log_near]
  congr 6
  unfold tU
  rw [hA]; push_cast; ring

/-- The potentials at the exit height from (5.27) and from (5.3) for the lengths u and v. -/
theorem exit_of_edge {H : ℕ → ℝ → ℝ} {μ : Measure Cyl} {G : ℝ → ℝ → ℝ} {c : ℝ} (hA : (row α J).A = (row α J).c)
    (hc : 0 < (row α J).c) (hR : URow α H μ J)
    (hE : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c →
      VP μ (p.2 - π*α) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ + JD α H J p.1 p.2) - G p.1 p.2 + c ∧
      VP μ (p.2 + π*α) p.1 = 1/2 * (Real.log ‖Complex.sinh (wL (p.1, π + p.2) / 2)‖ - JD α H J p.1 p.2) - G p.1 p.2 + c) :
    ∀ᵐ p : ℝ × ℝ,
      (0 < (row α J).σ * p.2 → |p.2| < 2 * (π * (row α J).c) →
        VC μ ((tU α J + p.2 - π*α : ℝ) : Circ) p.1 = exitN α H J 1 p.1 p.2 - G p.1 (p.2 - (row α J).σ * π * (row α J).c) + c ∧
        VC μ ((tU α J + p.2 + π*α : ℝ) : Circ) p.1 = exitN α H J (-1) p.1 p.2 - G p.1 (p.2 - (row α J).σ * π * (row α J).c) + c) ∧
      ((row α J).σ * p.2 < 0 → |p.2| < π * (row α J).c →
        VC μ ((tU α J + p.2 - π*α : ℝ) : Circ) p.1 = exitU α H J p.1 p.2 - G p.1 (p.2 + (row α J).σ * π * (row α J).c) + c ∧
        VC μ ((tU α J + p.2 + π*α : ℝ) : Circ) p.1 = exitV α H J p.1 p.2 - G p.1 (p.2 + (row α J).σ * π * (row α J).c) + c) := by
  have hπ := Real.pi_pos
  have hcp : 0 < π * (row α J).c := mul_pos hπ hc
  have hθ : ∀ y a : ℝ, VC μ ((tU α J + y + a : ℝ) : Circ) = VP μ (y - (row α J).σ * π * (row α J).c + a) := fun y a => by
    unfold VP tU
    rw [hA]
    congr 2; ring
  filter_upwards [ae_sh (-((row α J).σ * π * (row α J).c)) hE, ae_sh ((row α J).σ * π * (row α J).c) hE, hR.eU, hR.eV]
    with p h1 h2 h3 h4
  have g1 := hθ p.2 (-(π*α))
  have g2 := hθ p.2 (π*α)
  rw [← sub_eq_add_neg] at g1
  rw [g1, g2]
  refine ⟨fun hs hy => ?_, fun hs hy => ?_⟩
  · have hy' : |p.2 + -((row α J).σ * π * (row α J).c)| < π * (row α J).c := by
      rcases sg_cases α J with e | e <;> rw [e] at hs ⊢ <;> rw [abs_lt] at hy ⊢ <;> constructor <;> linarith [hy.1, hy.2]
    obtain ⟨k1, k2⟩ := h1 hy'
    beta_reduce at k1 k2
    rw [← sub_eq_add_neg] at k1 k2 ⊢
    unfold exitN
    rw [k1, k2, log_exit α J hA, log_near]
    constructor <;> ring
  · have hy' : |p.2 + (row α J).σ * π * (row α J).c| < π * (row α J).c := by
      rcases sg_cases α J with e | e <;> rw [e] at hs ⊢ <;> rw [abs_lt] at hy ⊢ <;> constructor <;> linarith [hy.1, hy.2]
    obtain ⟨k1, k2⟩ := h2 hy'
    have k3 := congrArg Complex.re (h3 hy)
    have k4 := congrArg Complex.re (h4 (by rwa [hA]))
    beta_reduce at k1 k2
    rw [Complex.ofReal_re, hA] at k3
    rw [Complex.ofReal_re] at k4
    change _ = JU α H J p.1 p.2 at k3
    change _ = JV α H J p.1 p.2 at k4
    rw [show p.2 + (row α J).σ * π * (row α J).c + π*α = p.2 + (row α J).σ * π * (row α J).c + π * α from rfl] at k2
    unfold exitU exitV
    rw [log_entrance α J hA, ← log_near]
    constructor
    · linear_combination k3 + k2
    · linear_combination k1 - k4

/-- **The potentials at the exit height of the terminal pair** (13_matching.tex:41-49).  Let α = p/s, 0 < α ≤ 1/2, with a table
of J rows, s = u_J + v_J, let (T,ρ_±) be the solution of (4.22) at (b,z), I_{D_j} the functions of (3.16), (4.28), and G the
function (5.26) with W = T_J - ρ_+ - ρ_-.  Let root measures on the cylinder with its two ends converge weakly to a measure m₀
that is invariant under conjugation, let (5.23) hold along the sequence at almost every point of the strip, and let m₀ satisfy
(5.3) for the lengths D_j of all rows.  Then there is a constant c such that at almost every point, for |y| < 2π/s and σy > 0,

V(x + i(t_u + y ∓ a)) = ½(ℋ(x + i(t_u + y)) ± I_s(x, y - σπ/s)) - G(x, y - σπ/s) + c,

and for |y| < π/s and σy < 0, with I_s and G at (x, y + σπ/s),

V(x + i(t_u + y - a)) = ½(ℋ(x + i(-t_u + y)) - I_s) + I_u(x,y) - G + c,
V(x + i(t_u + y + a)) = ½(ℋ(x + i(-t_u + y)) + I_s) - I_v(x,y) - G + c. -/
theorem terminal_pot (hJ : Complete α J) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) →
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0)
    {N n : ℕ → ℕ} (r : ∀ k, Fin (n k) → ℂ ⊕ Bool) {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun k => sph (rootM (N k) (cylP ∘ r k))) atTop (𝓝 (sph m₀))) (hm : m₀.map reflCyl = m₀)
    (h523 : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c → p.1 ≠ 0 →
      Tendsto (fun k => (((N k : ℕ) : ℝ) : ℂ)⁻¹ * logDeriv (Qplane (r k)) (wL (p.1, π + p.2) - ((π*α : ℝ) : ℂ) * Complex.I)) atTop
        (𝓝 (calP ((row α J).u + (row α J).v : ℕ) (I J) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) p.1 p.2)))
    (hD : Diff (J:ℕ∞) α I m₀) :
    ∃ c : ℝ, ∀ᵐ p : ℝ × ℝ,
      (0 < (row α J).σ * p.2 → |p.2| < 2 * (π * (row α J).c) →
        VC m₀ ((tU α J + p.2 - π*α : ℝ) : Circ) p.1 = exitN α (hE J α b z) J 1 p.1 p.2 -
          GP ((row α J).u + (row α J).v : ℕ) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) p.1
            (p.2 - (row α J).σ * π * (row α J).c) + c ∧
        VC m₀ ((tU α J + p.2 + π*α : ℝ) : Circ) p.1 = exitN α (hE J α b z) J (-1) p.1 p.2 -
          GP ((row α J).u + (row α J).v : ℕ) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) p.1
            (p.2 - (row α J).σ * π * (row α J).c) + c) ∧
      ((row α J).σ * p.2 < 0 → |p.2| < π * (row α J).c →
        VC m₀ ((tU α J + p.2 - π*α : ℝ) : Circ) p.1 = exitU α (hE J α b z) J p.1 p.2 -
          GP ((row α J).u + (row α J).v : ℕ) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) p.1
            (p.2 + (row α J).σ * π * (row α J).c) + c ∧
        VC m₀ ((tU α J + p.2 + π*α : ℝ) : Circ) p.1 = exitV α (hE J α b z) J p.1 p.2 -
          GP ((row α J).u + (row α J).v : ℕ) (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) p.1
            (p.2 + (row α J).σ * π * (row α J).c) + c) := by
  have hL := hJ.isLen
  have hJ1 := hJ.one_le
  obtain ⟨hc, -, hA, -⟩ := row_data hL hJ1 le_rfl
  rw [hJ.d_last, add_zero] at hA
  have hp := eq_prim hL b z hI hI0 hId
  have hRow : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ (J:ℕ∞) → DRow α (hE J α b z) m₀ r := fun r h1 h2 =>
    dRow hL (eq_reg hL b z) hp hD h1 h2
  have hU : URow α (hE J α b z) m₀ J := by
    have h1 := uRow hL hRow (J-1)
    rw [Nat.sub_add_cancel hJ1] at h1
    exact h1 le_rfl
  obtain ⟨c, hE⟩ := edge_pot hJ b z hI hI0 hId r h hm h523
  refine ⟨c, exit_of_edge hA hc hU ?_⟩
  filter_upwards [hE] with p h1 h2
  rw [← prim_unique hp (eq_prim_J hL b z) hJ1 le_rfl p.1 h2]
  exact h1 h2

/-! ### The normal derivatives -/

/-- ½(K_c - σC_cX_s + σX_v) = H/2 and ½(K_c + σC_cX_s - σX_u) = T - H/2 at every point of the line, by (4.36). -/
theorem X_endrow (hJ : Complete α J) (b z x : ℝ) :
    1/2 * (KK (row α J).c x + (row α J).σ * (mulC (XDh α (hE J α b z) J) (π * (row α J).c) x).re -
      (row α J).σ * (mulC (XUh α (hE J α b z) J) 0 x).re) = TE α b z J x - hE J α b z J x / 2 ∧
    1/2 * (KK (row α J).c x - (row α J).σ * (mulC (XDh α (hE J α b z) J) (π * (row α J).c) x).re +
      (row α J).σ * (mulC (XVh α (hE J α b z) J) 0 x).re) = hE J α b z J x / 2 := by
  have hπ := Real.pi_pos
  have hL := hJ.isLen
  have hr := eq_reg hL b z
  have C := eqComp hL b z
  obtain ⟨hc, -, hA, hA1⟩ := row_data hL hJ.one_le le_rfl
  have hc1 : (row α J).c < 1 := by rw [hJ.d_last] at hA; linarith
  have hc' : |(row α J).c| < 1 := by rwa [abs_of_pos hc]
  have hA0 : (0:ℝ) ≤ π * (row α J).A := by rw [hA, hJ.d_last]; positivity
  have dD := decD hL hr hJ.one_le le_rfl
  obtain ⟨dU, dV⟩ := decUV hL hr J hJ.one_le le_rfl
  have b0 : |(0:ℝ)| ≤ π * (row α J).c := by rw [abs_zero]; positivity
  have b1 : |(0:ℝ)| ≤ π * (row α J).A := by rwa [abs_zero]
  have b2 : |π * (row α J).c| ≤ π * (row α J).c := (abs_of_pos (mul_pos hπ hc)).le
  have iK := int_KK hc hc1
  have hσ : ((row α J).σ : ℂ) * (row α J).σ = 1 := by exact_mod_cast sg_sq α J
  have hH := hr.ci J hJ.one_le le_rfl
  obtain ⟨hi, hx⟩ := fext_comb (G := ft (hE J α b z J)) iK (dec_int dD b2) (dec_int dV b1) (dec_int dU b0)
    1 (-(row α J).σ) (row α J).σ 0 fun κ => by
      obtain ⟨-, j2⟩ := C.jump_terminal hJ rfl κ
      change _ - ((Real.cosh (π * (row α J).c * κ) : ℝ) : ℂ) * XDh α (hE J α b z) J κ + XVh α (hE J α b z) J κ =
        _ * ft (hE J α b z J) κ at j2
      rw [zero_mul, Real.cosh_zero, ft_KK hc']
      push_cast at j2 ⊢
      linear_combination (-((row α J).σ : ℂ)) * j2 + (Sh (row α J).c κ - ft (hE J α b z J) κ) * hσ
  have e2 : KK (row α J).c x - (row α J).σ * (mulC (XDh α (hE J α b z) J) (π * (row α J).c) x).re +
      (row α J).σ * (mulC (XVh α (hE J α b z) J) 0 x).re = hE J α b z J x := by
    have h4 := hx x
    rw [mulC_fext, mulC_fext, mulC_fext, fext_ft hH hi, fext_ft (ci_KK hc'.le) iK, Complex.ofReal_re, Complex.ofReal_re] at h4
    rw [h4]; ring
  have e1 : 2 * KK (row α J).c x - (row α J).σ * ((mulC (XUh α (hE J α b z) J) 0 x).re -
      (mulC (XVh α (hE J α b z) J) 0 x).re) = 2 * TE α b z J x := by
    have c1 : Continuous fun x => 2 * KK (row α J).c x - (row α J).σ * ((mulC (XUh α (hE J α b z) J) 0 x).re -
        (mulC (XVh α (hE J α b z) J) 0 x).re) :=
      comb_cont' (ci_KK (by rw [abs_of_pos hc]; exact hc1.le)).cont (mulC_line dU b0) (mulC_line dV b1) _
    have c2 : Continuous fun x => 2 * TE α b z J x := continuous_const.mul (tot α b z J).fn.continuous
    exact congrFun ((c1.ae_eq_iff_eq volume c2).1 (ae_last hJ C hr)) x
  constructor
  · linear_combination 1/2 * e1 - 1/2 * e2
  · linear_combination 1/2 * e2

section Normal

/-- A one-sided derivative after a translation. -/
theorem side_shift {f g : ℝ → ℝ} {S S' : Set ℝ} {c D : ℝ} (h : HasDerivWithinAt f D S c) (hS : ∀ y ∈ S', y + c ∈ S)
    (e : ∀ y, g y = f (y + c)) : HasDerivWithinAt g D S' 0 := by
  have h1 : HasDerivWithinAt (fun y : ℝ => y + c) 1 S' 0 := by
    have h0 : HasDerivAt (fun y : ℝ => y + c) 1 0 := (hasDerivAt_id' (0:ℝ)).add_const c
    exact h0.hasDerivWithinAt
  have h2 : HasDerivWithinAt f D S (0 + c) := by rw [zero_add]; exact h
  have h3 : HasDerivWithinAt (f ∘ fun y : ℝ => y + c) (D * 1) S' 0 :=
    HasDerivWithinAt.comp (h₂ := f) (h := fun y : ℝ => y + c) (0:ℝ) h2 h1 hS
  rw [mul_one] at h3
  have h4 : g = f ∘ fun y : ℝ => y + c := funext e
  rw [h4]; exact h3

/-- The one-sided derivative of an odd function at -b. -/
theorem odd_edge {f : ℝ → ℝ} (hf : ∀ y, f (-y) = -f y) {b D : ℝ} (h : HasDerivWithinAt f D (Iic b) b) :
    HasDerivWithinAt f D (Ici (-b)) (-b) := by
  have h1 : HasDerivWithinAt (fun y : ℝ => -y) (-1) (Ici (-b)) (-b) := (hasDerivAt_neg' (-b)).hasDerivWithinAt
  have h2 : HasDerivWithinAt f D (Iic b) (-(-b)) := by rw [neg_neg]; exact h
  have h3 : HasDerivWithinAt (f ∘ fun y : ℝ => -y) (D * -1) (Ici (-b)) (-b) :=
    HasDerivWithinAt.comp (h₂ := f) (h := fun y : ℝ => -y) (-b) h2 h1 (fun y (hy : -b ≤ y) => (by change -y ≤ b; linarith))
  have h4 : f = -(f ∘ fun y : ℝ => -y) := funext fun y => by
    change f y = -f (-y); rw [hf, neg_neg]
  rw [h4]
  have h5 := h3.neg
  rwa [mul_neg, neg_neg, mul_one] at h5

/-- The one-sided derivatives of y ↦ f(y ∓ σb) at y = 0 on the sides σy ≥ 0 and σy ≤ 0, for an odd function f. -/
theorem odd_sides {f : ℝ → ℝ} (hf : ∀ y, f (-y) = -f y) {b D : ℝ} (h : HasDerivWithinAt f D (Iic b) b) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    HasDerivWithinAt (fun y => f (y - σ * b)) D {y | 0 ≤ σ * y} 0 ∧
      HasDerivWithinAt (fun y => f (y + σ * b)) D {y | σ * y ≤ 0} 0 := by
  have dn := odd_edge hf h
  rcases hσ with e | e <;> subst e
  · exact ⟨side_shift dn (fun y (hy : 0 ≤ 1 * y) => (by change -b ≤ y + -b; linarith)) fun y => by congr 1; ring,
      side_shift h (fun y (hy : 1 * y ≤ 0) => (by change y + b ≤ b; linarith)) fun y => by congr 1; ring⟩
  · exact ⟨side_shift h (fun y (hy : 0 ≤ -1 * y) => (by change y + b ≤ b; linarith)) fun y => by congr 1; ring,
      side_shift dn (fun y (hy : -1 * y ≤ 0) => (by change -b ≤ y + -b; linarith)) fun y => by congr 1; ring⟩

/-- The one-sided derivatives of ½(t ± d), ½(t' - d') + u and ½(t' + d') - v. -/
theorem sides_deriv {S S' : Set ℝ} {t t' d d' u v : ℝ → ℝ} {k X Xu Xv : ℝ} (h1 : HasDerivAt t (π * k) 0)
    (h2 : HasDerivAt t' (-(π * k)) 0) (h3 : HasDerivWithinAt d (π * X) S 0) (h4 : HasDerivWithinAt d' (π * X) S' 0)
    (h5 : HasDerivWithinAt u (π * Xu) S' 0) (h6 : HasDerivWithinAt v (π * Xv) S' 0) :
    HasDerivWithinAt (fun y => 1/2 * (t y + 1 * d y)) (π / 2 * (k + X)) S 0 ∧
    HasDerivWithinAt (fun y => 1/2 * (t y + -1 * d y)) (π / 2 * (k - X)) S 0 ∧
    HasDerivWithinAt (fun y => 1/2 * (t' y - d' y) + u y) (-(π / 2 * (k + X)) + π * Xu) S' 0 ∧
    HasDerivWithinAt (fun y => 1/2 * (t' y + d' y) - v y) (-(π / 2 * (k - X)) - π * Xv) S' 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((h1.hasDerivWithinAt.fun_add (h3.const_mul 1)).const_mul (1/2)).congr_deriv (by ring)
  · exact ((h1.hasDerivWithinAt.fun_add (h3.const_mul (-1))).const_mul (1/2)).congr_deriv (by ring)
  · exact (((h2.hasDerivWithinAt.fun_sub h4).const_mul (1/2)).fun_add h5).congr_deriv (by ring)
  · exact (((h2.hasDerivWithinAt.fun_add h4).const_mul (1/2)).fun_sub h6).congr_deriv (by ring)

/-- The explicit logarithms at the exit and at the entrance. -/
theorem Th_sides (x : ℝ) {a : ℝ} (ha : |π * a| < π) :
    HasDerivAt (fun y => Th x (y - π * a)) (π * KK a x) 0 ∧ HasDerivAt (fun y => Th x (y + π * a)) (-(π * KK a x)) 0 := by
  constructor
  · have h1 : HasDerivAt (Th x) (Th' x (π * (-a))) (0 - π * a) := by
      rw [zero_sub, ← mul_neg]
      exact Th_deriv (den_pos' (by rwa [mul_neg, abs_neg]) x)
    exact (h1.comp_sub_const 0 _).congr_deriv (by rw [Th'_KK, KK_odd]; ring)
  · have h1 : HasDerivAt (Th x) (Th' x (π * a)) (0 + π * a) := by rw [zero_add]; exact Th_deriv (den_pos' ha x)
    exact (h1.comp_add_const 0 _).congr_deriv (by rw [Th'_KK])

end Normal

/-- **The normal derivatives at the exit height of the terminal pair** (13_matching.tex:50-57), without the term -G.  At every x
the four functions of `terminal_pot` have one-sided derivatives in y at y = 0,

½π(σK_c ± C_cX_s) for σy ≥ 0, and -½π(σK_c + C_cX_s) + πX_u, -½π(σK_c - C_cX_s) - πX_v for σy ≤ 0,

and the jumps from y = 0⁻ to y = 0⁺, which are σ times the differences, divided by 2π are T - H/2 and H/2. -/
theorem terminal_normal (hJ : Complete α J) (b z x : ℝ) :
    ∃ n₁ n₂ m₁ m₂ : ℝ,
      HasDerivWithinAt (exitN α (hE J α b z) J 1 x) n₁ {y | 0 ≤ (row α J).σ * y} 0 ∧
      HasDerivWithinAt (exitN α (hE J α b z) J (-1) x) n₂ {y | 0 ≤ (row α J).σ * y} 0 ∧
      HasDerivWithinAt (exitU α (hE J α b z) J x) m₁ {y | (row α J).σ * y ≤ 0} 0 ∧
      HasDerivWithinAt (exitV α (hE J α b z) J x) m₂ {y | (row α J).σ * y ≤ 0} 0 ∧
      (row α J).σ * (n₁ - m₁) / (2*π) = TE α b z J x - hE J α b z J x / 2 ∧
      (row α J).σ * (n₂ - m₂) / (2*π) = hE J α b z J x / 2 ∧
      n₁ = π / 2 * ((row α J).σ * KK (row α J).c x + (mulC (XDh α (hE J α b z) J) (π * (row α J).c) x).re) ∧
      n₂ = π / 2 * ((row α J).σ * KK (row α J).c x - (mulC (XDh α (hE J α b z) J) (π * (row α J).c) x).re) ∧
      m₁ = -n₁ + π * (mulC (XUh α (hE J α b z) J) 0 x).re ∧ m₂ = -n₂ - π * (mulC (XVh α (hE J α b z) J) 0 x).re := by
  have hπ := Real.pi_pos
  have hL := hJ.isLen
  have hr := eq_reg hL b z
  obtain ⟨hc, -, hA, hA1⟩ := row_data hL hJ.one_le le_rfl
  rw [hJ.d_last, add_zero] at hA
  have hc1 : (row α J).c < 1 := by rw [← hA]; exact hA1
  have hcp := mul_pos hπ hc
  have dD := decD hL hr hJ.one_le le_rfl
  obtain ⟨dU, dV⟩ := decUV hL hr J hJ.one_le le_rfl
  obtain ⟨s1, s2⟩ := odd_sides (Jf_odd _ x) (Jf_edge dD hcp x) (sg_cases α J)
  have eU := (Jf_deriv dU x (y := 0) (by rwa [abs_zero])).hasDerivWithinAt (s := {y | (row α J).σ * y ≤ 0})
  have eV := (Jf_deriv dV x (y := 0) (by rw [abs_zero, hA]; exact hcp)).hasDerivWithinAt (s := {y | (row α J).σ * y ≤ 0})
  obtain ⟨t1, t2⟩ := Th_sides x (a := (row α J).σ * (row α J).c) (by
    rw [abs_mul, abs_of_pos hπ, sg_abs', abs_of_pos hc]; nlinarith)
  rw [KK_sg] at t1 t2
  have hN : ∀ ε : ℝ, exitN α (hE J α b z) J ε x = fun y => 1/2 * (Th x (y - π * ((row α J).σ * (row α J).c)) +
      ε * Jf (XDh α (hE J α b z) J) x (y - (row α J).σ * (π * (row α J).c))) := fun ε => funext fun y => by
    unfold exitN JD
    rw [log_exit α J hA, mul_assoc (row α J).σ π, mul_left_comm π]
  have hU : exitU α (hE J α b z) J x = fun y => 1/2 * (Th x (y + π * ((row α J).σ * (row α J).c)) -
      Jf (XDh α (hE J α b z) J) x (y + (row α J).σ * (π * (row α J).c))) + Jf (XUh α (hE J α b z) J) x y := funext fun y => by
    unfold exitU JD JU
    rw [log_entrance α J hA, mul_assoc (row α J).σ π, mul_left_comm π]
  have hV : exitV α (hE J α b z) J x = fun y => 1/2 * (Th x (y + π * ((row α J).σ * (row α J).c)) +
      Jf (XDh α (hE J α b z) J) x (y + (row α J).σ * (π * (row α J).c))) - Jf (XVh α (hE J α b z) J) x y := funext fun y => by
    unfold exitV JD JV
    rw [log_entrance α J hA, mul_assoc (row α J).σ π, mul_left_comm π]
  obtain ⟨e1, e2⟩ := X_endrow hJ b z x
  obtain ⟨q1, q2, q3, q4⟩ := sides_deriv t1 t2 s1 s2 eU eV
  refine ⟨_, _, _, _, by rw [hN]; exact q1, by rw [hN]; exact q2, by rw [hU]; exact q3, by rw [hV]; exact q4, ?_, ?_,
    rfl, rfl, rfl, rfl⟩
  · rw [← e1, div_eq_iff (by positivity)]
    linear_combination π * KK (row α J).c x * sg_sq α J
  · rw [← e2, div_eq_iff (by positivity)]
    linear_combination π * KK (row α J).c x * sg_sq α J

#print axioms terminal_pot
#print axioms X_endrow
#print axioms terminal_normal

end XXZ.AnnalsGibbs.TBA.Ang
end
