import AnnalsGibbs.ClaudeTBAGapC

/-!
The two terminal types U and V at α = p/s (13b_precision.tex:12-13, 37-43, 60-79 and 87-88).

With ω_* = Q_{i+s}/Q_i = (-1)^{pn}, n the number of roots, and the multiplier m = h_{i+s}/h_i of (eq:multiplier), the function
of the complementary arc V, which starts at the edge u, is Ψ_V = ω_* F_{u,s}/F_{s,s+u} = ω_* L_V/(m L_U).  Hence Ψ_U Ψ_V = 1/m.
The multiplier does not depend on the length up to a sign, so that 𝔇Ψ_V = -𝔇Ψ_U + o(1), and by (6.1) the available positions of
both terminal types have the density T_J per rL.  A point x is a position of both types if and only if it is a position of one
of them and m(x)/|m(x)| = 1.

Main results.
- `Har.mult`, `Har.h_cycle`: the multiplier (eq:multiplier) and h_{i+s} = m h_i.
- `Har.PsiV`, `Har.psiV_eq`, `Har.psiT_mul_psiV`: the function Ψ_V, its form as a quotient of two arcs, and Ψ_U Ψ_V = 1/m.
- `Har.DD_mult`, `Har.DD_psiV`: 𝔇m → 0 uniformly on [x₁,x₂], and 𝔇Ψ_V = -𝔇Ψ_U - 𝔇m.
- `Pairs.density_terminal`: the density and the spacing of the positions of U and V.
- `Har.omega_eq`, `Har.phase_neg`: ω_* = (-1)^{pn} (3.11), and the other sign shifts the phase by half a spacing.
- `Pairs.shared_iff`, `Pairs.shared_res`: the common positions of U and V; at resonance the two types have the same positions.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Har
open Seg Lim Ang Plane

/-! ### The multiplier -/

/-- The multiplier (eq:multiplier) of 02_spectrum.tex:169-177 at α = p/s: m = (-1)^{pL} 𝔱^{-s} for periodic chains and
m = ∏_{j<s} B(u_j)/B(-u_j), u_j = w/2 + jη, for open chains, where (-1)^{2pL} = 1. -/
def mult (e : Ends) (η : ℂ) (L : ℕ) (p : ℤ) (s : ℕ) (w : ℂ) : ℂ :=
  ((-1) ^ (e.r * L)) ^ p * Ang.Edge.fac Complex.sinh Complex.cosh η e s w

theorem mult_per (tw : ℂ) (h : tw ≠ 0) (η : ℂ) (L : ℕ) (p : ℤ) (s : ℕ) (w : ℂ) :
    mult (.per tw h) η L p s w = ((-1) ^ L) ^ p * (tw ^ s)⁻¹ := by
  change ((-1) ^ (1 * L)) ^ p * (tw ^ s)⁻¹ = _
  rw [one_mul]

theorem mult_op (gm gp : ℝ) (η : ℂ) (L : ℕ) (p : ℤ) (s : ℕ) (w : ℂ) :
    mult (.op gm gp) η L p s w = ∏ j ∈ Finset.range s, BEnd Complex.sinh Complex.cosh η gm gp (w/2 + j*η) /
      BEnd Complex.sinh Complex.cosh η gm gp (-(w/2 + j*η)) := by
  change ((-1) ^ (2 * L)) ^ p * rEnd Complex.sinh Complex.cosh η gm gp s w = _
  rw [(even_two_mul L).neg_one_pow, one_zpow, one_mul]; rfl

/-- The edge factors under w ↦ w + 2πi. -/
theorem h_two_pi (e : Ends) (t : ℝ) (L l : ℕ) (w : ℂ) :
    e.h Complex.sinh Complex.cosh ((t : ℝ) * Complex.I) L l (w + (2 * π : ℝ) * Complex.I) =
      (-1) ^ (e.r * L) * e.h Complex.sinh Complex.cosh ((t : ℝ) * Complex.I) L l w := by
  have e3 : ∀ l : ℕ, (w + (2 * π : ℝ) * Complex.I)/2 + l * ((t : ℝ) * Complex.I) =
      (w/2 + l * ((t : ℝ) * Complex.I)) + π * Complex.I := fun l => by push_cast; ring
  cases e with
  | per tw h =>
    change (tw ^ l)⁻¹ * _ ^ L = (-1) ^ (1 * L) * ((tw ^ l)⁻¹ * _ ^ L)
    rw [e3, Ang.Edge.sinh_pi, neg_pow, one_mul]; ring
  | op gm gp =>
    have h1 : rEnd Complex.sinh Complex.cosh ((t : ℝ) * Complex.I) gm gp l (w + (2 * π : ℝ) * Complex.I) =
        rEnd Complex.sinh Complex.cosh ((t : ℝ) * Complex.I) gm gp l w := by
      unfold rEnd
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [e3, Ang.Edge.BEnd_pi, Ang.Edge.BEnd_neg_pi]
    change hOpen _ _ _ _ _ _ _ _ = (-1) ^ (2 * L) * hOpen _ _ _ _ _ _ _ _
    unfold hOpen
    rw [h1, e3, Ang.Edge.BEnd_neg_pi, Ang.Edge.sinh_pi, (even_two_mul L).neg_pow, (even_two_mul L).neg_one_pow, one_mul,
      show 2 * (w/2 + l * ((t : ℝ) * Complex.I) + π * Complex.I) =
        2 * (w/2 + l * ((t : ℝ) * Complex.I)) + π * Complex.I + π * Complex.I by ring,
      Ang.Edge.sinh_pi, Ang.Edge.sinh_pi]
    ring

theorem h_zper (e : Ends) (t : ℝ) (L l : ℕ) (p : ℤ) (w : ℂ) :
    e.h Complex.sinh Complex.cosh ((t : ℝ) * Complex.I) L l (w + (p * (2 * π) : ℝ) * Complex.I) =
      ((-1) ^ (e.r * L)) ^ p * e.h Complex.sinh Complex.cosh ((t : ℝ) * Complex.I) L l w := by
  have hne : ((-1 : ℂ) ^ (e.r * L)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  induction p generalizing w with
  | zero => simp
  | succ j ih =>
    rw [show w + ((((j:ℤ) + 1 : ℤ) : ℝ) * (2*π) : ℝ) * Complex.I =
      w + (((j:ℤ) : ℝ) * (2*π) : ℝ) * Complex.I + (2 * π : ℝ) * Complex.I by push_cast; ring, h_two_pi, ih, zpow_add_one₀ hne]
    ring
  | pred j ih =>
    have h8 := h_two_pi e t L l (w + (((-(j:ℤ) - 1 : ℤ) : ℝ) * (2*π) : ℝ) * Complex.I)
    rw [show w + (((-(j:ℤ) - 1 : ℤ) : ℝ) * (2*π) : ℝ) * Complex.I + (2 * π : ℝ) * Complex.I =
      w + (((-(j:ℤ) : ℤ) : ℝ) * (2*π) : ℝ) * Complex.I by push_cast; ring, ih] at h8
    rw [zpow_sub_one₀ hne]
    refine mul_left_cancel₀ hne ?_
    rw [← h8]
    field_simp

/-- h_{i+s} = m h_i at α = p/s (13b_precision.tex:38). -/
theorem h_cycle (e : Ends) {α : ℝ} {p : ℤ} {s : ℕ} (hp : (s:ℝ) * α = p) (L i : ℕ) (w : ℂ) :
    e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (i+s) w =
      mult e ((π*α : ℝ) * Complex.I) L p s w * e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L i w := by
  rw [h_shift e _ _ (π*α) L s i w, show (2 * s * (π*α) : ℝ) = p * (2*π) by linear_combination 2 * π * hp, h_zper]
  unfold mult
  ring

/-! ### Ψ_V -/

/-- The fused sums after a full period: if Q_{l+s} = ςQ_l and h_{l+s} = m h_l, then F_{i+s,j+s} = m F_ij. -/
theorem Fu_cycle {h Q : ℕ → ℂ} {s : ℕ} {ς m : ℂ} (hς : ς ≠ 0) (hQ : ∀ l, Q (l+s) = ς * Q l) (hh : ∀ l, h (l+s) = m * h l)
    (i j : ℕ) : Fu h Q (i+s) (j+s) = m * Fu h Q i j := by
  unfold Fu
  rw [← Finset.sum_Ico_add', hQ, hQ]
  have e1 : ∀ l, Yr h Q (l+s) = m / (ς * ς) * Yr h Q l := fun l => by
    unfold Yr
    rw [show l + s + 1 = l + 1 + s by omega, hQ, hQ, hh]
    by_cases h0 : Q l = 0
    · simp [h0]
    by_cases h1 : Q (l+1) = 0
    · simp [h1]
    field_simp
  simp only [e1, ← Finset.mul_sum]
  field_simp

/-- Ψ_V = ω_* L_V/(m L_U) of the second terminal type, L_U = F_{0,u}, L_V = F_{u,s}, s = u+v. -/
def PsiV (ς : ℂ) (m : ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (u v : ℕ) (w : ℂ) : ℂ := ς * F u (u+v) w / (m w * F 0 u w)

/-- Starting at the edge u: Ψ_V = ω_* F_{u,s}/F_{s,s+u}, the quotient of the arc V from u to s and the next arc from s to s+u, for
the fused sums of (eq:finite). -/
theorem psiV_eq {h Q : ℕ → ℂ} {u v : ℕ} {ς m : ℂ} (hς : ς ≠ 0) (hQ : ∀ l, Q (l+(u+v)) = ς * Q l)
    (hh : ∀ l, h (l+(u+v)) = m * h l) (w : ℂ) :
    PsiV ς (fun _ => m) (fun i j _ => Fu h Q i j) u v w = ς * Fu h Q u (u+v) / Fu h Q (u+v) (u+v+u) := by
  have h1 := Fu_cycle hς hQ hh 0 u
  rw [Nat.zero_add, add_comm u (u+v)] at h1
  unfold PsiV
  rw [h1]

/-- Ψ_U Ψ_V = 1/m (13b_precision.tex:41), since ω_*² = 1. -/
theorem psiT_mul_psiV {ς : ℂ} (hς : ς * ς = 1) {m : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} {u v : ℕ} {w : ℂ} (h1 : F 0 u w ≠ 0)
    (h2 : F u (u+v) w ≠ 0) : PsiT ς F u v w * PsiV ς m F u v w = (m w)⁻¹ := by
  unfold PsiT PsiV
  rw [div_mul_div_comm, show ς * F 0 u w * (ς * F u (u+v) w) = (ς * ς) * (F 0 u w * F u (u+v) w) by ring, hς, one_mul,
    show F u (u+v) w * (m w * F 0 u w) = m w * (F 0 u w * F u (u+v) w) by ring, ← div_div, div_right_comm,
    div_self (mul_ne_zero h1 h2), one_div]

/-! ### The multiplier does not contribute to the limit -/

section Mult
variable {α : ℝ} {p : ℤ} {s : ℕ}

/-- The edge factors are holomorphic and have no zeros where Re w ≠ 0. -/
theorem h_good (e : Ends) (t : ℝ) (L l : ℕ) {U : Set ℂ} (hU0 : ∀ w ∈ U, w.re ≠ 0) :
    DifferentiableOn ℂ (e.h Complex.sinh Complex.cosh ((t : ℝ) * Complex.I) L l) U ∧
      ∀ w ∈ U, e.h Complex.sinh Complex.cosh ((t : ℝ) * Complex.I) L l w ≠ 0 := by
  obtain ⟨g1, g2⟩ := c₀_good e Complex.differentiable_sinh Complex.differentiable_cosh (sinh_eta t)
    (fun w hw => reg_plane (hU0 w hw)) l
  have e1 : e.h Complex.sinh Complex.cosh ((t : ℝ) * Complex.I) L l =
      fun w => e.c₀ Complex.sinh Complex.cosh ((t : ℝ) * Complex.I) l w *
        Complex.sinh (w/2 + l*((t : ℝ) * Complex.I)) ^ (e.r * L) := funext (e.h_eq _ _ _ L l)
  have h2 : Differentiable ℂ fun w : ℂ => Complex.sinh (w/2 + l*((t : ℝ) * Complex.I)) := by fun_prop
  rw [e1]
  exact ⟨g2.fun_mul (h2.differentiableOn.fun_pow _), fun w hw => mul_ne_zero (g1 w hw)
    (pow_ne_zero _ ((reg_plane (hU0 w hw)).s_ne l))⟩

/-- m = h_s/h_0 where Re w ≠ 0. -/
theorem mult_eq (e : Ends) (hp : (s:ℝ) * α = p) (L : ℕ) {w : ℂ} (hw : w.re ≠ 0) :
    mult e ((π*α : ℝ) * Complex.I) L p s w = e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L s w /
      e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L 0 w := by
  have h1 := h_cycle e hp L 0 w
  have h2 := (h_good e (π*α) L 0 (U := {w}) (by rintro _ rfl; exact hw)).2 w rfl
  rw [Nat.zero_add] at h1
  rw [h1, mul_div_cancel_right₀ _ h2]

theorem mult_good (e : Ends) (hp : (s:ℝ) * α = p) (L : ℕ) {U : Set ℂ} (hU0 : ∀ w ∈ U, w.re ≠ 0) :
    DifferentiableOn ℂ (mult e ((π*α : ℝ) * Complex.I) L p s) U ∧ ∀ w ∈ U, mult e ((π*α : ℝ) * Complex.I) L p s w ≠ 0 := by
  obtain ⟨a1, a2⟩ := h_good e (π*α) L s hU0
  obtain ⟨b1, b2⟩ := h_good e (π*α) L 0 hU0
  exact ⟨(a1.fun_div b1 b2).congr fun w hw => mult_eq e hp L (hU0 w hw), fun w hw => by
    rw [mult_eq e hp L (hU0 w hw)]; exact div_ne_zero (a2 w hw) (b2 w hw)⟩

/-- 𝔇m → 0 uniformly on every compact interval [x₁,x₂] - ia at a positive distance from Re w = 0. -/
theorem DD_mult (e : Ends) (hp : (s:ℝ) * α = p) {x₁ x₂ a τ : ℝ} (hτ : 0 < τ) (h0 : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ L : ℕ in atTop, ∀ x ∈ Icc x₁ x₂,
      |DD ((e.r * L : ℕ) : ℝ) (mult e ((π*α : ℝ) * Complex.I) L p s) ((x:ℂ) - a * Complex.I)| < ε := by
  set U := Rect x₁ x₂ a τ with hUdef
  have hU : IsOpen U := Rect_open _ _ _ _
  have hU0 : ∀ w ∈ U, w.re ≠ 0 := fun w hw => h0 w.re hw.1
  have hφ : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hh := fun l => (nlim_h e Complex.differentiable_sinh Complex.differentiable_cosh (sinh_eta (π*α)) hU
    (fun w hw => reg_plane (hU0 w hw)) hφ (fun k => Nat.le_add_left 1 k) l).1
  have hd := (hh s).div (hh 0) hU
  have e0 : (fun w : ℂ => Real.log ‖Complex.sinh (w/2 + s*((π*α : ℝ) * Complex.I))‖ -
      Real.log ‖Complex.sinh (w/2 + (0:ℕ)*((π*α : ℝ) * Complex.I))‖) = fun _ => 0 := funext fun w => by
    rw [edge_Th, edge_Th, show w.im + 2 * s * (π*α) - π = w.im + 2 * ((0:ℕ):ℝ) * (π*α) - π + p * (2*π) by
      push_cast; linear_combination 2 * π * hp, Th_per, sub_self]
  rw [e0] at hd
  have hK : IsCompact ((fun x : ℝ => (x:ℂ) - a * Complex.I) '' Icc x₁ x₂) := isCompact_Icc.image (by fun_prop)
  have hKU : (fun x : ℝ => (x:ℂ) - a * Complex.I) '' Icc x₁ x₂ ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [show ((x:ℂ) - a * Complex.I).re = x by simp]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [show ((x:ℂ) - a * Complex.I).im + a = 0 by simp, abs_zero]; exact hτ
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hd.lim _ hK hKU (π * ε) (mul_pos Real.pi_pos hε))
  filter_upwards [eventually_ge_atTop (k₀ + 1)] with L hL x hx
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  have h1 := hk₀ k (by omega) _ (mem_image_of_mem _ hx)
  rw [deriv_const, sub_zero] at h1
  have hmem : (x:ℂ) - a * Complex.I ∈ U := hKU (mem_image_of_mem _ hx)
  have e1 : deriv (fun y : ℝ => lg ((e.r * (k+1) : ℕ) : ℝ) (mult e ((π*α : ℝ) * Complex.I) (k+1) p s
      ((x:ℂ) - a * Complex.I + y * Complex.I))) 0 = deriv (fun y : ℝ => lg ((e.r * (k+1) : ℕ) : ℝ)
      (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (k+1) s ((x:ℂ) - a * Complex.I + y * Complex.I) /
        e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (k+1) 0 ((x:ℂ) - a * Complex.I + y * Complex.I))) 0 := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [line_mem hU hmem] with y hy
    rw [mult_eq e hp (k+1) (hU0 _ hy)]
  rw [DD_eq, e1, abs_mul, abs_of_pos (inv_pos.2 Real.pi_pos), inv_mul_lt_iff₀ Real.pi_pos]
  exact h1

end Mult

/-! ### The limit of 𝔇Ψ_V -/

/-- Under `ZeroFree` the function Ψ_U of the terminal pair is holomorphic and has no zeros on the rectangle about [x₁,x₂] - ia. -/
theorem psiT_good {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {t : ℝ} {U : Set ℂ} {u v : ℕ} {F : ℕ → ℕ → ℂ → ℂ}
    (hZ : ZeroFree h Q t (arcsT u v) U F) {ς : ℂ} (hς : ς ≠ 0) :
    DifferentiableOn ℂ (PsiT ς F u v) U ∧ ∀ w ∈ U, PsiT ς F u v w ≠ 0 := by
  obtain ⟨a1, b1⟩ := hZ (0, u) (by simp [arcsT])
  obtain ⟨a2, b2⟩ := hZ (u, u+v) (by simp [arcsT])
  exact ⟨((differentiableOn_const ς).fun_mul a1).fun_div a2 fun w hw => (b2 w hw).1,
    fun w hw => div_ne_zero (mul_ne_zero hς (b1 w hw).1) (b2 w hw).1⟩

theorem psiV_good {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {t : ℝ} {U : Set ℂ} {u v : ℕ} {F : ℕ → ℕ → ℂ → ℂ}
    (hZ : ZeroFree h Q t (arcsT u v) U F) {ς : ℂ} (hς : ς ≠ 0) {m : ℂ → ℂ} (hm : DifferentiableOn ℂ m U)
    (hm0 : ∀ w ∈ U, m w ≠ 0) :
    DifferentiableOn ℂ (PsiV ς m F u v) U ∧ ∀ w ∈ U, PsiV ς m F u v w ≠ 0 := by
  obtain ⟨a1, b1⟩ := hZ (0, u) (by simp [arcsT])
  obtain ⟨a2, b2⟩ := hZ (u, u+v) (by simp [arcsT])
  exact ⟨((differentiableOn_const ς).fun_mul a2).fun_div (hm.fun_mul a1) fun w hw => mul_ne_zero (hm0 w hw) (b1 w hw).1,
    fun w hw => div_ne_zero (mul_ne_zero hς (b2 w hw).1) (mul_ne_zero (hm0 w hw) (b1 w hw).1)⟩

/-- 𝔇Ψ_V = -𝔇Ψ_U - 𝔇m. -/
theorem DD_psiV {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {t : ℝ} {U : Set ℂ} (hU : IsOpen U) {u v : ℕ} {F : ℕ → ℕ → ℂ → ℂ}
    (hZ : ZeroFree h Q t (arcsT u v) U F) {ς : ℂ} (hς : ς * ς = 1) {m : ℂ → ℂ} (hm : DifferentiableOn ℂ m U)
    (hm0 : ∀ w ∈ U, m w ≠ 0) (N : ℝ) {w : ℂ} (hw : w ∈ U) :
    DD N (PsiV ς m F u v) w = -DD N (PsiT ς F u v) w - DD N m w := by
  have hς0 : ς ≠ 0 := fun h0 => by rw [h0, zero_mul] at hς; exact zero_ne_one hς
  obtain ⟨a1, a2⟩ := psiT_good hZ hς0
  have d1 := Pairs.log_norm_deriv (a1.differentiableAt (hU.mem_nhds hw)) (a2 w hw)
  have d2 := Pairs.log_norm_deriv (hm.differentiableAt (hU.mem_nhds hw)) (hm0 w hw)
  have e1 : (fun y : ℝ => Real.log ‖PsiV ς m F u v (w + y * Complex.I)‖) =ᶠ[𝓝 0] fun y : ℝ =>
      -Real.log ‖PsiT ς F u v (w + y * Complex.I)‖ - Real.log ‖m (w + y * Complex.I)‖ := by
    filter_upwards [line_mem hU hw] with y hy
    have b1 := ((hZ (0, u) (by simp [arcsT])).2 _ hy).1
    have b2 := ((hZ (u, u+v) (by simp [arcsT])).2 _ hy).1
    have h3 := psiT_mul_psiV hς (m := m) b1 b2
    have h4 := congrArg (fun z : ℂ => Real.log ‖z‖) h3
    simp only [norm_mul, norm_inv] at h4
    rw [Real.log_mul (norm_ne_zero_iff.2 (a2 _ hy)) (norm_ne_zero_iff.2 ((psiV_good hZ hς0 hm hm0).2 _ hy)), Real.log_inv] at h4
    linarith
  unfold DD
  rw [e1.deriv_eq, (d1.fun_neg.fun_sub d2).deriv, d1.deriv, d2.deriv]
  ring

/-! ### The sign ω_* -/

/-- Q(w + 2πi) = (-1)^n Q(w), where n is the number of roots with multiplicity, the roots at the two ends included. -/
theorem Qplane_two_pi {n : ℕ} (r : Fin n → ℂ ⊕ Bool) (w : ℂ) :
    Qplane r (w + (2 * π : ℝ) * Complex.I) = (-1)^n * Qplane r w := by
  have h : ∀ i, facP (w + (2 * π : ℝ) * Complex.I) (r i) = -1 * facP w (r i) := fun i => by
    rcases r i with w' | b
    · change Complex.sinh _ = -1 * Complex.sinh _
      rw [show (w + (2 * π : ℝ) * Complex.I - w')/2 = (w - w')/2 + π * Complex.I by push_cast; ring, Ang.Edge.sinh_pi]
      ring
    · change Complex.exp _ = -1 * Complex.exp _
      cases b
      · rw [Bool.cond_false, show (1:ℂ) * ((w + (2 * π : ℝ) * Complex.I)/2) = 1 * (w/2) + π * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      · rw [Bool.cond_true, show (-1:ℂ) * ((w + (2 * π : ℝ) * Complex.I)/2) = -1 * (w/2) - π * Complex.I by push_cast; ring,
          Complex.exp_sub, Complex.exp_pi_mul_I]
        ring
  unfold Qplane
  simp only [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **ω_* = (-1)^{pn}** (3.11), 04_inversion.tex:266-271 and 13b_precision.tex:37-43: at α = p/s, η = iπα, Q(w + 2sη) = ω_* Q(w).
The number of roots n is M for periodic chains and 2M for open chains, where the sign is one. -/
theorem omega_eq {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {α : ℝ} {p : ℤ} {s : ℕ} (hp : (s:ℝ) * α = p) (w : ℂ) :
    Qplane r (w + (2 * s * (π*α) : ℝ) * Complex.I) = ((-1)^n)^p * Qplane r w := by
  have hne : ((-1 : ℂ)^n) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have key : ∀ (p : ℤ) (w : ℂ), Qplane r (w + (p * (2 * π) : ℝ) * Complex.I) = ((-1)^n)^p * Qplane r w := by
    intro p
    induction p with
    | zero => intro w; simp
    | succ j ih =>
      intro w
      rw [show w + ((((j:ℤ) + 1 : ℤ) : ℝ) * (2*π) : ℝ) * Complex.I =
        w + (((j:ℤ) : ℝ) * (2*π) : ℝ) * Complex.I + (2 * π : ℝ) * Complex.I by push_cast; ring, Qplane_two_pi, ih,
      zpow_add_one₀ hne]
      ring
    | pred j ih =>
      intro w
      have h8 := Qplane_two_pi r (w + (((-(j:ℤ) - 1 : ℤ) : ℝ) * (2*π) : ℝ) * Complex.I)
      rw [show w + (((-(j:ℤ) - 1 : ℤ) : ℝ) * (2*π) : ℝ) * Complex.I + (2 * π : ℝ) * Complex.I =
        w + (((-(j:ℤ) : ℤ) : ℝ) * (2*π) : ℝ) * Complex.I by push_cast; ring, ih] at h8
      rw [zpow_sub_one₀ hne]
      refine mul_left_cancel₀ hne ?_
      rw [← h8]
      field_simp
  rw [show (2 * s * (π*α) : ℝ) = p * (2*π) by linear_combination 2 * π * hp, key]

/-- Q_{l+s} = ω_* Q_l for Q_l = Q(w + (2l-1)η) (13b_precision.tex:38), the premise of `Fu_cycle` and `psiV_eq`. -/
theorem omega_cycle {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {α : ℝ} {p : ℤ} {s : ℕ} (hp : (s:ℝ) * α = p) (w : ℂ) (l : ℕ) :
    Qplane r (w + ((2*((l+s : ℕ):ℝ) - 1) * (π*α) : ℝ) * Complex.I) =
      ((-1)^n)^p * Qplane r (w + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I) := by
  rw [← omega_eq r hp]
  congr 1
  push_cast; ring

/-- ω_*² = 1. -/
theorem omega_sq (n : ℕ) (p : ℤ) : (((-1 : ℂ)^n)^p) * (((-1)^n)^p) = 1 := by
  rw [← mul_zpow, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_zpow]

/-- The other sign shifts the phase by half a spacing (13b_precision.tex:41-43): if Ψ_U = |Ψ_U| exp(2πiP) with the sign ς, then
the function with the sign -ς has the phase P + 1/2. -/
theorem phase_neg {ς : ℂ} {F : ℕ → ℕ → ℂ → ℂ} {u v : ℕ} {w : ℂ} {P : ℝ}
    (h : PsiT ς F u v w = ‖PsiT ς F u v w‖ * Complex.exp (2 * π * Complex.I * P)) :
    PsiT (-ς) F u v w = ‖PsiT (-ς) F u v w‖ * Complex.exp (2 * π * Complex.I * (P + 1/2 : ℝ)) := by
  have e : PsiT (-ς) F u v w = -PsiT ς F u v w := by unfold PsiT; ring
  rw [e, norm_neg]
  conv_lhs => rw [h]
  rw [show 2 * π * Complex.I * ((P + 1/2 : ℝ) : ℂ) = 2 * π * Complex.I * P + π * Complex.I by push_cast; ring, Complex.exp_add,
    Complex.exp_pi_mul_I]
  ring

end XXZ.AnnalsGibbs.TBA.Har

namespace XXZ.AnnalsGibbs.TBA.Pairs
open Har Seg Lim Ang Plane
open Raw (likely)

/-- A property of all large L holds with probability tending to one. -/
theorem fst_likely {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L)) {p : ℕ → Prop} (h : ∀ᶠ L in atTop, p L) :
    ∀ᶠ a : Σ L, Ω L in likely ℙ, p a.1 :=
  (tendsto_natCast_atTop_iff.1 (tendsto_fst_likely ℙ (N := fun L => (L:ℝ)) tendsto_natCast_atTop_atTop)).eventually h

/-- Let x be a position of U.  Then x is a position of V if and only if m(x) = |m(x)| (13b_precision.tex:12-13 and 41), which is
m(x) = 1 where |m(x)| = 1. -/
theorem shared {ς : ℂ} (hς : ς * ς = 1) {m : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} {u v : ℕ} {w : ℂ} (h1 : F 0 u w ≠ 0)
    (h2 : F u (u+v) w ≠ 0) (hm : m w ≠ 0) (hU : PsiT ς F u v w = -‖PsiT ς F u v w‖) :
    PsiV ς m F u v w = -‖PsiV ς m F u v w‖ ↔ m w = ‖m w‖ := by
  have h3 := psiT_mul_psiV hς (m := m) h1 h2
  set A := PsiT ς F u v w
  set B := PsiV ς m F u v w
  have hA : A ≠ 0 := fun h0 => by rw [h0, zero_mul] at h3; exact inv_ne_zero hm h3.symm
  have hB : B ≠ 0 := fun h0 => by rw [h0, mul_zero] at h3; exact inv_ne_zero hm h3.symm
  have h4 : m w = (A * B)⁻¹ := by rw [h3, inv_inv]
  have a0 : (‖A‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hA
  have b0 : (‖B‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hB
  rw [h4, norm_inv, norm_mul]
  push_cast
  rw [inv_inj]
  constructor
  · intro h5
    linear_combination B * hU - (‖A‖ : ℂ) * h5
  · intro h5
    refine mul_left_cancel₀ a0 ?_
    linear_combination B * hU - h5

/-- **The common positions of the two terminal types** (13b_precision.tex:12-13 and 41).  A point x is a position of both types if
and only if it is a position of one of them and m(x) = |m(x)|, which is m(x) = 1 where |m(x)| = 1. -/
theorem shared_iff {ς : ℂ} (hς : ς * ς = 1) {m : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} {u v : ℕ} {w : ℂ} (h1 : F 0 u w ≠ 0)
    (h2 : F u (u+v) w ≠ 0) (hm : m w ≠ 0) :
    (PsiT ς F u v w = -‖PsiT ς F u v w‖ ∧ PsiV ς m F u v w = -‖PsiV ς m F u v w‖) ↔
      (PsiT ς F u v w = -‖PsiT ς F u v w‖ ∨ PsiV ς m F u v w = -‖PsiV ς m F u v w‖) ∧ m w = ‖m w‖ := by
  have key : PsiV ς m F u v w = -‖PsiV ς m F u v w‖ → m w = ‖m w‖ → PsiT ς F u v w = -‖PsiT ς F u v w‖ := fun hV h5 => by
    have h3 := psiT_mul_psiV hς (m := m) h1 h2
    set A := PsiT ς F u v w
    set B := PsiV ς m F u v w
    have hA : A ≠ 0 := fun h0 => by rw [h0, zero_mul] at h3; exact inv_ne_zero hm h3.symm
    have hB : B ≠ 0 := fun h0 => by rw [h0, mul_zero] at h3; exact inv_ne_zero hm h3.symm
    have b0 : (‖B‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hB
    have h4 : m w = (A * B)⁻¹ := by rw [h3, inv_inv]
    rw [h4, norm_inv, norm_mul] at h5
    push_cast at h5
    rw [inv_inj] at h5
    refine mul_right_cancel₀ b0 ?_
    linear_combination A * hV - h5
  constructor
  · rintro ⟨hU, hV⟩
    exact ⟨Or.inl hU, (shared hς h1 h2 hm hU).1 hV⟩
  · rintro ⟨hU | hV, h5⟩
    · exact ⟨hU, (shared hς h1 h2 hm hU).2 h5⟩
    · exact ⟨key hV h5, hV⟩

/-- At resonance, m ≡ 1, the two types have the same positions. -/
theorem shared_res {ς : ℂ} (hς : ς * ς = 1) {m : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} {u v : ℕ} {x₁ x₂ s : ℝ}
    (h : ∀ x ∈ Icc x₁ x₂, F 0 u ((x:ℂ) - s * Complex.I) ≠ 0 ∧ F u (u+v) ((x:ℂ) - s * Complex.I) ≠ 0 ∧
      m ((x:ℂ) - s * Complex.I) = 1) :
    PosPsi (PsiT ς F u v) x₁ x₂ s = PosPsi (PsiV ς m F u v) x₁ x₂ s := by
  ext x
  constructor
  · rintro ⟨hx, h4⟩
    obtain ⟨h1, h2, h3⟩ := h x hx
    exact ⟨hx, ((shared_iff hς h1 h2 (by rw [h3]; exact one_ne_zero)).2 ⟨Or.inl h4, by rw [h3]; simp⟩).2⟩
  · rintro ⟨hx, h4⟩
    obtain ⟨h1, h2, h3⟩ := h x hx
    exact ⟨hx, ((shared_iff hς h1 h2 (by rw [h3]; exact one_ne_zero)).2 ⟨Or.inr h4, by rw [h3]; simp⟩).1⟩

section Prob
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {x₁ x₂ τ : ℝ}

/-- **The density of the available positions of the two terminal types**, α = p/s ≤ 1/2 with a table of J rows, s = u + v
(13b_precision.tex:10-13, 37-43, 60-79 and 87-88).  With probability tending to one the positions of Ψ_U and the positions of
Ψ_V in [x₁,x₂] have distances at least c/(rL), and for both types their number in every interval [a,b] inside [x₁,x₂], divided
by rL, differs from ∫_a^b T_J by at most ε.  Premises: T solves (4.22), (4.23) at (b,z); I_j are functions with the data (3.16),
harmonic in the strip, zero at y = 0 and with the normal derivative πX_j; the roots are invariant under conjugation with
multiplicity; the number of roots divided by rL converges in probability to a constant ν; (3.15); with probability tending to
one the functions F_ij in Ψ_U are holomorphic without zeros near the interval (from Proposition 3.2); (x₁-τ,x₂+τ) does not
contain 0.  ς_L(ω) may be any sign.  The function Ψ_U of the text has ς = ω_* = (-1)^{pn}, see `Har.omega_eq`; the other sign
shifts the phase by half a spacing, `Har.phase_neg`. -/
theorem density_terminal {α : ℝ} {J : ℕ} (hJ : Complete α J) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ J → HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ J → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ J → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp J α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    {p : ℤ} (hp : (((row α J).u + (row α J).v : ℕ) : ℝ) * α = p) {ς : ∀ L, Ω L → ℂ} (hς : ∀ L ω, ς L ω * ς L ω = 1)
    (hτ : 0 < τ) (hx : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      (arcsT (row α J).u (row α J).v) (Rect x₁ x₂ (hgtT α J) τ) (F L ω)}) atTop (𝓝 0)) :
    let m := fun L => mult e ((π*α : ℝ) * Complex.I) L p ((row α J).u + (row α J).v)
    let A := fun L ω => PosPsi (PsiT (ς L ω) (F L ω) (row α J).u (row α J).v) x₁ x₂ (hgtT α J)
    let B := fun L ω => PosPsi (PsiV (ς L ω) (m L) (F L ω) (row α J).u (row α J).v) x₁ x₂ (hgtT α J)
    (∃ c : ℝ, 0 < c ∧
      Tendsto (fun L => P L {ω | ¬ (Sep (A L ω) (c / (e.r * L : ℕ)) ∧ Sep (B L ω) (c / (e.r * L : ℕ)))}) atTop (𝓝 0)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ (HasDens (A L ω) (e.r * L : ℕ) ε (TE α b z J) x₁ x₂ ∧
      HasDens (B L ω) (e.r * L : ℕ) ε (TE α b z J) x₁ x₂)}) atTop (𝓝 0) := by
  intro m A B
  have hL := hJ.isLen
  have hς1 : ∀ L ω, ‖ς L ω‖ = 1 := fun L ω => by
    have h1 := congrArg norm (hς L ω)
    rw [norm_mul, norm_one] at h1
    nlinarith [norm_nonneg (ς L ω)]
  have hς0 : ∀ L ω, ς L ω ≠ 0 := fun L ω h0 => by have := hς1 L ω; rw [h0, norm_zero] at this; exact zero_ne_one this
  set U := Rect x₁ x₂ (hgtT α J) τ with hUd
  have hU : IsOpen U := Rect_open _ _ _ _
  have hU0 : ∀ w ∈ U, w.re ≠ 0 := fun w hw => hx _ hw.1
  have hseg : ∀ x ∈ Icc x₁ x₂, (x:ℂ) - hgtT α J * Complex.I ∈ U := fun x hx' => by
    refine ⟨?_, ?_⟩
    · rw [show ((x:ℂ) - hgtT α J * Complex.I).re = x by simp]; exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    · rw [show ((x:ℂ) - hgtT α J * Complex.I).im + hgtT α J = 0 by simp, abs_zero]; exact hτ
  obtain ⟨a1, a2⟩ := DPsi_terminal P hL b z hI hI0 hId e r hr hν h315 rfl hς1 hτ hx hZ
  have hTc : ContinuousOn (TE α b z J) (Icc x₁ x₂) := (Plane.tot α b z J).fn.continuous.continuousOn
  have hT0 : ∀ x ∈ Icc x₁ x₂, 0 < TE α b z J x := fun x _ =>
    (pos_all hL.pos hL.le_half b z J hJ.one_le (hL.eq_len ▸ le_rfl) x).1
  have hN : Tendsto (fun L => ((e.r * L : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp e.tendsto_rL
  have hZ' : ∀ᶠ a : Σ L, Ω L in likely P, ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1)
      (Qplane (r a.1 a.2)) (π*α) (arcsT (row α J).u (row α J).v) U (F a.1 a.2) := hZ
  have hm := fun L => mult_good e hp L hU0
  -- the type U
  have dU : TendstoUniformlyOn (fun (a : Σ L, Ω L) (x : ℝ) => DD ((e.r * a.1 : ℕ) : ℝ)
      (PsiT (ς a.1 a.2) (F a.1 a.2) (row α J).u (row α J).v) ((x:ℂ) - hgtT α J * Complex.I))
      (fun x => -2 * (row α J).σ * TE α b z J x) (likely P) (Icc x₁ x₂) :=
    unif_likely P (X := fun L ω x => DD ((e.r * L : ℕ) : ℝ) (PsiT (ς L ω) (F L ω) (row α J).u (row α J).v)
      ((x:ℂ) - hgtT α J * Complex.I)) fun η hη => by simpa only [a1, neg_mul] using a2 η hη
  obtain ⟨⟨c₁, hc₁, s₁⟩, d₁⟩ := density_psi (F := likely P) (n := fun a : Σ L, Ω L => ((e.r * a.1 : ℕ) : ℝ))
    (Ψ := fun a => PsiT (ς a.1 a.2) (F a.1 a.2) (row α J).u (row α J).v) hTc hT0 (tendsto_fst_likely P hN)
    (Plane.sg_cases α J) (hZ'.mono fun a ha => ⟨U, hU, (psiT_good ha (hς0 _ _)).1, (psiT_good ha (hς0 _ _)).2, hseg⟩) dU
  -- the type V
  have dV : TendstoUniformlyOn (fun (a : Σ L, Ω L) (x : ℝ) => DD ((e.r * a.1 : ℕ) : ℝ)
      (PsiV (ς a.1 a.2) (m a.1) (F a.1 a.2) (row α J).u (row α J).v) ((x:ℂ) - hgtT α J * Complex.I))
      (fun x => -2 * (-(row α J).σ) * TE α b z J x) (likely P) (Icc x₁ x₂) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
    filter_upwards [hZ', Metric.tendstoUniformlyOn_iff.1 dU (η/2) (half_pos hη),
      fst_likely P (DD_mult e hp (a := hgtT α J) hτ hx (half_pos hη))] with a h1 h2 h3 x hx'
    have h4 := h2 x hx'
    have h5 := h3 x hx'
    rw [Real.dist_eq] at h4 ⊢
    rw [DD_psiV hU h1 (hς _ _) (hm a.1).1 (hm a.1).2 _ (hseg x hx')]
    refine lt_of_le_of_lt (b := |-2 * (row α J).σ * TE α b z J x - DD ((e.r * a.1 : ℕ) : ℝ)
      (PsiT (ς a.1 a.2) (F a.1 a.2) (row α J).u (row α J).v) ((x:ℂ) - hgtT α J * Complex.I)| +
      |DD ((e.r * a.1 : ℕ) : ℝ) (m a.1) ((x:ℂ) - hgtT α J * Complex.I)|) ?_ (by linarith)
    rw [← abs_neg (-2 * (row α J).σ * TE α b z J x - _)]
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1; ring
  obtain ⟨⟨c₂, hc₂, s₂⟩, d₂⟩ := density_psi (F := likely P) (n := fun a : Σ L, Ω L => ((e.r * a.1 : ℕ) : ℝ))
    (Ψ := fun a => PsiV (ς a.1 a.2) (m a.1) (F a.1 a.2) (row α J).u (row α J).v) hTc hT0 (tendsto_fst_likely P hN)
    (by rcases Plane.sg_cases α J with h | h <;> rw [h] <;> simp)
    (hZ'.mono fun a ha => ⟨U, hU, (psiV_good ha (hς0 _ _) (hm a.1).1 (hm a.1).2).1,
      (psiV_good ha (hς0 _ _) (hm a.1).1 (hm a.1).2).2, hseg⟩) dV
  have mono : ∀ {c : ℝ}, min c₁ c₂ ≤ c → ∀ {S : Set ℝ} {L : ℕ}, Sep S (c / (e.r * L : ℕ)) →
      Sep S (min c₁ c₂ / (e.r * L : ℕ)) := fun hc S L h x hx y hy hxy =>
    (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)).trans (h x hx y hy hxy)
  refine ⟨⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩, fun ε hε => ?_⟩
  · have h9 : ∀ᶠ a : Σ L, Ω L in likely P, Sep (A a.1 a.2) (min c₁ c₂ / (e.r * a.1 : ℕ)) ∧
        Sep (B a.1 a.2) (min c₁ c₂ / (e.r * a.1 : ℕ)) :=
      (s₁.and s₂).mono fun a ha => ⟨mono (min_le_left _ _) ha.1, mono (min_le_right _ _) ha.2⟩
    exact h9
  · have h9 : ∀ᶠ a : Σ L, Ω L in likely P, HasDens (A a.1 a.2) (e.r * a.1 : ℕ) ε (TE α b z J) x₁ x₂ ∧
        HasDens (B a.1 a.2) (e.r * a.1 : ℕ) ε (TE α b z J) x₁ x₂ := (d₁ ε hε).and (d₂ ε hε)
    exact h9

end Prob

#print axioms Har.h_cycle
#print axioms Har.psiV_eq
#print axioms Har.psiT_mul_psiV
#print axioms Har.DD_mult
#print axioms shared
#print axioms density_terminal
end XXZ.AnnalsGibbs.TBA.Pairs
end
