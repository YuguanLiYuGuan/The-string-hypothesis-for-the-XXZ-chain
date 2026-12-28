import Bridge.StepsAngleLine
import AnnalsGibbs.ClaudeTBAPsi
import AnnalsGibbs.ClaudeTBAPsiD

/-!
The two middle members of (5.29) for the finite chains with Δ = cos πα, 0 < α ≤ 1/2, and the harmonicity of (5.28)
(13_matching.tex:10-38).

Row r with the lengths u, v, D = u + v, the widths A ≥ c, d = A - c, the sign σ; t_u = π(1-σA) is the exit height; I_n are the
functions (3.16) and X_n(x) = π⁻¹∂_yI_n(x,0).

* `edge_harmonic`: I_{k-i} + I_{j-k} - I_{j-i} of (5.28) is harmonic while the comparison is unchanged, that is for the edges
  π + s with πA < s < π(A+c); the edges π - s follow by conjugation.
* `exitD`: 𝒟(x,t_u+y) by (5.28), with (k-i,j-k) = (u,v) for σy < 0 and (D,v) for σy > 0.
* `row_real`: (4.35) at every point x of the line for the solution of (4.22).
* `exitD_sides`: ∂_y𝒟(x,t_u+y) has limits at y = 0⁺ and y = 0⁻, and their difference is πσ(2C_cX_D - X_u - X_{D+v})(x).
* `jump_members`: (5.29) for all weak limits of the root measures, with all its members.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang
open Axis (Cyl VC mC)
open Smooth (mulS mulC Decay)
open InnerProductSpace (HarmonicOnNhd)
open scoped LogQuad
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed Prescribed)
open Gibbs.Bond (pressure)

variable {α : ℝ}

/-! ### (5.28) is harmonic while the comparison is unchanged -/

/-- **The function (5.28) is harmonic while the comparisons are unchanged** (13_matching.tex:15): for the row r and
w = x + is with πA_r < s < π(A_r+c_r), I_{u_r}(x,s-πA_r) + I_{v_r}(x,s-πc_r) - I_{D_r}(x,s-π(A_r+c_r)) is a harmonic function. -/
theorem edge_harmonic (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ} (hI1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I ((row α j).u + (row α j).v))) {r : ℕ} (h2 : 1 ≤ r)
    (h3 : (r:ℕ∞) ≤ len α) :
    HarmonicOnNhd (fun w : ℂ => I (row α r).u w.re (w.im - π * (row α r).A) + I (row α r).v w.re (w.im - π * (row α r).c) -
      I ((row α r).u + (row α r).v) w.re (w.im - π * ((row α r).A + (row α r).c)))
      {w : ℂ | π * (row α r).A < w.im ∧ w.im < π * ((row α r).A + (row α r).c)} := by
  have hL := isLen_len h0 h1
  have hπ := Real.pi_pos
  obtain ⟨hc, hd, hA, -⟩ := row_data hL h2 h3
  have hπc := mul_pos hπ hc
  have hπd := mul_nonneg hπ.le hd
  have hA' : π * (row α r).A = π * (row α r).c + π * (row α r).d := by rw [hA, mul_add]
  obtain ⟨b1, b2⟩ := mulS_rows h0 h1 b z hI1 hI
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  obtain ⟨hU, hV⟩ := Har.harm_UV hL b z h2 h3
  have key : ∀ {G : ℝ → ℝ → ℝ} {b C : ℝ}, HarmonicOnNhd (fun w : ℂ => G w.re w.im) {w | |w.im| < b} →
      (∀ s, π * (row α (n+1)).A < s → s < π * ((row α (n+1)).A + (row α (n+1)).c) → |s + C| < b) →
      HarmonicOnNhd (fun w : ℂ => G w.re (w.im + C))
        {w : ℂ | π * (row α (n+1)).A < w.im ∧ w.im < π * ((row α (n+1)).A + (row α (n+1)).c)} :=
    fun h k => (Har.harm_height h _).mono fun w hw => k w.im hw.1 hw.2
  have cg : ∀ {G F : ℝ → ℝ → ℝ} {b : ℝ}, (∀ x y, |y| < b → G x y = F x y) →
      HarmonicOnNhd (fun w : ℂ => F w.re w.im) {w | |w.im| < b} → HarmonicOnNhd (fun w : ℂ => G w.re w.im) {w | |w.im| < b} :=
    fun e h w hw => (InnerProductSpace.harmonicAt_congr_nhds (by
      filter_upwards [(isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds hw] with v hv using e _ _ hv)).2 (h w hw)
  have e1 := key (C := -(π * (row α (n+1)).A)) (cg (fun x y hy => congrArg Complex.re ((b2 n h3 x y).1 hy)) hU)
    fun s p1 p2 => by rw [mul_add] at p2; exact abs_lt.2 ⟨by linarith, by linarith⟩
  have e2 := key (C := -(π * (row α (n+1)).c)) (cg (fun x y hy => congrArg Complex.re ((b2 n h3 x y).2 hy)) hV)
    fun s p1 p2 => by rw [mul_add] at p2; exact abs_lt.2 ⟨by linarith, by linarith⟩
  have e3 := key (C := -(π * ((row α (n+1)).A + (row α (n+1)).c))) (hI (n+1) h2 h3).harm
    fun s p1 p2 => by rw [mul_add] at p2 ⊢; exact abs_lt.2 ⟨by linarith, by linarith⟩
  intro w hw
  refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).1 (((e1.add e2).sub e3) w hw)
  simp only [Pi.add_apply, Pi.sub_apply, sub_eq_add_neg, Complex.ofReal_re]

/-! ### The function (5.28) on the two sides of an exit -/

/-- 𝒟(x,t_u+y) = V(x+i(t_u+y-a)) - V(x+i(t_u+y+a)) near the exit t_u of the row r by (5.28) and the table of
13_matching.tex:21-25: the lengths (k-i, j-k) are (u,v) for σy < 0 and (D,v) for σy > 0. -/
def exitD (α : ℝ) (I : ℕ → ℝ → ℝ → ℝ) (r : ℕ) (x y : ℝ) : ℝ :=
  if (row α r).σ * y < 0 then
    I (row α r).u x y + I (row α r).v x (y - (row α r).σ * (π * (row α r).d)) -
      I ((row α r).u + (row α r).v) x (y + (row α r).σ * (π * (row α r).c))
  else I ((row α r).u + (row α r).v) x (y - (row α r).σ * (π * (row α r).c)) +
    I (row α r).v x (y - (row α r).σ * (π * (row α r).d)) - I ((row α r).u + (row α r).v + (row α r).v) x y

/-- One-sided limits of the derivative of a sum of inverse transforms, up to the edges of the strips. -/
theorem side_limit {Φ₁ Φ₂ Φ₃ : ℝ → ℂ} {b₁ b₂ b₃ s₁ s₂ s₃ x : ℝ} {f : ℝ → ℝ} {S : Set ℝ} {l : Filter ℝ} (hS : IsOpen S)
    (hl : S ∈ l) (hl0 : l ≤ 𝓝 0) (h₁ : Decay b₁ Φ₁) (h₂ : Decay b₂ Φ₂) (h₃ : Decay b₃ Φ₃)
    (k : ∀ y ∈ S, |y + s₁| < b₁ ∧ |y + s₂| < b₂ ∧ |y + s₃| < b₃) (e₁ : |s₁| ≤ b₁) (e₂ : |s₂| ≤ b₂) (e₃ : |s₃| ≤ b₃)
    (hf : ∀ y ∈ S, f y = Jf Φ₁ x (y + s₁) + Jf Φ₂ x (y + s₂) - Jf Φ₃ x (y + s₃)) :
    Tendsto (deriv f) l (𝓝 (π * (mulC Φ₁ s₁ x).re + π * (mulC Φ₂ s₂ x).re - π * (mulC Φ₃ s₃ x).re)) := by
  have hd : ∀ y ∈ S, deriv f y = π * (mulC Φ₁ (y + s₁) x).re + π * (mulC Φ₂ (y + s₂) x).re - π * (mulC Φ₃ (y + s₃) x).re :=
    fun y hy => by
      obtain ⟨k1, k2, k3⟩ := k y hy
      have d := (((Jf_deriv h₁ x k1).comp_add_const y s₁).add ((Jf_deriv h₂ x k2).comp_add_const y s₂)).sub
        ((Jf_deriv h₃ x k3).comp_add_const y s₃)
      exact (d.congr_of_eventuallyEq (by filter_upwards [hS.mem_nhds hy] with v hv using hf v hv)).deriv
  have lim : ∀ {Φ : ℝ → ℂ} {b s : ℝ}, Decay b Φ → (∀ y ∈ S, |y + s| < b) → |s| ≤ b →
      Tendsto (fun y => π * (mulC Φ (y + s) x).re) l (𝓝 (π * (mulC Φ s x).re)) := fun {Φ b s} h k1 e => by
    have c := (mulC_re_cont h x s e).tendsto
    have m : Tendsto (fun y : ℝ => y + s) l (𝓝[{y : ℝ | |y| ≤ b}] s) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.mem_of_superset hl fun y hy => (k1 y hy).le⟩
      have h5 : Tendsto (fun y : ℝ => y + s) (𝓝 0) (𝓝 (0 + s)) := (continuous_add_const s).tendsto 0
      rw [zero_add] at h5
      exact h5.mono_left hl0
    exact (c.comp m).const_mul π
  refine (((lim h₁ (fun y hy => (k y hy).1) e₁).add (lim h₂ (fun y hy => (k y hy).2.1) e₂)).sub
    (lim h₃ (fun y hy => (k y hy).2.2) e₃)).congr' ?_
  filter_upwards [hl] with y hy using (hd y hy).symm

section Row
variable (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ} (hI1 : ∀ x y, I 1 x y = 0)
  (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I ((row α j).u + (row α j).v))) {r : ℕ} (h2 : 1 ≤ r)
  (h3 : (r:ℕ∞) < len α)
include h0 h1 hI1 hI h2 h3

/-- The functions I_n for n = u_r, v_r, D_r, D_r + v_r as inverse transforms. -/
theorem I_rows (x : ℝ) : (∀ y, |y| < π * (row α r).c → I (row α r).u x y = Jf (XUh α (hE (len α) α b z) r) x y) ∧
    (∀ y, |y| < π * (row α r).A → I (row α r).v x y = Jf (XVh α (hE (len α) α b z) r) x y) ∧
    (∀ y, |y| < π * (row α r).c → I ((row α r).u + (row α r).v) x y = Jf (XDh α (hE (len α) α b z) r) x y) ∧
    ∀ y, |y| < π * (row α (r+1)).c →
      I ((row α r).u + (row α r).v + (row α r).v) x y = Jf (XDh α (hE (len α) α b z) (r+1)) x y := by
  obtain ⟨b1, b2⟩ := mulS_rows h0 h1 b z hI1 hI
  have h4 := (isLen_len h0 h1).succ_le h3
  have e := next_length α h2
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  refine ⟨fun y hy => congrArg Complex.re ((b2 n h3.le x y).1 hy), fun y hy => congrArg Complex.re ((b2 n h3.le x y).2 hy),
    fun y hy => congrArg Complex.re (b1 (n+1) h2 h3.le x y hy), fun y hy => ?_⟩
  rw [← e]
  exact congrArg Complex.re (b1 (n+1+1) (by omega) h4 x y hy)
/-- 𝒟 for σy < 0 and for σy > 0 as a sum of inverse transforms. -/
theorem exitD_eq (x : ℝ) {y : ℝ} (hy : |y| < π * (row α (r+1)).c) :
    ((row α r).σ * y < 0 → exitD α I r x y = Jf (XUh α (hE (len α) α b z) r) x y +
      Jf (XVh α (hE (len α) α b z) r) x (y - (row α r).σ * (π * (row α r).d)) -
      Jf (XDh α (hE (len α) α b z) r) x (y + (row α r).σ * (π * (row α r).c))) ∧
    (0 < (row α r).σ * y → exitD α I r x y = Jf (XDh α (hE (len α) α b z) r) x (y - (row α r).σ * (π * (row α r).c)) +
      Jf (XVh α (hE (len α) α b z) r) x (y - (row α r).σ * (π * (row α r).d)) -
      Jf (XDh α (hE (len α) α b z) (r+1)) x y) := by
  have hL := isLen_len h0 h1
  have hπ := Real.pi_pos
  obtain ⟨hc, hd, hA, -⟩ := row_data hL h2 h3.le
  obtain ⟨m1, m2⟩ := next_c_le hL r
  have m1' := mul_le_mul_of_nonneg_left m1 hπ.le
  have m2' := mul_le_mul_of_nonneg_left m2 hπ.le
  have hA' : π * (row α r).A = π * (row α r).c + π * (row α r).d := by rw [hA, mul_add]
  have hπc := mul_pos hπ hc
  obtain ⟨a1, a2⟩ := abs_lt.1 hy
  obtain ⟨f1, f2, f3, f4⟩ := I_rows h0 h1 b z hI1 hI h2 h3 x
  unfold exitD
  rcases Plane.sg_cases α r with hσ | hσ <;> rw [hσ] <;> refine ⟨fun h => ?_, fun h => ?_⟩
  all_goals first
    | rw [ite_eq_left h, f1 y (hy.trans_le m1'), f2 _ (abs_lt.2 ⟨by linarith, by linarith⟩),
        f3 _ (abs_lt.2 ⟨by linarith, by linarith⟩)]
    | rw [ite_eq_right h.not_gt, f4 y hy, f2 _ (abs_lt.2 ⟨by linarith, by linarith⟩),
        f3 _ (abs_lt.2 ⟨by linarith, by linarith⟩)]

omit hI1 hI in
/-- **(4.35) on the line** (08_easyplane.tex:379): σ/2(2C_cX_D - X_u - X_{D+v}) = ρ_r at every point x, for the row r of the
solution of (4.22) at (b,z). -/
theorem row_real (x : ℝ) : (row α r).σ / 2 * (2 * (mulC (XDh α (hE (len α) α b z) r) (π * (row α r).c) x).re -
    (mulC (XUh α (hE (len α) α b z) r) 0 x).re - (mulC (XDh α (hE (len α) α b z) (r+1)) 0 x).re) =
    rhoE (len α) α b z r x := by
  have hL := isLen_len h0 h1; have hπ := Real.pi_pos
  have hr := eq_reg hL b z
  have C := eqComp hL b z
  have h4 := hL.succ_le h3
  obtain ⟨hc, -, -, -⟩ := row_data hL h2 h3.le
  have hc' := (row_data hL (show 1 ≤ r+1 by omega) h4).1
  have dD := decD hL hr h2 h3.le
  have dE := decD hL hr (show 1 ≤ r+1 by omega) h4
  obtain ⟨dU, -⟩ := decUV hL hr r h2 h3.le
  have b0 : |(0:ℝ)| ≤ π * (row α r).c := by rw [abs_zero]; positivity
  have b1 : |(0:ℝ)| ≤ π * (row α (r+1)).c := by rw [abs_zero]; positivity
  have b2 : |π * (row α r).c| ≤ π * (row α r).c := (abs_of_pos (mul_pos hπ hc)).le
  have hσ : ((row α r).σ : ℂ) * (row α r).σ = 1 := by exact_mod_cast Plane.sg_sq α r
  have hρ : CI (rhoE (len α) α b z r) := by
    refine ⟨(tot α b z r).fn.continuous.mul (continuous_thE (len α) α b z r), C.int_ρ r h2 h3.le, ‖(tot α b z r).fn‖, fun x => ?_⟩
    have h5 := thE_mem (len α) α b z r x
    have h6 := (tot α b z r).fn.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h6
    change |(tot α b z r).fn x * thE (len α) α b z r x| ≤ _
    rw [abs_mul, abs_of_pos h5.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) h5.2.le).trans h6
  obtain ⟨hi, hx⟩ := fext_comb (G := ft (rhoE (len α) α b z r)) (dec_int dD b2) (dec_int dU b0) (dec_int dE b1) (dec_int dU b0)
    (row α r).σ (-((row α r).σ / 2)) (-((row α r).σ / 2)) 0 fun κ => by
      have j := C.jump_row hL κ h2 h3
      change 2 * ((Real.cosh (π * (row α r).c * κ) : ℝ) : ℂ) * XDh α (hE (len α) α b z) r κ - XUh α (hE (len α) α b z) r κ -
        XDh α (hE (len α) α b z) (r+1) κ = _ at j
      rw [zero_mul, Real.cosh_zero]
      push_cast at j ⊢
      linear_combination (-((row α r).σ : ℂ) / 2) * j - ft (rhoE (len α) α b z r) κ * hσ
  have h7 := hx x
  rw [mulC_fext, mulC_fext, mulC_fext, Smooth.fext_ft hρ hi, Complex.ofReal_re] at h7
  rw [h7]; ring
/-- **The normal derivatives of 𝒟 on the two sides of the exit** (13_matching.tex:26-37).  At every x the function
y ↦ ∂_y𝒟(x,t_u+y) has limits at 0⁺ and 0⁻, and the jump divided by 2π is σ/2(2C_cX_D - X_u - X_{D+v})(x) = ρ_r(x).  Here
X_n(x) = π⁻¹∂_yI_n(x,0), and C_cX_D has the transform cosh(πcκ)X̂_D(κ). -/
theorem exitD_sides : ∃ P M : ℝ → ℝ, ∀ x : ℝ,
    Tendsto (deriv (exitD α I r x)) (𝓝[>] 0) (𝓝 (P x)) ∧ Tendsto (deriv (exitD α I r x)) (𝓝[<] 0) (𝓝 (M x)) ∧
    (P x - M x) / (2*π) = (row α r).σ / 2 * (2 * (mulC (XS α b z r) (π * (row α r).c) x).re -
      deriv (I (row α r).u x) 0 / π - deriv (I ((row α r).u + (row α r).v + (row α r).v) x) 0 / π) ∧
    (row α r).σ / 2 * (2 * (mulC (XS α b z r) (π * (row α r).c) x).re -
      deriv (I (row α r).u x) 0 / π - deriv (I ((row α r).u + (row α r).v + (row α r).v) x) 0 / π) =
      rhoE (len α) α b z r x := by
  have hL := isLen_len h0 h1
  have hπ := Real.pi_pos
  have hr := eq_reg hL b z
  have h4 := hL.succ_le h3
  obtain ⟨hc, hd, hA, -⟩ := row_data hL h2 h3.le
  have hd0 := mul_nonneg hπ.le hd
  have hc' := mul_pos hπ (row_data hL (show 1 ≤ r+1 by omega) h4).1
  have hπc := mul_pos hπ hc
  have hA' : π * (row α r).A = π * (row α r).c + π * (row α r).d := by rw [hA, mul_add]
  obtain ⟨m1, m2⟩ := next_c_le hL r
  have m1' := mul_le_mul_of_nonneg_left m1 hπ.le
  have m2' := mul_le_mul_of_nonneg_left m2 hπ.le
  have dD := decD hL hr h2 h3.le
  have dE := decD hL hr (show 1 ≤ r+1 by omega) h4
  obtain ⟨dU, dV⟩ := decUV hL hr r h2 h3.le
  have hσ := Plane.sg_cases α r
  have hσ2 := Plane.sg_sq α r
  set ΦU := XUh α (hE (len α) α b z) r
  set ΦV := XVh α (hE (len α) α b z) r
  set ΦD := XDh α (hE (len α) α b z) r
  set ΦE := XDh α (hE (len α) α b z) (r+1)
  have eXS : XS α b z r = ΦD := funext fun κ => (XD_congr_le α κ (fun i hi hi' => by
    unfold Ang.hE; rw [hh_of _ _ hi, eq_holes hL b z hi (le_trans (by exact_mod_cast hi') h3.le)]) h2).symm
  have b0 : |(0:ℝ)| < π * (row α r).c := by rw [abs_zero]; exact hπc
  have b1 : |(0:ℝ)| < π * (row α (r+1)).c := by rw [abs_zero]; exact hc'
  have dv : ∀ x, deriv (I (row α r).u x) 0 / π = (mulC ΦU 0 x).re ∧
      deriv (I ((row α r).u + (row α r).v + (row α r).v) x) 0 / π = (mulC ΦE 0 x).re := fun x => by
    obtain ⟨f1, -, -, f4⟩ := I_rows h0 h1 b z hI1 hI h2 h3 x
    have n : ∀ {b : ℝ}, 0 < b → ∀ᶠ y : ℝ in 𝓝 0, |y| < b := fun {b} hb =>
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by change |(0:ℝ)| < b; rwa [abs_zero])
    have g1 := (Jf_deriv dU x b0).congr_of_eventuallyEq (f₁ := I (row α r).u x) ((n hπc).mono fun y hy => f1 y hy)
    have g4 := (Jf_deriv dE x b1).congr_of_eventuallyEq (f₁ := I ((row α r).u + (row α r).v + (row α r).v) x)
      ((n hc').mono fun y hy => f4 y hy)
    rw [g1.deriv, g4.deriv]
    exact ⟨mul_div_cancel_left₀ _ hπ.ne', mul_div_cancel_left₀ _ hπ.ne'⟩
  have hreal := row_real h0 h1 b z h2 h3
  have mn : ∀ (Φ : ℝ → ℂ) (y x : ℝ), (mulC Φ (-y) x).re = (mulC Φ y x).re := fun Φ y x => by rw [mulC_neg]
  have R : Ioo 0 (π * (row α (r+1)).c) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT hc'
  have L : Ioo (-(π * (row α (r+1)).c)) 0 ∈ 𝓝[<] (0:ℝ) := Ioo_mem_nhdsLT (by linarith)
  have hR0 : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hL0 : 𝓝[<] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have q1 : |π * (row α r).c| ≤ π * (row α r).c := (abs_of_pos hπc).le
  have q2 : |π * (row α r).d| ≤ π * (row α r).A := by rw [abs_of_nonneg hd0]; linarith
  have q3 : |-(π * (row α r).c)| ≤ π * (row α r).c := by rw [abs_neg]; exact q1
  have q4 : |-(π * (row α r).d)| ≤ π * (row α r).A := by rw [abs_neg]; exact q2
  rcases hσ with hσ | hσ
  · refine ⟨fun x => π * (mulC ΦD (-(π * (row α r).c)) x).re + π * (mulC ΦV (-(π * (row α r).d)) x).re - π * (mulC ΦE 0 x).re,
      fun x => π * (mulC ΦU 0 x).re + π * (mulC ΦV (-(π * (row α r).d)) x).re - π * (mulC ΦD (π * (row α r).c) x).re,
      fun x => ⟨?_, ?_, ?_, ?_⟩⟩
    · refine side_limit isOpen_Ioo R hR0 dD dV dE (fun y hy => by
        refine ⟨abs_lt.2 ?_, abs_lt.2 ?_, abs_lt.2 ?_⟩ <;> constructor <;> linarith [hy.1, hy.2]) q3 q4 b1.le
        fun y hy => ?_
      have h5 := (exitD_eq h0 h1 b z hI1 hI h2 h3 x (abs_lt.2 ⟨by linarith [hy.1], hy.2⟩)).2 (by rw [hσ, one_mul]; exact hy.1)
      rw [h5, hσ, one_mul, one_mul, add_zero]; rfl
    · refine side_limit isOpen_Ioo L hL0 dU dV dD (fun y hy => by
        refine ⟨abs_lt.2 ?_, abs_lt.2 ?_, abs_lt.2 ?_⟩ <;> constructor <;> linarith [hy.1, hy.2]) b0.le q4 q1
        fun y hy => ?_
      have h5 := (exitD_eq h0 h1 b z hI1 hI h2 h3 x (abs_lt.2 ⟨hy.1, by linarith [hy.2]⟩)).1 (by rw [hσ, one_mul]; exact hy.2)
      rw [h5, hσ, one_mul, one_mul, add_zero]; rfl
    · beta_reduce; rw [(dv x).1, (dv x).2, eXS, hσ, mn]; field_simp; ring
    · rw [(dv x).1, (dv x).2, eXS]; exact hreal x
  · refine ⟨fun x => π * (mulC ΦU 0 x).re + π * (mulC ΦV (π * (row α r).d) x).re - π * (mulC ΦD (-(π * (row α r).c)) x).re,
      fun x => π * (mulC ΦD (π * (row α r).c) x).re + π * (mulC ΦV (π * (row α r).d) x).re - π * (mulC ΦE 0 x).re,
      fun x => ⟨?_, ?_, ?_, ?_⟩⟩
    · refine side_limit isOpen_Ioo R hR0 dU dV dD (fun y hy => by
        refine ⟨abs_lt.2 ?_, abs_lt.2 ?_, abs_lt.2 ?_⟩ <;> constructor <;> linarith [hy.1, hy.2]) b0.le q2 q3
        fun y hy => ?_
      have h5 := (exitD_eq h0 h1 b z hI1 hI h2 h3 x (abs_lt.2 ⟨by linarith [hy.1], hy.2⟩)).1 (by rw [hσ]; linarith [hy.1])
      rw [h5, hσ, neg_one_mul, neg_one_mul, sub_neg_eq_add, add_zero]
    · refine side_limit isOpen_Ioo L hL0 dD dV dE (fun y hy => by
        refine ⟨abs_lt.2 ?_, abs_lt.2 ?_, abs_lt.2 ?_⟩ <;> constructor <;> linarith [hy.1, hy.2]) q1 q2 b1.le
        fun y hy => ?_
      have h5 := (exitD_eq h0 h1 b z hI1 hI h2 h3 x (abs_lt.2 ⟨hy.1, by linarith [hy.2]⟩)).2 (by rw [hσ]; linarith [hy.2])
      rw [h5, hσ, neg_one_mul, neg_one_mul, sub_neg_eq_add, sub_neg_eq_add, add_zero]
    · beta_reduce; rw [(dv x).1, (dv x).2, eXS, hσ, mn]; field_simp; ring
    · rw [(dv x).1, (dv x).2, eXS]; exact hreal x
end Row

/-- **𝒟 near the exits** (13_matching.tex:10-32).  If the potential V of μ satisfies (5.3) in all rows, then at almost every point
V(x+i(t_r+y-a)) - V(x+i(t_r+y+a)) = 𝒟(x,t_r+y) for 0 < |y| < πc_{r+1} and all rows r with a successor: (5.3) is subtracted on the
three segments with the lengths (u,v,D) for σy < 0 and (D,v,D+v) for σy > 0. -/
theorem exit_ae (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ} (hI1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I ((row α j).u + (row α j).v))) {μ : Measure Cyl}
    (hD : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DRow α (hE (len α) α b z) μ j) :
    ∀ᵐ p : ℝ × ℝ, ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) < len α → p.2 ≠ 0 → |p.2| < π * (row α (r+1)).c →
      VC μ ((tU α r + p.2 - π*α : ℝ) : Circ) p.1 - VC μ ((tU α r + p.2 + π*α : ℝ) : Circ) p.1 = exitD α I r p.1 p.2 := by
  have hL := isLen_len h0 h1
  have hπ := Real.pi_pos
  rw [ae_all_iff]
  intro r
  by_cases h23 : 1 ≤ r ∧ (r:ℕ∞) < len α
  swap
  · exact Eventually.of_forall fun p h2 h3 => absurd ⟨h2, h3⟩ h23
  obtain ⟨h2, h3⟩ := h23
  have h4 := hL.succ_le h3
  obtain ⟨hc, hd, hA, -⟩ := row_data hL h2 h3.le
  obtain ⟨m1, m2⟩ := next_c_le hL r
  have m1' := mul_le_mul_of_nonneg_left m1 hπ.le
  have m2' := mul_le_mul_of_nonneg_left m2 hπ.le
  have hA' : π * (row α r).A = π * (row α r).c + π * (row α r).d := by rw [hA, mul_add]
  have hU : URow α (hE (len α) α b z) μ r := by
    have h5 := uRow hL hD (r-1)
    rw [Nat.sub_add_cancel h2] at h5
    exact h5 h3.le
  have hθ : ∀ y a : ℝ, VC μ ((tU α r + y + a : ℝ) : Circ) = VP μ (y - (row α r).σ * π * (row α r).A + a) := fun y a => by
    unfold VP tU
    congr 2; ring
  have hn := (Har.next_D α h2).2
  have dr := (hD r h2 h3.le).eD
  filter_upwards [hU.eU, ae_sh (-((row α r).σ * (π * (row α r).d))) hU.eV, ae_sh ((row α r).σ * (π * (row α r).c)) dr,
    ae_sh (-((row α r).σ * (π * (row α r).c))) dr, (hD (r+1) (by omega) h4).eD] with p k1 k2 k3 k4 k5 _ _ h6 h7
  have g1 := hθ p.2 (-(π*α))
  rw [← sub_eq_add_neg] at g1
  rw [g1, hθ p.2 (π*α)]
  obtain ⟨a1, a2⟩ := abs_lt.1 h7
  have hσ := Plane.sg_cases α r
  obtain ⟨e1, e2⟩ := exitD_eq h0 h1 b z hI1 hI h2 h3 p.1 h7
  have w2 : |p.2 + -((row α r).σ * (π * (row α r).d))| < π * (row α r).A := by
    rcases hσ with e | e <;> rw [e] <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
  have re : ∀ {u : ℝ} {w : ℂ}, (u : ℂ) = w → u = w.re := fun {u w} h => by rw [← h, Complex.ofReal_re]
  have j2 := re (k2 w2)
  rcases lt_or_gt_of_ne (show (row α r).σ * p.2 ≠ 0 from
    mul_ne_zero (by rcases hσ with e | e <;> rw [e] <;> norm_num) h6) with hs | hs
  · have w3 : |p.2 + (row α r).σ * (π * (row α r).c)| < π * (row α r).c := by
      rcases hσ with e | e <;> rw [e] at hs ⊢ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
    have j1 := re (k1 (h7.trans_le m1'))
    have j3 := re (k3 w3)
    rw [e1 hs]
    unfold Jf
    rw [sub_eq_add_neg p.2 ((row α r).σ * (π * (row α r).d)), ← j1, ← j2, ← j3, hA]
    ring_nf
  · have w4 : |p.2 + -((row α r).σ * (π * (row α r).c))| < π * (row α r).c := by
      rcases hσ with e | e <;> rw [e] at hs ⊢ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
    have j4 := re (k4 w4)
    have j5 := re (k5 h7)
    rw [e2 hs]
    unfold Jf
    rw [sub_eq_add_neg p.2 ((row α r).σ * (π * (row α r).d)), sub_eq_add_neg p.2 ((row α r).σ * (π * (row α r).c)), ← j2, ← j4,
      ← j5, hn, hA]
    ring_nf

section Chain
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L) (hν : 0 < ν)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) (hν' : ν < 1)
include hF hr h0 h1 hm hν hn hz hν'

/-- **(5.29) for the finite chains, with all its members** (13_matching.tex:17-38), at irrational and at rational angles.  Let I_n
be the functions (3.16), μ a weak limit of the root measures, V its potential, and let r be a row with a successor, with the exit
t_r = π(1-σA).  Then 𝒟(x,t_r+y) = V(x+i(t_r+y-a)) - V(x+i(t_r+y+a)) is the function `exitD` of (5.28) at almost every point with
0 < |y| < πc_{r+1}; at every x its derivative ∂_y𝒟(x,t_r+y) has limits P(x) at y = 0⁺ and M(x) at y = 0⁻; and

  μ_{t_r-a} - μ_{t_r+a} = (P - M)/2π dx = σ/2 (2C_cX_D - X_u - X_{D+v}) dx = ρ_r dx,

where X_n(x) = π⁻¹∂_yI_n(x,0) and C_cX_D has the transform cosh(πcκ)X̂_D(κ).  The second and the third equality hold at
every x. -/
theorem jump_members {I : ℕ → ℝ → ℝ → ℝ} (hI1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I ((row α j).u + (row α j).v))) :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
      (∀ᵐ p : ℝ × ℝ, ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) < len α → p.2 ≠ 0 → |p.2| < π * (row α (r+1)).c →
        VC μ ((tU α r + p.2 - π*α : ℝ) : Circ) p.1 - VC μ ((tU α r + p.2 + π*α : ℝ) : Circ) p.1 = exitD α I r p.1 p.2) ∧
      ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) < len α → ∃ P M : ℝ → ℝ,
        lineM (mC μ) ((tU α r - π*α : ℝ) : Circ) =
          lineM (mC μ) ((tU α r + π*α : ℝ) : Circ) + Plane.dens (fun x => (P x - M x) / (2*π)) ∧
        ∀ x : ℝ, Tendsto (deriv (exitD α I r x)) (𝓝[>] 0) (𝓝 (P x)) ∧
          Tendsto (deriv (exitD α I r x)) (𝓝[<] 0) (𝓝 (M x)) ∧
          (P x - M x) / (2*π) = (row α r).σ / 2 * (2 * (mulC (XS α b z r) (π * (row α r).c) x).re -
            deriv (I (row α r).u x) 0 / π - deriv (I ((row α r).u + (row α r).v + (row α r).v) x) 0 / π) ∧
          (row α r).σ / 2 * (2 * (mulC (XS α b z r) (π * (row α r).c) x).re -
            deriv (I (row α r).u x) 0 / π - deriv (I ((row α r).u + (row α r).v + (row α r).v) x) 0 / π) =
            rhoE (len α) α b z r x :=
  weak_rows hF hr h0 h1 hm hν hn hz hν' fun μ _ hμ _ hD => by
    have hL := isLen_len h0 h1
    refine ⟨exit_ae h0 h1 b z hI1 hI hD, fun r h2 h3 => ?_⟩
    obtain ⟨P, M, h⟩ := exitD_sides h0 h1 b z hI1 hI h2 h3
    refine ⟨P, M, ?_, h⟩
    rw [show (fun x => (P x - M x) / (2*π)) = rhoE (len α) α b z r from
      funext fun x => (h x).2.2.1.trans (h x).2.2.2]
    exact (line_jump hL (eqComp hL b z) hD hμ h2 h3).1
end Chain

#print axioms edge_harmonic
#print axioms I_rows
#print axioms exitD_eq
#print axioms row_real
#print axioms exitD_sides
#print axioms exit_ae
#print axioms jump_members
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
