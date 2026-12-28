import Original56.Corner
import Original56.PlaneLaw
import Original56.EndLaw
import AnnalsGibbs.ClaudeTBATieP
import AnnalsGibbs.ClaudeTBAPsiD
import AnnalsGibbs.ClaudeTBAGapC7

/-!
The rows of the table at a tie for Δ = cos πα, 0 < α ≤ 1/2 (13b_precision.tex:91-102, 136-150).

μ is a measure on the cylinder whose potential V satisfies (5.3) in all rows (`DRow`), with the hole functions H.  Heights are
offsets from π, a = πα, and 𝒟(x,s) = V(x+i(s-a)) - V(x+i(s+a)) is `DP`.  Row r has the widths A = c+d and c and the sign σ.

* `psO_ae`, `psT_ae`: 𝓛_{πσA+y} - 𝓛_{-πσA+y} is the exponent of |Ψ_U|, for an ordinary row and for the terminal pair.
* `zero_ae`, `top_ae`: 𝒟 at the height zero is -I_2, and at the closest edge π of a rational orbit it is I_{D_J}.
* `across_ae`: the difference of the potentials across the segment from u to u+v.
* `pair_ae`, `pair_sum_ae`: 𝒟 at the exit and at the entrance of the terminal pair; `pair_kink`: the jump of ∂_y𝒟 at this exit
  is 2π(ρ_+-ρ_-).
* `flat_ordinary`, `flat_terminal`: the exponents of |Ψ_U| are harmonic and zero on the real line, with the normal derivatives
  -2πσT_r and -2πσT.
* `dG_next`: the offset σ_r(d_r-c_r) of the end edges ±g' of row r is σ_{r+1}d_{r+1}.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Ang.Tie Har
open Axis (Cyl VC mC)
open Smooth (mulS mulC Decay)

/-- 𝒟(x,π+s) = V(x+i(π+s-a)) - V(x+i(π+s+a)) for the potential of μ. -/
def DP (α : ℝ) (μ : Measure Cyl) (s x : ℝ) : ℝ := VP μ (s - π*α) x - VP μ (s + π*α) x

/-- The difference 𝒟 at the exit t_J of the terminal pair. -/
def exitT (α : ℝ) (H : ℕ → ℝ → ℝ) (J : ℕ) (x y : ℝ) : ℝ :=
  if (row α J).σ * y < 0 then JU α H J x y + JV α H J x y - JD α H J x (y + (row α J).σ * (π * (row α J).c))
  else JD α H J x (y - (row α J).σ * (π * (row α J).c))

section Rows
variable {α : ℝ} {Λ : ℕ∞} {J : ℕ} {H : ℕ → ℝ → ℝ} {μ : Measure Cyl}

/-- The real part of the equation (5.3). -/
theorem re_mulS {a : ℝ} {Φ : ℝ → ℂ} {x y : ℝ} (h : (a:ℂ) = mulS Φ y x) : Jf Φ x y = a := by
  unfold Jf; rw [← h, Complex.ofReal_re]

/-- (5.3) at the lengths u_r and v_r. -/
theorem uRow_at (hL : IsLen α Λ) (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ r) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) :
    URow α H μ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  exact uRow hL hR k h2

/-- |y ± σπd| < πA for |y| < πc. -/
theorem shift_lt (hL : IsLen α Λ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) {y : ℝ} (hy : |y| < π * (row α r).c) :
    |y - (row α r).σ * π * (row α r).d| < π * (row α r).A ∧ |y + (row α r).σ * π * (row α r).d| < π * (row α r).A := by
  obtain ⟨-, hd, hA, -⟩ := row_data hL h1 h2
  have bd : |(row α r).σ * π * (row α r).d| = π * (row α r).d := by
    rw [mul_assoc, sg_abs', abs_of_nonneg (mul_nonneg Real.pi_pos.le hd)]
  constructor
  · refine (abs_sub _ _).trans_lt ?_
    rw [bd, hA, mul_add]; linarith
  · refine (abs_add_le _ _).trans_lt ?_
    rw [bd, hA, mul_add]; linarith

/-- 13b_precision.tex:136-142, ordinary row: 𝓛_{-t'+y} - 𝓛_{t'+y} is the exponent of |Ψ_U|. -/
theorem psO_ae (hL : IsLen α Λ) (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ r) {r : ℕ} (h1 : 1 ≤ r) (h2 : ((r+1:ℕ):ℕ∞) ≤ Λ) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α (r+1)).c →
      LP α μ (π * ((row α r).σ * (row α r).A) + p.2) p.1 - LP α μ (-(π * ((row α r).σ * (row α r).A)) + p.2) p.1 =
        psO α H r p.1 p.2 := by
  have h3 := (lt_of_succ h2).le
  have hU := uRow_at hL hR h1 h3
  have n2 := (next_D α h1).2
  have m1 := mul_le_mul_of_nonneg_left (next_c_le hL r).1 Real.pi_pos.le
  filter_upwards [hU.eU, ae_shift2 ((row α r).σ * π * (row α r).d) hU.eV, ae_shift2 (-((row α r).σ * π * (row α r).d)) hU.eV,
    (hR (r+1) (by omega) h2).eD] with p e1 e2 e3 e4 hy
  obtain ⟨b1, b2⟩ := shift_lt hL h1 h3 (hy.trans_le m1)
  replace e1 := re_mulS (e1 (hy.trans_le m1))
  replace e2 := re_mulS (e2 b1)
  simp only [sub_neg_eq_add] at e3
  replace e3 := re_mulS (e3 b2)
  replace e4 := re_mulS (e4 hy)
  have hd : (row α r).d = (row α r).A - (row α r).c := rfl
  have c : ∀ {s t : ℝ}, s = t → VP μ s p.1 = VP μ t p.1 := fun h => by rw [h]
  unfold psO JU JV JD LP
  rw [e1, e2, e3, e4, n2, hd, add_comm (π * _) p.2, neg_add_eq_sub]
  rw [c (show p.2 - (row α r).σ * π * ((row α r).A - (row α r).c) + (row α r).σ * π * (row α r).c - π*α =
      p.2 - ((row α r).σ * π * ((row α r).A - (row α r).c) - (row α r).σ * π * (row α r).c) - π*α by ring),
    c (show p.2 - (row α r).σ * π * ((row α r).A - (row α r).c) - (row α r).σ * π * (row α r).c + π*α =
      p.2 - π * ((row α r).σ * (row α r).A) + π*α by ring),
    c (show p.2 + (row α r).σ * π * ((row α r).A - (row α r).c) + (row α r).σ * π * (row α r).c - π*α =
      p.2 + π * ((row α r).σ * (row α r).A) - π*α by ring),
    c (show p.2 + (row α r).σ * π * ((row α r).A - (row α r).c) - (row α r).σ * π * (row α r).c + π*α =
      p.2 + ((row α r).σ * π * ((row α r).A - (row α r).c) - (row α r).σ * π * (row α r).c) + π*α by ring),
    c (show p.2 - (row α r).σ * π * (row α r).A - π*α = p.2 - π * ((row α r).σ * (row α r).A) - π*α by ring),
    c (show p.2 + (row α r).σ * π * (row α r).A + π*α = p.2 + π * ((row α r).σ * (row α r).A) + π*α by ring)]
  ring

/-- 13b_precision.tex:141, terminal case. -/
theorem psT_ae (hJ : Complete α J) (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ (J:ℕ∞) → DRow α H μ r) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c →
      LP α μ (π * ((row α J).σ * (row α J).A) + p.2) p.1 - LP α μ (-(π * ((row α J).σ * (row α J).A)) + p.2) p.1 =
        psT α H J p.1 p.2 := by
  have hU := uRow_at hJ.isLen hR hJ.one_le le_rfl
  have hA : (row α J).A = (row α J).c := by rw [(row_data hJ.isLen hJ.one_le le_rfl).2.2.1, hJ.d_last, add_zero]
  filter_upwards [hU.eU, hU.eV] with p e1 e2 hy
  replace e1 := re_mulS (e1 hy)
  replace e2 := re_mulS (e2 (by rwa [hA]))
  have c : ∀ {s t : ℝ}, s = t → VP μ s p.1 = VP μ t p.1 := fun h => by rw [h]
  unfold psT JU JV LP
  rw [e1, e2, hA, add_comm (π * _) p.2, neg_add_eq_sub]
  rw [c (show p.2 - (row α J).σ * π * (row α J).c - π*α = p.2 - π * ((row α J).σ * (row α J).c) - π*α by ring),
    c (show p.2 + (row α J).σ * π * (row α J).c + π*α = p.2 + π * ((row α J).σ * (row α J).c) + π*α by ring),
    c (show p.2 - (row α J).σ * π * (row α J).c + π*α = p.2 - π * ((row α J).σ * (row α J).c) + π*α by ring),
    c (show p.2 + (row α J).σ * π * (row α J).c - π*α = p.2 + π * ((row α J).σ * (row α J).c) - π*α by ring)]
  ring

/-- 13b_precision.tex:99: 𝒟 at the height zero is -I_2. -/
theorem zero_ae (hL : IsLen α Λ) (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ r) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * α → DP α μ (p.2 - π) p.1 = -JD α H 1 p.1 p.2 := by
  have h1 : ((1:ℕ):ℕ∞) ≤ Λ := by
    have h := hL.last 0
    rcases Λ with _ | n
    · exact le_top
    · rcases n with _ | n
      · exact absurd (h rfl).1 (by norm_num)
      · exact Nat.cast_le (α := ℕ∞).2 (Nat.le_add_left 1 n)
  filter_upwards [(hR 1 le_rfl h1).eD] with p e hy
  replace e := re_mulS (e hy)
  unfold DP JD
  rw [e]
  have hd : (row α 1).d = 1 - α - α := rfl
  have hs : (row α 1).σ = 1 := rfl
  rw [hd, hs, show p.2 - 1 * π * (1 - α - α) - π*α = p.2 - π + π*α by ring,
    VP_per μ (s := p.2 - π - π*α) (s' := p.2 + 1 * π * (1 - α - α) + π*α) 1 (by push_cast; ring)]
  ring

/-- 13b_precision.tex:101-102: 𝒟 at the closest edge π of a rational orbit, the difference of the two formulas (5.27). -/
theorem top_ae (hJ : Complete α J) (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ (J:ℕ∞) → DRow α H μ r) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c → DP α μ p.2 p.1 = JD α H J p.1 p.2 := by
  filter_upwards [(hR J hJ.one_le le_rfl).eD] with p e hy
  replace e := re_mulS (e hy)
  unfold DP JD
  rw [e, hJ.d_last, mul_zero, sub_zero, add_zero]

/-- 13b_precision.tex:148-150: the difference across the segment from u to u+v, V(g'-a+y) - V(t'+a+y). -/
theorem across_ae (hL : IsLen α Λ) (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ r) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c →
      VP μ (p.2 - (row α r).σ * π * (row α r).d + (row α r).σ * π * (row α r).c - π*α) p.1 -
        VP μ (p.2 - (row α r).σ * π * (row α r).d - (row α r).σ * π * (row α r).c + π*α) p.1 =
          JV α H r p.1 (p.2 - (row α r).σ * π * (row α r).d) := by
  filter_upwards [ae_shift2 ((row α r).σ * π * (row α r).d) (uRow_at hL hR h1 h2).eV] with p e hy
  exact (re_mulS (e (shift_lt hL h1 h2 hy).1)).symm

/-- 13_matching.tex:41-62: 𝒟 at the exit of the terminal pair. -/
theorem pair_ae (hJ : Complete α J) (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ (J:ℕ∞) → DRow α H μ r) :
    ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 → |p.2| < π * (row α J).c →
      DP α μ (p.2 - (row α J).σ * π * (row α J).A) p.1 = exitT α H J p.1 p.2 := by
  have hU := uRow_at hJ.isLen hR hJ.one_le le_rfl
  have hD := (hR J hJ.one_le le_rfl).eD
  have hA : (row α J).A = (row α J).c := by rw [(row_data hJ.isLen hJ.one_le le_rfl).2.2.1, hJ.d_last, add_zero]
  have hσ := Plane.sg_cases α J
  filter_upwards [hU.eU, hU.eV, ae_shift2 (-((row α J).σ * (π * (row α J).c))) hD,
    ae_shift2 ((row α J).σ * (π * (row α J).c)) hD] with p e1 e2 e3 e4 h0 hy
  replace e1 := re_mulS (e1 hy)
  replace e2 := re_mulS (e2 (by rwa [hA]))
  simp only [sub_neg_eq_add, hJ.d_last, mul_zero, sub_zero, add_zero] at e3 e4
  have h7 : (row α J).σ * p.2 ≠ 0 := mul_ne_zero (by rcases hσ with h | h <;> rw [h] <;> norm_num) h0
  obtain ⟨b1, b2⟩ := abs_lt.1 hy
  have c : ∀ {s t : ℝ}, s = t → VP μ s p.1 = VP μ t p.1 := fun h => by rw [h]
  unfold exitT JU JV JD DP
  rcases lt_or_gt_of_ne h7 with h8 | h8
  · replace e3 := re_mulS (e3 (by
      rcases hσ with h | h <;> rw [h] at h8 ⊢ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩))
    rw [ite_eq_left h8, e1, e2, e3, hA,
      c (show p.2 + (row α J).σ * (π * (row α J).c) - π*α = p.2 + (row α J).σ * π * (row α J).c - π*α by ring),
      c (show p.2 + (row α J).σ * (π * (row α J).c) + π*α = p.2 + (row α J).σ * π * (row α J).c + π*α by ring)]
    ring
  · replace e4 := re_mulS (e4 (by
      rcases hσ with h | h <;> rw [h] at h8 ⊢ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩))
    rw [ite_eq_right (not_lt.2 h8.le), e4, hA, ← mul_assoc]

/-- The sum of 𝒟 at the exit and at the entrance of the terminal pair is I_u + I_v. -/
theorem pair_sum_ae (hJ : Complete α J) (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ (J:ℕ∞) → DRow α H μ r) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c →
      DP α μ (p.2 - (row α J).σ * π * (row α J).A) p.1 + DP α μ (p.2 + (row α J).σ * π * (row α J).A) p.1 =
        JU α H J p.1 p.2 + JV α H J p.1 p.2 := by
  have hU := uRow_at hJ.isLen hR hJ.one_le le_rfl
  have hA : (row α J).A = (row α J).c := by rw [(row_data hJ.isLen hJ.one_le le_rfl).2.2.1, hJ.d_last, add_zero]
  filter_upwards [hU.eU, hU.eV] with p e1 e2 hy
  replace e1 := re_mulS (e1 hy)
  replace e2 := re_mulS (e2 (by rwa [hA]))
  unfold DP JU JV
  rw [e1, e2, hA]
  ring
end Rows

section Equilibrium
variable {α : ℝ} {Λ : ℕ∞} {J : ℕ}

/-- (5.30) as a kink of 𝒟: the jump of the normal derivative at the exit of the terminal pair is 2π(ρ_+-ρ_-). -/
theorem pair_kink (hJ : Complete α J) (b z : ℝ) :
    ∃ f : ℂ → ℝ, Kink (π * (row α J).c) f (fun x => rhoE J α b z J x - tauE J α b z x) ∧
      ∀ x y : ℝ, y ≠ 0 → |y| < π * (row α J).c → f (pt x y) = exitT α (Ang.hE J α b z) J x y := by
  have hL := hJ.isLen
  have hr := eq_reg hL b z
  have h1 := hJ.one_le
  obtain ⟨hc, -, hA, -⟩ := row_data hL h1 le_rfl
  rw [hJ.d_last, add_zero] at hA
  have hπc := mul_pos Real.pi_pos hc
  obtain ⟨dU, dV⟩ := decUV hL hr J h1 le_rfl
  obtain ⟨hU, hV⟩ := harm_UV hL b z h1 le_rfl
  rw [hA] at dV hV
  have wU := wall_of_decay hπc dU hU
  have wV := wall_of_decay hπc dV hV
  have wD := wall_of_decay hπc (decD hL hr h1 le_rfl) (exists_I hL b z h1 le_rfl).1
  have hσ := Plane.sg_cases α J
  obtain ⟨f, hf, he⟩ := edge_kink_sign hπc le_rfl wU.toMid wD wV.toMid (fun x y _ => Jf_odd _ x y) hσ
  have hj : (fun x => (row α J).σ / 2 * (2 * (mulC (XDh α (Ang.hE J α b z) J) (π * (row α J).c) x).re -
      (mulC (XUh α (Ang.hE J α b z) J) 0 x).re - (mulC (XVh α (Ang.hE J α b z) J) 0 x).re) + 0) =
      fun x => rhoE J α b z J x - tauE J α b z x := funext fun x => by
    obtain ⟨e1, e2⟩ := X_endrow hJ b z x
    have e3 : Ang.hE J α b z J x = TE α b z J x - rhoE J α b z J x + tauE J α b z x := by
      unfold Ang.hE Plane.holes; rw [ite_eq_left rfl]
    linear_combination e1 - e2 - e3
  refine ⟨_, hj ▸ hf.add hπc (kink_of_harm hπc hV), fun x y h5 h6 => ?_⟩
  show f (pt x y) + Jf (XVh α (Ang.hE J α b z) J) (pt x y).re (pt x y).im = _
  rw [he x y h5 h6, pt_re, pt_im]
  unfold exitT JU JV JD
  split_ifs <;> ring

/-- log|sinh| near a real point x₀ ≠ 0. -/
theorem harm_Th_at {x₀ : ℝ} (hx : x₀ ≠ 0) (C : ℝ) : HarmonicAt (fun w : ℂ => Th w.re (w.im + C)) (x₀ : ℂ) :=
  harm_Th C _ (show (x₀ : ℂ).re ≠ 0 by rwa [Complex.ofReal_re])

/-- The function x+iy ↦ G(x,y+C) is harmonic at the real points if |C| < b. -/
theorem harm_height_at {G : ℝ → ℝ → ℝ} {b : ℝ} (h : HarmonicOnNhd (fun w : ℂ => G w.re w.im) {w | |w.im| < b}) {C : ℝ}
    (hC : |C| < b) (x₀ : ℝ) : HarmonicAt (fun w : ℂ => G w.re (w.im + C)) (x₀ : ℂ) :=
  harm_height h C _ (show |(x₀ : ℂ).im + C| < b by rwa [Complex.ofReal_im, zero_add])

/-- The difference at the tie for an ordinary row (13b_precision.tex:136-147): harmonic, zero on the real line, with the normal
derivative -2πσT_r. -/
theorem flat_ordinary (hL : IsLen α Λ) (b z : ℝ) {r : ℕ} (h1 : 1 ≤ r) (h2 : ((r+1:ℕ):ℕ∞) ≤ Λ) {x₀ : ℝ} (hx : x₀ ≠ 0) :
    Flat (fun w => psO α (Ang.hE Λ α b z) r w.re w.im) x₀ (-(2 * π * (row α r).σ * TE α b z r x₀)) := by
  have h3 := (lt_of_succ h2).le
  have hπ := Real.pi_pos
  have hc := mul_pos hπ (row_data hL h1 h3).1
  have hc' := mul_pos hπ (row_data hL (show 1 ≤ r+1 by omega) h2).1
  obtain ⟨hU, hV⟩ := harm_UV hL b z h1 h3
  obtain ⟨b1, b2⟩ := shift_lt hL h1 h3 (y := 0) (by rwa [abs_zero])
  rw [zero_sub] at b1
  rw [zero_add] at b2
  refine ⟨?_, ?_, ?_, Or.inl (neg_ne_zero.2 ?_)⟩
  · have k3 := harm_height_at hU (C := 0) (by rwa [abs_zero]) x₀
    have k4 := harm_height_at (exists_I hL b z (show 1 ≤ r+1 by omega) h2).1 (C := 0) (by rwa [abs_zero]) x₀
    have k := ((((((harm_Th_at hx (π * ((row α r).σ * (row α r).A))).sub
      (harm_Th_at hx (-(π * ((row α r).σ * (row α r).A))))).add k3).add k4).sub (harm_height_at hV b1 x₀)).sub
      (harm_height_at hV b2 x₀))
    convert k using 1
    funext w
    simp only [Pi.add_apply, Pi.sub_apply, psO, add_zero, ← sub_eq_add_neg]
  · exact Eventually.of_forall fun x => by simp only [Complex.ofReal_re, Complex.ofReal_im]; exact psO_zero _ _ _
  · simp only [pt_re, pt_im]; exact (psi_ordinary hL b z h1 h2 x₀).2
  · refine mul_ne_zero (mul_ne_zero (by positivity) ?_) (eq_pos hL b z r h1 h3 x₀).1.ne'
    rcases Plane.sg_cases α r with h | h <;> rw [h] <;> norm_num

/-- The difference at the tie for the terminal pair, with the normal derivative -2πσT. -/
theorem flat_terminal (hJ : Complete α J) (b z : ℝ) {x₀ : ℝ} (hx : x₀ ≠ 0) :
    Flat (fun w => psT α (Ang.hE J α b z) J w.re w.im) x₀ (-(2 * π * (row α J).σ * TE α b z J x₀)) := by
  have hL := hJ.isLen
  have hπ := Real.pi_pos
  obtain ⟨hc, -, hA, -⟩ := row_data hL hJ.one_le le_rfl
  rw [hJ.d_last, add_zero] at hA
  have hc := mul_pos hπ hc
  obtain ⟨hU, hV⟩ := harm_UV hL b z hJ.one_le le_rfl
  rw [hA] at hV
  refine ⟨?_, ?_, ?_, Or.inl (neg_ne_zero.2 ?_)⟩
  · have k := (((harm_Th_at hx (π * ((row α J).σ * (row α J).c))).sub (harm_Th_at hx (-(π * ((row α J).σ * (row α J).c))))).add
      (harm_height_at hU (C := 0) (by rwa [abs_zero]) x₀)).sub (harm_height_at hV (C := 0) (by rwa [abs_zero]) x₀)
    convert k using 1
    funext w
    simp only [Pi.add_apply, Pi.sub_apply, psT, add_zero, ← sub_eq_add_neg]
  · exact Eventually.of_forall fun x => by simp only [Complex.ofReal_re, Complex.ofReal_im]; exact psT_zero _ _ _
  · simp only [pt_re, pt_im]; exact (psi_terminal hJ b z x₀).2
  · refine mul_ne_zero (mul_ne_zero (by positivity) ?_) (eq_pos hL b z J hJ.one_le le_rfl x₀).1.ne'
    rcases Plane.sg_cases α J with h | h <;> rw [h] <;> norm_num
end Equilibrium

section Local
/-- A flat difference may be changed away from x₀. -/
theorem Flat.of_eq {f g : ℂ → ℝ} {x₀ e : ℝ} (h : Flat f x₀ e) (hg : g =ᶠ[𝓝 (x₀ : ℂ)] f) : Flat g x₀ e := by
  have h1 : (fun y : ℝ => g (pt x₀ y)) =ᶠ[𝓝 0] fun y => f (pt x₀ y) := (pt_tendsto x₀).eventually hg
  refine ⟨(harmonicAt_congr_nhds hg).2 h.harm, ?_, h.normal.congr_of_eventuallyEq h1, h.alt.imp_right hg.trans⟩
  have h2 : ∀ᶠ x : ℝ in 𝓝 x₀, g (x : ℂ) = f (x : ℂ) := (Complex.continuous_ofReal.tendsto x₀).eventually hg
  filter_upwards [h.zero, h2] with x h3 h4 using h4.trans h3

theorem Flat.null (x₀ : ℝ) : Flat (fun _ => 0) x₀ 0 :=
  ⟨harmonicAt_const _, Eventually.of_forall fun _ => rfl, hasDerivAt_const _ _, Or.inr EventuallyEq.rfl⟩

/-- The one-sided normal derivatives of a corner are determined by the function. -/
theorem Corner.unique {f : ℂ → ℝ} {x₀ P M P' M' : ℝ} (h : Corner f x₀ P M) (h' : Corner f x₀ P' M') : P = P' ∧ M = M' :=
  ⟨(uniqueDiffWithinAt_Ioi 0).eq_deriv _ h.up h'.up, (uniqueDiffWithinAt_Iio 0).eq_deriv _ h.down h'.down⟩

end Local

section Table
variable {α : ℝ} {Λ : ℕ∞} {J : ℕ}

/-- A table of the finite length J is complete. -/
theorem IsLen.complete (hL : IsLen α J) : Complete α J :=
  { hL.adm (hL.last J rfl).1 le_rfl with d_last := (hL.last J rfl).2 }

/-- The end edges of row r are at the offsets ∓πσ_{r+1}d_{r+1}. -/
theorem dG_next (r : ℕ) : dG α r = (row α (r+1)).σ * (row α (r+1)).d := by
  rcases Nat.eq_zero_or_pos r with rfl | h1
  · show (1:ℝ) * (1 - 2 * α) = 1 * (1 - α - α); ring
  · have h := (next_D α h1).2
    have hd : (row α r).d = (row α r).A - (row α r).c := rfl
    refine mul_left_cancel₀ Real.pi_ne_zero ?_
    unfold dG
    rw [hd] at h
    linear_combination -h

end Table

end XXZ.AnnalsGibbs.TBA.Original

#print axioms XXZ.AnnalsGibbs.TBA.Original.psO_ae
#print axioms XXZ.AnnalsGibbs.TBA.Original.psT_ae
#print axioms XXZ.AnnalsGibbs.TBA.Original.zero_ae
#print axioms XXZ.AnnalsGibbs.TBA.Original.top_ae
#print axioms XXZ.AnnalsGibbs.TBA.Original.across_ae
#print axioms XXZ.AnnalsGibbs.TBA.Original.pair_ae
#print axioms XXZ.AnnalsGibbs.TBA.Original.pair_kink
#print axioms XXZ.AnnalsGibbs.TBA.Original.flat_ordinary
#print axioms XXZ.AnnalsGibbs.TBA.Original.flat_terminal
