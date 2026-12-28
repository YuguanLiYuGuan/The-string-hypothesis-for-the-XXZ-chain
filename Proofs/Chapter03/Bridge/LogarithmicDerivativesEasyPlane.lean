import Bridge.StepsBase

/-!
(3.14)-(3.16) for the finite chains (04_inversion.tex:336-345, 350-361, 367-376).  Not stated in this file: (3.13), the rate in
the estimate before (3.14), 04_inversion.tex:325-328, the norm bound, 04_inversion.tex:346-348, and the formula for I_D in
04_inversion.tex:363-366 (`Inv.ID`); in `pot_*` the functions I_D are given by (3.16), which determines them.

A = F_{0D} and B = F_{1,D+1} are the fused eigenvalues (02_spectrum.tex:300-301) at w = ζ + iφ_D - Dη for the joint eigenvector
i of the sector N = m_L, D = D_j, φ_D = φ_{D_j} for 0 ≤ Δ < 1 and D ≥ 2, φ_D = 0 for Δ ≥ 1.  G_D = 𝗌(u_0)𝗌(u_D) is the product
of the edge functions at u_0 = w/2, u_D = w/2 + Dη, and the probability is the Gibbs law e^{-bE} on the eigenvectors of the
sector.

* `mid_*`: |A| = |B| on the middle line Im ζ = 0.
* `split_*`: (3.14), uniformly in probability on compact subsets of the strip without the excluded lines.
* `split_mean_*`: the same in absolute mean after multiplication by p_D = AB/(h_0h_D).
* `imag_plane`: d_D(x) = iπf_D(x) for real x ≠ 0 (3.16).
* `pot_*`: (3.15) uniformly in probability on compact sets, with the functions I_D of (3.16).
There is no premise on the chain.  (3.14)-(3.16) for Δ ≥ 1 are in `StepsSplitAxis.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Axis (Cyl conjCyl lineHeights circHeights DataLine DataCirc)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)
open AxPass (dRat dSin)

/-! ### The middle line -/

section Mid
variable {per : Bool} {L N : ℕ} {t a g : ℝ} {V : Frame L N} {f : Values L N} {q : Coeff L N}

/-- **|A| = |B| on the middle line**, 0 ≤ Δ < 1: for every joint eigenvector, every D ≥ 1 and every phase φ_D = kπ. -/
theorem mid_plane (h : Fixed per L N t a g V f q) (i : Sector L N) {D : ℕ} (hD : 0 < D) (k : ℤ) {w : ℂ}
    (hw : w.im = k*π - D*t) (hx : w.re ≠ 0) :
    ‖fusedT (ends per a g) Complex.sinh Complex.cosh t L (f i) 0 D w‖ =
      ‖fusedT (ends per a g) Complex.sinh Complex.cosh t L (f i) 1 (D+1) w‖ := by
  obtain ⟨r, hr⟩ := Bax.roots_plane (ends per a g) (fixed_solves h i).ne
  obtain ⟨h1, h2⟩ := Bax.Solves.plane (fixed_solves h i) hr
  refine norm_mid_easyPlane t k h1 _ (ends_unit per a g) L D (open_off isClosed_singleton) (h2.contExt fun p hp => ?_) hx hw
  rcases Finset.mem_insert.1 hp with rfl | hp
  · exact hD
  · obtain rfl := Finset.mem_singleton.1 hp; change 1 < D+1; omega

/-- **|A| = |B| on the middle line**, Δ = 1. -/
theorem mid_isotropic (h : FixedZ per L N 0 1 a g V f q) (i : Sector L N) {D : ℕ} (hD : 0 < D) {w : ℂ} (hw : w.im = -(D:ℝ))
    (hx : w.re ≠ 0) :
    ‖fusedT (ends per a g) id (fun _ => 1) 1 L (f i) 0 D w‖ = ‖fusedT (ends per a g) id (fun _ => 1) 1 L (f i) 1 (D+1) w‖ := by
  obtain ⟨r, C, hC, hr⟩ := Bax.roots_line (ends per a g) (h.solves_rat i).ne
  have h1 := Bax.conj_line (h.solves_rat i).real hC hr
  have h2 := (h.solves_rat i).hol_line hC hr
  refine norm_mid_isotropic h1 _ (ends_unit per a g) L D (open_off isClosed_singleton) (h2.contExt fun p hp => ?_) hx hw
  rcases Finset.mem_insert.1 hp with rfl | hp
  · exact hD
  · obtain rfl := Finset.mem_singleton.1 hp; change 1 < D+1; omega

/-- **|A| = |B| on the middle line**, Δ = cosh t > 1. -/
theorem mid_easyAxis (h : FixedZ per L N Complex.I t a g V f q) (i : Sector L N) {D : ℕ} (hD : 0 < D) {w : ℂ}
    (hw : w.im = -(D*t)) (hx : Real.sin w.re ≠ 0) :
    ‖fusedT (ends per a g) Complex.sin Complex.cos t L (f i) 0 D w‖ =
      ‖fusedT (ends per a g) Complex.sin Complex.cos t L (f i) 1 (D+1) w‖ := by
  obtain ⟨r, C, hC, hr⟩ := Bax.roots_circ (ends per a g) (h.solves_sin i).ne
  have h1 := Bax.conj_circ (h.solves_sin i).real hC hr
  have h2 := (h.solves_sin i).hol_circ hC hr
  refine norm_mid_easyAxis t h1 _ (ends_unit per a g) L D (open_off closed_sin) (h2.contExt fun p hp => ?_) hx hw
  rcases Finset.mem_insert.1 hp with rfl | hp
  · exact hD
  · obtain rfl := Finset.mem_singleton.1 hp; change 1 < D+1; omega
end Mid

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]

/-! ### 0 ≤ Δ < 1 -/

section EasyPlane
variable {α : ℝ} (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L)
  (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
  (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α)

local notation "𝐅[" L ", " i "]" => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i)
local notation "𝐰[" ζ "]" => shiftD (π*α) (Ang.phD α j) (dimR α j) ζ
local notation "𝐆[" ζ "]" =>
  edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j) ζ * edgeD Complex.sinh (π*α) (Ang.phD α j) (dimR α j) ζ

include hF h0 h1 hm hν hν' hn hz hj hj2 in
/-- **(3.14), 0 ≤ Δ < 1**, for every row j: B'/(rLB) → G_D'/(2G_D) + d_D and A'/(rLA) → G_D'/(2G_D) - d_D. -/
theorem split_plane {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (π * (row α j).c) {0}) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => gibbs per (π*α) a g V b L {i | ¬ ∀ ζ ∈ K,
      𝐅[L, i] 0 (dimR α j) 𝐰[ζ] ≠ 0 ∧ 𝐅[L, i] 1 (dimR α j + 1) 𝐰[ζ] ≠ 0 ∧
      ‖logDeriv (𝐅[L, i] 1 (dimR α j + 1)) 𝐰[ζ] / (((ends per a g).r * L : ℕ) : ℂ) -
        (logDeriv (fun ζ => 𝐆[ζ]) ζ / 2 + dMean (dimR α j - 2) (π*α) (parityD α j) b z ζ)‖ < δ ∧
      ‖logDeriv (𝐅[L, i] 0 (dimR α j)) 𝐰[ζ] / (((ends per a g).r * L : ℕ) : ℂ) -
        (logDeriv (fun ζ => 𝐆[ζ]) ζ / 2 - dMean (dimR α j - 2) (π*α) (parityD α j) b z ζ)‖ < δ}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots hF
  obtain ⟨k, hk⟩ := phD_int α j
  have hS := sec_plane hF h0 h1 hm hν hν' hn hz hj hj2
  have hL := isLen_len h0 h1
  exact eq_314 (Q := fun L i => Qplane (r L i)) Complex.differentiable_sinh Complex.differentiable_cosh _
    (mul_pos Real.pi_pos (hL.c_pos hj hj2)) (ε := (-1)^k) (fun L i => by rw [hk]; exact geo_plane (π*α) k (conj_plane hF hr L i))
    (hol_plane hF hr) (Nat.add_pos_left (u_pos α j hj) _) hS.hol (fun ζ hζ => sinh_row hL hj hj2 hζ) hS.p1 hS.p2 hK hKU hδ

include hF h0 h1 hm hν hν' hn hz hj hj2 in
/-- **(3.14) in absolute mean after multiplication by p_D**, 0 ≤ Δ < 1: AB'/(rLh_0h_D) and A'B/(rLh_0h_D). -/
theorem split_mean_plane :
    MeanZero (gibbs per (π*α) a g V b) (offLines (π * (row α j).c) {0}) (fun L i ζ =>
      𝐅[L, i] 0 (dimR α j) 𝐰[ζ] * deriv (𝐅[L, i] 1 (dimR α j + 1)) 𝐰[ζ] /
        ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L 0 𝐰[ζ] *
          (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (dimR α j) 𝐰[ζ]) /
            (((ends per a g).r * L : ℕ) : ℂ) -
        (logDeriv (fun ζ => 𝐆[ζ]) ζ / 2 + dMean (dimR α j - 2) (π*α) (parityD α j) b z ζ)) ∧
    MeanZero (gibbs per (π*α) a g V b) (offLines (π * (row α j).c) {0}) fun L i ζ =>
      deriv (𝐅[L, i] 0 (dimR α j)) 𝐰[ζ] * 𝐅[L, i] 1 (dimR α j + 1) 𝐰[ζ] /
        ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L 0 𝐰[ζ] *
          (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (dimR α j) 𝐰[ζ]) /
            (((ends per a g).r * L : ℕ) : ℂ) -
        (logDeriv (fun ζ => 𝐆[ζ]) ζ / 2 - dMean (dimR α j - 2) (π*α) (parityD α j) b z ζ) := by
  obtain ⟨r, hr⟩ := exists_roots hF
  obtain ⟨k, hk⟩ := phD_int α j
  have hS := sec_plane hF h0 h1 hm hν hν' hn hz hj hj2
  have hL := isLen_len h0 h1
  have i0 : Sector 0 (m 0) := Classical.arbitrary _
  exact eq_314_mean (Q := fun L i => Qplane (r L i)) Complex.differentiable_sinh Complex.differentiable_cosh _
    (ε := (-1)^k) (Q₀ := Qplane (r 0 i0)) (by rw [hk]; exact geo_plane (π*α) k (conj_plane hF hr 0 i0))
    (fun ζ hζ => sinh_row hL hj hj2 hζ) (hol_plane hF hr) (Nat.add_pos_left (u_pos α j hj) _) hS.hol.continuousOn
    (mean_plane hF h0 h1 hm (Gibbs.Bond.interior_of_limit hν hν' hn) hj hj2) hS.p2

include hF h0 h1 hm hν hν' hn hz hj hj2 in
/-- **(3.15) with the functions I_D of (3.16)**, 0 ≤ Δ < 1, for every row j: uniformly in probability on compact sets,
log|A|/(rL) → log|𝗌(u_0)| + I_D and log|B|/(rL) → log|𝗌(u_D)| - I_D.  I_D is harmonic for |y| < πc_j and zero for y = 0, and its
normal derivative there is πX_D (`DataRow`). -/
theorem pot_plane {I : ℝ → ℝ → ℝ} (hI : DataRow α b z j I) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ offLines (π * (row α j).c) {0}) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => gibbs per (π*α) a g V b L {i | ¬ ∀ ζ ∈ K,
      (𝐅[L, i] 0 (dimR α j) 𝐰[ζ] ≠ 0 ∧ |lg (((ends per a g).r * L : ℕ) : ℝ) (𝐅[L, i] 0 (dimR α j) 𝐰[ζ]) -
        (Real.log ‖Complex.sinh (𝐰[ζ] / 2)‖ + I ζ.re ζ.im)| < δ) ∧
      𝐅[L, i] 1 (dimR α j + 1) 𝐰[ζ] ≠ 0 ∧ |lg (((ends per a g).r * L : ℕ) : ℝ) (𝐅[L, i] 1 (dimR α j + 1) 𝐰[ζ]) -
        (Real.log ‖Complex.sinh (𝐰[ζ] / 2 + dimR α j * ((π*α : ℝ) * Complex.I))‖ - I ζ.re ζ.im)| < δ}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots hF
  obtain ⟨k, hk⟩ := phD_int α j
  have hS := sec_plane hF h0 h1 hm hν hν' hn hz hj hj2
  have hL := isLen_len h0 h1
  exact limit_row (Q := fun L i => Qplane (r L i)) (P := gibbs per (π*α) a g V b) Complex.differentiable_sinh
    Complex.differentiable_cosh _ (ends_unit per a g) (mul_pos Real.pi_pos (hL.c_pos hj hj2)) (ε := (-1)^k)
    (fun L i => by rw [hk]; exact geo_plane (π*α) k (conj_plane hF hr L i))
    (hol_plane hF hr) (Nat.add_pos_left (u_pos α j hj) _) hS.hol (fun ζ hζ => sinh_row hL hj hj2 hζ) hS.p1 hS.p2
    (I := fun w => I w.re w.im) (hI.harm.mono (offLines_sub _ _)) (fun x _ => by simpa using hI.zero x)
    (e' := fun x => π * ((row α j).σ * KK (row α j).d x))
    (fun x _ => by
      refine (edge_kernel (hL.adm hj hj2) hj le_rfl x).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [← shiftD_wP]
      rfl)
    (fun x hx => by
      rw [hS.p3 x hx]
      have h4 : (fun y : ℝ => I ((x:ℂ) + y * Complex.I).re ((x:ℂ) + y * Complex.I).im) = I x := by
        funext y; simp
      rw [h4]
      refine (hI.normal x).congr_deriv ?_
      unfold XDf
      ring) K hK hKU δ hδ
end EasyPlane

omit [∀ L, Nonempty (Sector L (m L))] in
/-- **d_D(x) = iπf_D(x)** (3.16), 0 ≤ Δ < 1, for all real b, z and x ≠ 0 and every row j; d_D is the thermal mean of (eq:local)
and f_D the function of (4.28). -/
theorem imag_plane {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) {x : ℝ}
    (hx : x ≠ 0) :
    dMean (dimR α j - 2) (π*α) (parityD α j) b z x = Complex.I * (π * fDf α (fun i => (hole α b z i).fn) j x : ℝ) := by
  obtain ⟨ν, m, hν, hν', hm, hn, hz⟩ := AxPass.exists_density b z (Real.cos (π*α))
  have : ∀ L, Nonempty (Sector L (m L)) := fun L => Q.Generic.sector_index_nonempty (hm L)
  choose V f hV using fun L => exists_joint false L (m L) (π*α) 0 0
  choose q hF using fun L => (hV L).fixed
  obtain ⟨r, hr⟩ := exists_roots hF
  obtain ⟨k, hk⟩ := phD_int α j
  have hS := sec_plane hF h0 h1 hm hν hν' hn hz hj hj2
  have hL := isLen_len h0 h1
  have h2 := (eq_316 (Q := fun L i => Qplane (r L i)) (P := gibbs false (π*α) 0 0 V b) Complex.differentiable_sinh
    Complex.differentiable_cosh _ (ends_unit false 0 0) (mul_pos Real.pi_pos (hL.c_pos hj hj2)) (ε := (-1)^k)
    (fun L i => by rw [hk]; exact geo_plane (π*α) k (conj_plane hF hr L i))
    (hol_plane hF hr) (Nat.add_pos_left (u_pos α j hj) _) hS.hol (fun ζ hζ => sinh_row hL hj hj2 hζ) hS.p1 hS.p2).1 x hx
  refine Complex.ext ?_ ?_
  · rw [h2, Complex.re_mul_ofReal, Complex.I_re, zero_mul]
  · rw [hS.p3 x hx, Complex.im_mul_ofReal, Complex.I_im, one_mul]

#print axioms mid_plane
#print axioms mid_isotropic
#print axioms mid_easyAxis
#print axioms split_plane
#print axioms split_mean_plane
#print axioms pot_plane
#print axioms imag_plane
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
