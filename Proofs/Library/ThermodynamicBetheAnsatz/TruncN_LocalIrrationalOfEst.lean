import AnnalsGibbs.ClaudeTBATruncM

/-!
The common contours and the premises of Lemma B.1 near a compact real interval, from the estimates of Section 3.2, Δ < 1
(13b_precision.tex:29-87, 205-250, 259-286 and 312-350; appendices/fus_roots.tex:22-42).

At an irrational angle the types are the rows 1, …, N.  At a rational angle they are the ordinary rows 1, …, J-1 and both types U
and V of the last pair, at the same time; there (5.23) is a further hypothesis, as in Theorem A(i).  The zeros of 1 + Ψ_U and the
lower bound (6.2) are obtained from `Har.phase_ordinary_of_est` and `Har.phase_terminal_of_est`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Seg Lim Axis Raw Ang Plane Smooth
open Har (PsiO PsiT PsiV EdgeReg ZeroFree arcsO arcsT hgtO hgtT mult Rect Rect_open PhaseBd)
open Inv (HolExt CRect CRect_compact SecEst UnitTwist dimR)

variable {α : ℝ} {J : ℕ} {Λ : ℕ∞}

/-! ### The second type of the last pair for the holomorphic functions F_ij -/

/-- F_{i+s,j+s} = m F_ij for the fused eigenvalues as holomorphic functions, α = p/s. -/
theorem hol_cycle (e : Ends) {p : ℤ} {s : ℕ} (hp : (s:ℝ) * α = p) (L : ℕ) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) {0} F) {ς : ℂ} (hς : ς ≠ 0)
    (hQ : ∀ w, Qplane r (w + (2 * s * (π*α) : ℝ) * Complex.I) = ς * Qplane r w) {i j : ℕ} (hij : i < j) {w : ℂ} (hw : w.re ≠ 0) :
    F (i+s) (j+s) w = mult e ((π*α : ℝ) * Complex.I) L p s w * F i j w := by
  have h0 : ∀ w ∈ {w : ℂ | w.re ∉ ({0} : Set ℝ)}, w.re ≠ 0 := fun w hw => hw
  refine Inv.eq_off_countable (Inv.open_off isClosed_singleton) (hF.hol _ _ (by omega)).continuousOn
    ((Har.mult_good e hp L h0).1.continuousOn.mul (hF.hol i j hij).continuousOn)
    (Inv.countable_verts (Inv.Qplane_zeros r) (π*α)) (fun w hw hZ => ?_) (show w ∈ {w : ℂ | w.re ∉ ({0} : Set ℝ)} from hw)
  have h1 : ∀ l : ℕ, Qplane r (w + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I) ≠ 0 := not_not.1 hZ
  change F (i+s) (j+s) w = mult e ((π*α : ℝ) * Complex.I) L p s w * F i j w
  rw [hF.eq _ _ (by omega) w hw h1, hF.eq i j hij w hw h1]
  exact Har.Fu_cycle hς (fun l => by
    rw [show w + ((2 * ((l + s : ℕ) : ℝ) - 1) * (π*α) : ℝ) * Complex.I =
      w + ((2 * (l:ℝ) - 1) * (π*α) : ℝ) * Complex.I + (2 * s * (π*α) : ℝ) * Complex.I by push_cast; ring, hQ])
    (fun l => Har.h_cycle e hp L l w) i j

/-- `psiL_true` for the holomorphic functions F_ij: Ψ of the type V is ω_* F_{u,s}/(m F_{0,u}) at the point of the type U
(13b_precision.tex:37-43). -/
theorem psiL_hol (e : Ends) {p : ℤ} (hp : (((row α J).u + (row α J).v : ℕ) : ℝ) * α = p) (hu : 1 ≤ (row α J).u)
    (hv : 1 ≤ (row α J).v) (L : ℕ) {m : ℕ} (r : Fin m → ℂ ⊕ Bool)
    (hr : ∃ σ : Equiv.Perm (Fin m), ∀ i, cylP (r (σ i)) = reflCyl (cylP (r i))) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) {0} F) {ς : ℂ} (hς : ς ≠ 0)
    (hQ : ∀ w, Qplane r (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) = ς * Qplane r w) {w : ℂ}
    (hw : w.re ≠ 0) : psiL ς F α J true w =
      PsiV ς (mult e ((π*α : ℝ) * Complex.I) L p ((row α J).u + (row α J).v)) F (row α J).u (row α J).v (w + lastTau α J) := by
  set u := (row α J).u with hu'
  set v := (row α J).v with hv'
  set w' := w + lastTau α J with hw'
  have hw0 : w'.re ≠ 0 := by rw [hw', Complex.add_re, show (lastTau α J).re = 0 by simp [lastTau], add_zero]; exact hw
  have e1 : w + lastTauV α J = w' + 2 * u * ((π*α : ℝ) * Complex.I) := by
    rw [hw']; unfold lastTauV lastTau; push_cast; ring
  have G := Inv.geo_plane (π*α) 0 hr
  set g := Ang.Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) e u w' with hg
  have hg0 : g ≠ 0 := (Inv.fac_good e Complex.differentiable_sinh Complex.differentiable_cosh (Har.sinh_eta _) (U := {w'})
    (by rintro _ rfl; exact Har.reg_plane hw0) u).1 w' rfl
  have hw1 : w'.re ∉ ({0} : Set ℝ) := hw0
  have a1 : F (0+u) (v+u) w' = g * F 0 v (w + lastTauV α J) := by
    rw [e1]; exact hF.shift G Complex.differentiable_sinh Complex.differentiable_cosh e L u hv hw1
  have a2 : F (v+u) (v+u+u) w' = g * F v (v+u) (w + lastTauV α J) := by
    rw [e1]; exact hF.shift G Complex.differentiable_sinh Complex.differentiable_cosh e L u (Nat.lt_add_of_pos_right hu) hw1
  have a3 := hol_cycle e hp L r hF hς hQ (i := 0) (j := u) hu hw0
  change ς * F 0 v (w + lastTauV α J) / F v (v+u) (w + lastTauV α J) =
    ς * F u (u+v) w' / (mult e ((π*α : ℝ) * Complex.I) L p (u+v) w' * F 0 u w')
  rw [← a3, show 0 + (u+v) = v + u by omega, show u + (u+v) = v + u + u by omega, a2, show u + v = v + u by omega,
    show F u (v+u) w' = g * F 0 v (w + lastTauV α J) by rw [← a1, Nat.zero_add],
    show ς * (g * F 0 v (w + lastTauV α J)) = g * (ς * F 0 v (w + lastTauV α J)) by ring, mul_div_mul_left _ _ hg0]

/-! ### The bounds of the phases in the coordinate of the string centres -/

section FromEst
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (ℙ L)] {x₁ x₂ : ℝ} {n : ∀ L, Ω L → ℕ} {h : ℕ → ℝ}

section Phases
variable (hL : IsLen α Λ) (b z : ℝ) (e : Ends) (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
  {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → SecEst ℙ (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
    (fDf α (fun i => (hole α b z i).fn) j) (d j)) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)
include hL he hr hν hF h32 h12 hx

/-- The bounds of p_j' for an ordinary row j < Λ. -/
theorem phaseOn_ordinary {j : ℕ} (h1 : 1 ≤ j) (h2 : ((j+1:ℕ):ℕ∞) ≤ Λ) :
    ∃ τ b₀ M : ℝ, 0 < τ ∧ 0 < b₀ ∧ ∀ᶠ a : Σ L, Ω L in likely ℙ, PhaseOn (Rect x₁ x₂ 0 τ) (row α j).σ ((e.r * a.1 : ℕ) : ℝ) b₀ M
      (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) α j) := by
  have hj : (j:ℕ∞) ≤ Λ := (by exact_mod_cast Nat.le_succ j : (j:ℕ∞) ≤ ((j+1:ℕ):ℕ∞)).trans h2
  have c1 := mul_pos Real.pi_pos (hL.c_pos h1 hj)
  have c2 := mul_pos Real.pi_pos (hL.c_pos (show 1 ≤ j+1 by omega) h2)
  obtain ⟨τ, t0, t1, t2⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx (lt_min c1 c2)
  have hZ : ∀ᶠ a : Σ L, Ω L in likely ℙ, ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1)
      (Qplane (r a.1 a.2)) (π*α) (arcsO (row α j).u (row α j).v) (Rect x₁ x₂ (hgtO α j) τ) (F a.1 a.2) :=
    Inv.zeroFree_ordinary e hr hF hL (fun j h1 h2 => (h32 j h1 h2).p1) h1 h2 (t1.trans_le (min_le_left _ _))
      (t1.trans_le (min_le_right _ _)) fun x hx' => t2 hx'
  exact phaseOn_of ℙ t0 (hZ.mono fun a h3 => psiO_good (U := Rect x₁ x₂ (hgtO α j) τ) e Complex.differentiable_sinh
    Complex.differentiable_cosh (Har.sinh_eta _) (fun w hw => Har.reg_plane (t2 (Ioo_subset_Icc_self hw.1))) h3)
    (Har.phase_ordinary_of_est ℙ hL b z e he r hr hν hF h32 h1 h2 h12 hx).2 (rowTau_re α j) (by
      simp only [rowTau, tU, hgtO, Complex.im_ofReal_mul, Complex.I_im, mul_one])

/-- The signs σ_J and -σ_J of the two types of the last pair. -/
def lastSg (α : ℝ) (J : ℕ) (b : Bool) : ℝ := if b then -(row α J).σ else (row α J).σ

/-- The bounds of p_U' and p_V' for both types of the last pair at a rational angle. -/
theorem phaseOn_terminal (hΛ : Λ = J) {ς : (Σ L, Ω L) → ℂ} (hς : ∀ a, ς a * ς a = 1)
    (hQ : ∀ a w, Qplane (r a.1 a.2) (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) =
      ς a * Qplane (r a.1 a.2) w) (b' : Bool) :
    ∃ τ b₀ M : ℝ, 0 < τ ∧ 0 < b₀ ∧ ∀ᶠ a in likely ℙ, PhaseOn (Rect x₁ x₂ 0 τ) (lastSg α J b') ((e.r * a.1 : ℕ) : ℝ) b₀ M
      (psiL (ς a) (F a.1 a.2) α J b') := by
  have hJ : Complete α J := IsLen.complete (hΛ ▸ hL)
  have hle : (J:ℕ∞) ≤ Λ := hΛ.ge
  have hu : 1 ≤ (row α J).u := u_pos α J hJ.one_le
  have hv : 1 ≤ (row α J).v := (hJ.toAdm.inv J le_rfl).v_pos
  have hς0 : ∀ a, ς a ≠ 0 := fun a h0 => by have := hς a; rw [h0, zero_mul] at this; exact zero_ne_one this
  have hς1 : ∀ L ω, ‖ς ⟨L, ω⟩‖ = 1 := fun L ω => by
    have h1 := congrArg norm (hς ⟨L, ω⟩)
    rw [norm_mul, norm_one] at h1
    nlinarith [norm_nonneg (ς ⟨L, ω⟩)]
  obtain ⟨p, hp⟩ : ∃ p : ℤ, (((row α J).u + (row α J).v : ℕ) : ℝ) * α = p := by
    obtain ⟨⟨m1, p1⟩, ⟨m2, p2⟩⟩ := phase_int α J
    rw [sub_eq_zero.1 hJ.d_last] at p1
    exact ⟨m1 + m2, by push_cast; linarith⟩
  obtain ⟨-, gU, gV⟩ := Har.phase_terminal_of_est ℙ hL b z e he r hr hν hF h32 hΛ hp (ς := fun L ω => ς ⟨L, ω⟩) hς1 h12 hx
  obtain ⟨τ, t0, t1, t2⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx
    (mul_pos Real.pi_pos (hL.c_pos hJ.one_le hle))
  have t3 : ∀ w ∈ Rect x₁ x₂ (hgtT α J) τ, w.re ≠ 0 := fun w hw => t2 (Ioo_subset_Icc_self hw.1)
  have hZ : ∀ᶠ a : Σ L, Ω L in likely ℙ, ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1)
      (Qplane (r a.1 a.2)) (π*α) (arcsT (row α J).u (row α J).v) (Rect x₁ x₂ (hgtT α J) τ) (F a.1 a.2) :=
    Inv.zeroFree_terminal e hr hF hJ (fun j h1 h2 => (h32 j h1 (h2.trans hle)).p1) t1 fun x hx' => t2 hx'
  have a1 : (lastTau α J).re = 0 := by simp [lastTau]
  have a2 : (lastTau α J).im = -hgtT α J := by simp only [lastTau, tU, hgtT, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  cases b' with
  | false => exact phaseOn_of ℙ t0 (hZ.mono fun a h3 => Har.psiT_good h3 (hς0 a)) gU a1 a2
  | true =>
    obtain ⟨τ', b₀, M, k1, k2, k3⟩ := phaseOn_of ℙ t0 (hZ.mono fun a h3 => Har.psiV_good h3 (hς0 a)
      (Har.mult_good e hp a.1 t3).1 (Har.mult_good e hp a.1 t3).2) gV a1 a2
    refine ⟨min τ τ', b₀, M, lt_min t0 k1, k2, k3.mono fun a h3 =>
      (h3.mono (Har.Rect_mono (min_le_right _ _)) le_rfl le_rfl).congr (Rect_open _ _ _ _) fun w hw => ?_⟩
    exact psiL_hol e hp hu hv a.1 (r a.1 a.2) (hr a.1 a.2) (hF a.1 a.2) (hς0 a) (hQ a)
      (t2 (Ioo_subset_Icc_self (Har.Rect_mono (min_le_left _ _) hw).1))

end Phases

/-! ### The common contours near a compact interval -/

/-- **The common contours near a compact interval at an irrational angle, from the estimates of Section 3.2**
(13b_precision.tex:60-87, 205-250, 259-278, 312-350).  Let the hypotheses of `Inv.thmA_irrational_of_est` hold, let h_L → ∞,
h_L = o(L), and let [x₁,x₂] be a compact interval without the point 0.  Then there is a τ > 0 such that for
K = {x₁-τ ≤ Re w ≤ x₂+τ, |Im w| ≤ τ} the conclusions of `count_irrational_prob` hold for all rows j ≤ N, where p' is the list of
the zeros of the functions 1 + Ψ_j, j ≤ N, in the rectangle of half-width 2τ. -/
theorem local_irrational_of_est (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) (e : Ends) (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → SecEst ℙ (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j)) (hh : Tendsto h atTop atTop)
    (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (N : ℕ) :
    ∃ (τ : ℝ) (k k' : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (p' : ∀ a, Fin (k' a) → ℂ) (γ : ℝ), 0 < τ ∧ 0 < γ ∧
      (∀ a i, ∃ σ ∈ arcShifts (π*α) (rowsN α N), Qplane (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ a) u : ℕ∞) =
        ∑ σ ∈ arcShifts (π*α) (rowsN α N), analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) ∧
      ZeroList ℙ (Finset.Icc 1 N) (fun j a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) α j)
        (Rect x₁ x₂ 0 (2*τ)) p' ∧
      Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) (CRect x₁ x₂ 0 τ) γ fun a ε η w =>
        ∀ j ∈ Icc 1 N, LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α)
          (row α j).u (row α j).v ε η (w + rowTau α j) := by
  have hL := inf_of_irrational h0 h1 hi
  have c1 := mul_pos Real.pi_pos (hL.c_pos (Nat.succ_pos N) le_top)
  obtain ⟨δ, d1, d2⟩ : ∃ δ : ℝ, (∀ j ∈ Finset.Icc 1 N, δ < π * (row α (j+1)).d) ∧ 0 < δ := by
    have h2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ j ∈ Finset.Icc 1 N, δ < π * (row α (j+1)).d := (eventually_all_finset _).2 fun j _ =>
      eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (mul_pos Real.pi_pos (hL.d_pos (j+1) (by omega) (ENat.natCast_lt_top _))))
    exact (h2.and self_mem_nhdsWithin).exists
  obtain ⟨τ₀, t0, t1, t2⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx (lt_min c1 d2)
  obtain ⟨τ, k', p', C₂, c₃, g1, g2, g3, g4, g5, g6, g7⟩ := rect_zeros ℙ (Finset.Icc 1 N) (σ := fun j => (row α j).σ)
    (fun j => Plane.sg_sq α j) e.r_pos (fun j hj => phaseOn_ordinary ℙ hL b z e he r hr hν hF (fun j h1 _ => h32 j h1) h12 hx
      (Finset.mem_Icc.1 hj).1 le_top) t0
  rw [Finset.coe_Icc] at g6 g7
  have hK0 : ∀ w ∈ CRect x₁ x₂ 0 τ, w.re ≠ 0 ∧ |w.im| < π * (row α (N+1)).c ∧ |w.im| < δ := fun w hw => by
    obtain ⟨m1, m2⟩ := mem_CRect₀ hw
    exact ⟨t2 ⟨by linarith [m1.1], by linarith [m1.2]⟩, by linarith [min_le_left (π * (row α (N+1)).c) δ],
      by linarith [min_le_right (π * (row α (N+1)).c) δ]⟩
  obtain ⟨γ, hγ, H⟩ := contours_rowsN ℙ hh hh' (CRect_compact _ _ _ _) p' g4 h0 h1 hL b z e r hν (fun f ε hε => by
    rw [cylE_eq hL]
    exact (Inv.thmA_irrational_of_est ℙ h0 h1 hi hz hd e he r hr hν hF h32).2.2.2 f hε) (N := N) le_top
    (fun w hw => ⟨(hK0 w hw).1, (hK0 w hw).2.1⟩) fun _ _ w hw j j1 j2 =>
      ((hK0 w hw).2.2.trans (d1 j (Finset.mem_Icc.2 ⟨j1, j2⟩))).ne
  obtain ⟨k, p₀, k1, k2, k3⟩ := H.countN ℙ hh hh' hF hL le_top (fun w hw => ⟨(hK0 w hw).1, (hK0 w hw).2.1⟩) g6 g3 g7
  exact ⟨τ, k, k', p₀, p', γ, g1, hγ, k1, k2, g5, k3⟩

/-- The types at a rational angle: the ordinary rows 1, …, J-1 and both types of the last pair. -/
def typesJ (J : ℕ) : Finset (ℕ ⊕ Bool) := (Finset.Ico 1 J).disjSum Finset.univ

/-- The functions Ψ of these types. -/
def psiJ (h : ℕ → ℂ → ℂ) (ς : ℂ) (F : ℕ → ℕ → ℂ → ℂ) (α : ℝ) (J : ℕ) : ℕ ⊕ Bool → ℂ → ℂ :=
  Sum.elim (fun j => psiP h F α j) fun b => psiL ς F α J b

/-- **The common contours near a compact interval for all types at a rational angle, from the estimates of Section 3.2 and
(5.23)** (13b_precision.tex:29-87, 205-250, 259-286, 312-350): the statement of `local_irrational_of_est` for the ordinary rows
j < J and both types of the last pair at the same time, under the hypotheses of `Inv.thmA_rational_of_est`; ς = ω_* is the sign of
(3.11). -/
theorem local_rational_of_est (hJ : Complete α J) {b z ν : ℝ} (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) (e : Ends)
    (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → j ≤ J → SecEst ℙ (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j)) {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is)
    (h523 : LimitDp α (π * (row α J).c)
      (calP ((row α J).u + (row α J).v : ℕ) Is fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) ℙ
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) (hh : Tendsto h atTop atTop)
    (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    ∃ (τ : ℝ) (ς : (Σ L, Ω L) → ℂ) (k k' : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (p' : ∀ a, Fin (k' a) → ℂ) (γ : ℝ),
      0 < τ ∧ 0 < γ ∧ (∀ a, ς a * ς a = 1 ∧ ∀ w, Qplane (r a.1 a.2)
        (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) = ς a * Qplane (r a.1 a.2) w) ∧
      (∀ a i, ∃ σ ∈ arcShifts (π*α) (rowsJ α J), Qplane (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ a) u : ℕ∞) =
        ∑ σ ∈ arcShifts (π*α) (rowsJ α J), analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) ∧
      ZeroList ℙ (typesJ J) (fun i a => psiJ (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (ς a) (F a.1 a.2) α J i)
        (Rect x₁ x₂ 0 (2*τ)) p' ∧
      Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) (CRect x₁ x₂ 0 τ) γ fun a ε η w =>
        (∀ j ∈ Ico 1 J, LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α)
          (row α j).u (row α j).v ε η (w + rowTau α j)) ∧
        ∀ b, LocalT (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α) (ς a)
          (lastTy α J b).2.1 (lastTy α J b).2.2 ε η (w + (lastTy α J b).1) := by
  have hL := hJ.isLen
  choose ς hς using fun a : Σ L, Ω L => exists_omega hJ (r a.1 a.2)
  have h32' : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → SecEst ℙ (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j) := fun j h1 h2 => h32 j h1 (by exact_mod_cast h2)
  obtain ⟨τ₀, t0, t1, t2⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx
    (mul_pos Real.pi_pos (hL.c_pos hJ.one_le le_rfl))
  obtain ⟨τ, k', p', C₂, c₃, g1, g2, g3, g4, g5, g6, g7⟩ := rect_zeros ℙ (typesJ J)
    (Ψ := fun i a => psiJ (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (ς a) (F a.1 a.2) α J i)
    (σ := Sum.elim (fun j => (row α j).σ) (lastSg α J)) (by
      rintro (j | (_ | _))
      · exact Plane.sg_sq α j
      · exact Plane.sg_sq α J
      · exact (neg_mul_neg _ _).trans (Plane.sg_sq α J)) e.r_pos (by
      rintro (j | b') hj
      · have hj' := Finset.mem_Ico.1 (Finset.inl_mem_disjSum.1 hj)
        exact phaseOn_ordinary ℙ hL b z e he r hr hν hF h32' h12 hx hj'.1 (by exact_mod_cast hj'.2)
      · exact phaseOn_terminal ℙ hL b z e he r hr hν hF h32' h12 hx rfl (fun a => (hς a).1) (fun a => (hς a).2) b') t0
  have m1 : ∀ j ∈ Ico 1 J, (Sum.inl j : ℕ ⊕ Bool) ∈ (typesJ J : Set (ℕ ⊕ Bool)) := fun j hj =>
    Finset.mem_coe.2 (Finset.inl_mem_disjSum.2 (Finset.mem_Ico.2 hj))
  have m2 : ∀ b, (Sum.inr b : ℕ ⊕ Bool) ∈ (typesJ J : Set (ℕ ⊕ Bool)) := fun b =>
    Finset.mem_coe.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ b))
  have hK0 : ∀ w ∈ CRect x₁ x₂ 0 τ, w.re ≠ 0 ∧ |w.im| < π * (row α J).c := fun w hw => by
    obtain ⟨m1, m2⟩ := mem_CRect₀ hw
    exact ⟨t2 ⟨by linarith [m1.1], by linarith [m1.2]⟩, by linarith⟩
  obtain ⟨γ, hγ, H⟩ := contours_rowsJ ℙ hh hh' (CRect_compact _ _ _ _) p' g4 hJ b z e r hν (fun f ε hε => by
    rw [cylE_eq hL]
    exact (Inv.thmA_rational_of_est ℙ hJ hd e he r hr hν hF h32 hIs h523).2.2.2 f hε) hK0
  obtain ⟨k, p₀, k1, k2, k3⟩ := H.countJ ℙ hh hh' hF hJ hK0 (fun a => (hς a).2) (g6.mono fun a h1 j hj => h1 _ (m1 j hj))
    (g6.mono fun a h1 b' _ => h1 _ (m2 b')) g3 (g7.mono fun a h1 j hj => h1 _ (m1 j hj)) (g7.mono fun a h1 b' _ => h1 _ (m2 b'))
  exact ⟨τ, ς, k, k', p₀, p', γ, g1, hγ, hς, k1, k2, g5, k3⟩

end FromEst

#print axioms hol_cycle
#print axioms psiL_hol
#print axioms phaseOn_ordinary
#print axioms phaseOn_terminal
#print axioms local_irrational_of_est
#print axioms local_rational_of_est
end XXZ.AnnalsGibbs.TBA.Trunc
end
