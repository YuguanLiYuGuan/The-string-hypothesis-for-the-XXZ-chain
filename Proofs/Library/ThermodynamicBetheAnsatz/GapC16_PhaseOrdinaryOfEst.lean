import AnnalsGibbs.ClaudeTBAGapC2
import AnnalsGibbs.ClaudeTBAGapC15

/-!
The derivative of the phase p_U in the easy plane for complex w near a real interval (13b_precision.tex:60-78).

`phase_ordinary` and `phase_terminal` have the premises of `DPsi_ordinary` and `DPsi_terminal`: on a rectangle about
[x₁,x₂] - is, s = `hgtO α R` for an ordinary row and s = `hgtT α J` for the terminal pair, the functions
p_U' = σΨ_U'/(2πi rLΨ_U) converge in probability, uniformly on compact subsets, to a holomorphic function which on the line
Im w = -s is T_j.  In `phase_ordinary_of_est` and `phase_terminal_of_est` the premise (3.15) and the absence of zeros are replaced
by (P1), (P2), (P3), and the conclusion is Re p_U' ≥ c₁ > 0, |p_U'| ≤ C on a closed rectangle about [x₁,x₂] - is for any compact
interval [x₁,x₂] without the point 0.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Har
open Seg Lim Axis Inv Ang Plane Smooth
open scoped LogQuad

variable {α : ℝ} {Λ : ℕ∞} {J : ℕ}

/-! ### Along a sequence of samples -/

/-- One arc of Ψ_U along a sequence of samples whose root measures converge, with the limits at almost every point. -/
theorem arc_planeF (e : Ends) {n : ℕ → ℕ} (r : ∀ k, Fin (n k) → ℂ ⊕ Bool) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hφ1 : ∀ k, 1 ≤ φ k) {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h3 : Tendsto (fun k => sph (rootM (e.r * φ k) (cylP ∘ r k))) atTop (𝓝 (sph m₀)))
    {U : Set ℂ} (hU : IsOpen U) (h0 : ∀ w ∈ U, w.re ≠ 0) {F : ℕ → ℕ → ℕ → ℂ → ℂ} {S : Finset (ℕ × ℕ)}
    (hZ : ∀ k, ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) (Qplane (r k)) (π*α) S U (F k))
    {i j : ℕ} (hij : i < j) (hS : (i,j) ∈ S) {ψ : ℂ → ℝ} (har : HarmonicOnNhd ψ U)
    (hae : ∀ᵐ w : ℂ, w ∈ U → Tendsto (fun k => lg ((e.r * φ k : ℕ) : ℝ)
      (fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) (Qplane (r k)) (π*α) i j w)) atTop (𝓝 (ψ w))) :
    FLim U (fun k => ((e.r * φ k : ℕ) : ℝ)) (fun k => F k i j) ψ := by
  refine ⟨arc_plane e r hφ hφ1 h3 hU h0 hZ hij hS har hae, ?_⟩
  have hQ' : ∀ᵐ w : ℂ, ∀ l k : ℕ, Qplane (r k) (w + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I) ≠ 0 :=
    ae_all_iff.2 fun l => ae_all_iff.2 fun k => (ae_shiftC (Qplane_ae (e.r * φ k) (r k)) _).mono fun w hw => hw.1
  filter_upwards [hQ', hae] with w a1 a2 hw
  exact (a2 hw).congr fun k => by rw [((hZ k _ hS).2 w hw).2 fun l => a1 l k]

/-- The edge factors h_l along a sequence of lengths. -/
theorem edge_planeF (e : Ends) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hφ1 : ∀ k, 1 ≤ φ k) {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ w ∈ U, w.re ≠ 0) (l : ℕ) :
    FLim U (fun k => ((e.r * φ k : ℕ) : ℝ)) (fun k => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k) l)
      fun w => Real.log ‖Complex.sinh (w/2 + l * ((π*α : ℝ) * Complex.I))‖ :=
  ⟨(nlim_h e Complex.differentiable_sinh Complex.differentiable_cosh (sinh_eta (π*α)) hU (fun w hw => reg_plane (h0 w hw)) hφ
    hφ1 l).1, Eventually.of_forall fun w hw => h_lim e Complex.differentiable_sinh Complex.differentiable_cosh
      (sinh_eta (π*α)) hφ (reg_plane (h0 w hw)) l⟩

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

section FromLimits
variable (hL : IsLen α Λ) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
  (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
  (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ x, I j x 0 = 0)
  (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
  {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  (h315 : LimitABp Λ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
    fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
include hL hI hI0 hId hr hν h315

/-- **The phase of an ordinary row near a real interval, 0 < α < 1/2** (13b_precision.tex:60-78): under the premises of
`DPsi_ordinary` p_U' converges in probability to the holomorphic extension of T_R, uniformly on compact subsets of the rectangle
of half-width min(τ, πc_R, πc_{R+1}) about [x₁,x₂] - is_R, s_R = `hgtO α R`. -/
theorem phase_ordinary {R : ℕ} (h1 : 1 ≤ R) (h2 : ((R+1:ℕ):ℕ∞) ≤ Λ) {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {x₁ x₂ τ : ℝ} (hτ : 0 < τ)
    (h0 : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      (arcsO (row α R).u (row α R).v) (Rect x₁ x₂ (hgtO α R) τ) (F L ω)}) atTop (𝓝 0)) :
    PhaseLim P (row α R).σ (fun L => ((e.r * L : ℕ) : ℝ)) (fun L ω =>
      PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α R).u (row α R).v) (TE α b z R) x₁ x₂
      (hgtO α R) (min τ (min (π * (row α R).c) (π * (row α (R+1)).c))) := by
  have hπ := Real.pi_pos
  obtain ⟨hc, hd, hA, hA1⟩ := row_data hL h1 (lt_of_succ h2).le
  have hc' := (row_data hL (show 1 ≤ R+1 by omega) h2).1
  have hv : 1 ≤ (row α R).v := ((hL.adm h1 (lt_of_succ h2).le).inv R le_rfl).v_pos
  have hu : 1 ≤ (row α R).u := u_pos α R h1
  obtain ⟨⟨m, hm⟩, ⟨k₀, hk₀⟩⟩ := phase_int α R
  set s₀ := hgtO α R with hs₀
  have es : s₀ = π * (1 - (row α R).σ * (row α R).A) + 2 * (row α R).v * (π*α) := rfl
  have hdd : (row α R).d = (row α R).A - (row α R).c := rfl
  set τ' := min τ (min (π * (row α R).c) (π * (row α (R+1)).c)) with hτ'
  have t0 : 0 < τ' := lt_min hτ (lt_min (by positivity) (by positivity))
  have t1 : τ' ≤ τ := min_le_left _ _
  have t2 : τ' ≤ π * (row α R).c := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : τ' ≤ π * (row α (R+1)).c := (min_le_right _ _).trans (min_le_right _ _)
  set U := Rect x₁ x₂ s₀ τ' with hUdef
  have hU : IsOpen U := Rect_open _ _ _ _
  have hU0 : ∀ w ∈ U, w.re ≠ 0 := fun w hw => h0 w.re ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
  have bd : |(row α R).σ * π * (row α R).d| = π * (row α R).d := by rw [mul_assoc, sg_abs', abs_of_nonneg (by positivity)]
  obtain ⟨hJU, hJV⟩ := harm_UV hL b z h1 (lt_of_succ h2).le
  have hJD := (exists_I hL b z (show 1 ≤ R+1 by omega) h2).1
  -- the four limits are harmonic near the interval
  have a1 := (harm_Th2 s₀ ((row α R).σ * π * (row α R).A) hU0).add ((harm_height hJU s₀).mono fun w hw => hw.2.trans_le t2)
  have a2 := (harm_Th2 s₀ ((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c) hU0).add
    ((harm_height hJD s₀).mono fun w hw => hw.2.trans_le t3)
  have a3 := (harm_Th3 s₀ ((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c) hU0).sub (by
    have h := harm_h2 hJV s₀ (-((row α R).σ * π * (row α R).d)) (U := U) fun w hw => by
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_neg, bd, hA, mul_add]; linarith [hw.2]
    simpa only [sub_eq_add_neg] using h : HarmonicOnNhd (fun w : ℂ => JV α (hE Λ α b z) R w.re
      (w.im + s₀ - (row α R).σ * π * (row α R).d)) U)
  have a4 := (harm_Th2 s₀ ((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c) hU0).add
    (harm_h2 hJV s₀ ((row α R).σ * π * (row α R).d) (U := U) fun w hw => by
      refine (abs_add_le _ _).trans_lt ?_
      rw [bd, hA, mul_add]; linarith [hw.2])
  have a5 := (harm_Th2 s₀ (-(π * ((row α R).σ * (row α R).A))) hU0).add
    (harm_Th2 s₀ (-((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c)) hU0)
  -- their combination is the exponent of |Ψ_U|
  have eψ : ∀ w : ℂ, psO α (hE Λ α b z) R w.re (w.im + s₀) =
      (Th w.re (w.im + s₀ + (row α R).σ * π * (row α R).A) + JU α (hE Λ α b z) R w.re (w.im + s₀) +
        (Th w.re (w.im + s₀ + ((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c)) +
          JD α (hE Λ α b z) (R+1) w.re (w.im + s₀)) +
        (Th w.re (w.im + s₀ - ((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c)) -
          JV α (hE Λ α b z) R w.re (w.im + s₀ - (row α R).σ * π * (row α R).d))) -
      (Th w.re (w.im + s₀ + -(π * ((row α R).σ * (row α R).A))) +
        Th w.re (w.im + s₀ + -((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c)) +
        (Th w.re (w.im + s₀ + ((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c)) +
          JV α (hE Λ α b z) R w.re (w.im + s₀ + (row α R).σ * π * (row α R).d))) := fun w => by
    unfold psO
    rw [show π * ((row α R).σ * (row α R).A) = (row α R).σ * π * (row α R).A by ring]
    simp only [← sub_eq_add_neg]
    ring
  have har : HarmonicOnNhd (fun w : ℂ => psO α (hE Λ α b z) R w.re (w.im + s₀)) U := by
    rw [show (fun w : ℂ => psO α (hE Λ α b z) R w.re (w.im + s₀)) = _ from funext eψ]
    exact ((a1.add a2).add a3).sub (a5.add a4)
  refine phaseLim_of (ψ := fun w : ℂ => psO α (hE Λ α b z) R w.re (w.im + s₀)) (sg_sq α R) t0 har (fun x => ?_) (fun x => ?_)
    fun K hK hKU ε hε => ?_
  · have e1 : ((x:ℂ) - s₀ * Complex.I).re = x := by simp
    have e2 : ((x:ℂ) - s₀ * Complex.I).im + s₀ = 0 := by simp
    rw [e1, e2, psO_zero]
  · simp only [line_re, line_im, sub_add_cancel]
    exact (psi_ordinary hL b z h1 h2 x).2
  refine prob_seq P hL b z hI hI0 hId e r hr hν h315 hZ fun φ ω m₀ hm₀ hφ hφ1 hB hZ' h3 h7 => ?_
  have hUZ : ∀ k, ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) (Qplane (r (φ k) (ω k))) (π*α)
      (arcsO (row α R).u (row α R).v) U (F (φ k) (ω k)) := fun k => (hZ' k).mono (Rect_mono t1)
  have hlim := h7.mono fun w hw (hwU : w ∈ U) => arcs_lim hL hw h1 h2 (y := w.im + s₀) (hwU.2.trans_le t2) (hwU.2.trans_le t3)
    (by rw [es]; ring)
  have nU := arc_planeF e (fun k => r (φ k) (ω k)) hφ hφ1 h3 hU hU0 hUZ (i := (row α R).v) (j := (row α R).u + (row α R).v)
    (by omega) (by simp [arcsO]) a1 (hlim.mono fun w hw hwU => (hw hwU).1)
  have nZ := arc_planeF e (fun k => r (φ k) (ω k)) hφ hφ1 h3 hU hU0 hUZ (i := 0) (j := (row α R).u + 2 * (row α R).v)
    (by omega) (by simp [arcsO]) a2 (hlim.mono fun w hw hwU => (hw hwU).2.1)
  have nP := arc_planeF e (fun k => r (φ k) (ω k)) hφ hφ1 h3 hU hU0 hUZ (i := (row α R).u + (row α R).v + 1)
    (j := (row α R).u + 2 * (row α R).v + 1) (by omega) (by simp [arcsO]) a3 (hlim.mono fun w hw hwU => (hw hwU).2.2.1)
  have nM := arc_planeF e (fun k => r (φ k) (ω k)) hφ hφ1 h3 hU hU0 hUZ (i := 0) (j := (row α R).v) (by omega) (by simp [arcsO])
    a4 (hlim.mono fun w hw hwU => (hw hwU).2.2.2)
  have hh := fun l => edge_planeF (α := α) e hφ hφ1 hU hU0 l
  have tot : FLim U (fun k => ((e.r * φ k : ℕ) : ℝ)) (fun k => PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k))
      (F (φ k) (ω k)) (row α R).u (row α R).v) _ := ((nU.mul nZ hU).mul nP hU).div
    (((hh ((row α R).u + (row α R).v)).mul (hh ((row α R).u + 2 * (row α R).v)) hU).mul nM hU) hU
  refine FLim.contra (N := fun k => ((e.r * φ k : ℕ) : ℝ)) (ψ := fun w : ℂ => psO α (hE Λ α b z) R w.re (w.im + s₀)) ?_ hU
    (sg_sq α R) hK hKU hε hB
  convert tot using 1
  funext w
  have e1 : Th w.re (w.im + 2 * (((row α R).u + (row α R).v : ℕ) : ℝ) * (π*α) - π) =
      Th w.re (w.im + s₀ + -(π * ((row α R).σ * (row α R).A))) := by
    rw [← Th_per w.re (w.im + s₀ + -(π * ((row α R).σ * (row α R).A))) (m - 1)]
    congr 1; rw [es]; push_cast; linear_combination (2 * π) * hm
  have e2 : Th w.re (w.im + 2 * (((row α R).u + 2 * (row α R).v : ℕ) : ℝ) * (π*α) - π) =
      Th w.re (w.im + s₀ + -((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c)) := by
    rw [← Th_per w.re (w.im + s₀ + -((row α R).σ * π * (row α R).d - (row α R).σ * π * (row α R).c)) (m - 1 + k₀)]
    congr 1; rw [es, hdd]; push_cast; linear_combination (2 * π) * hm + (2 * π) * hk₀
  rw [edge_Th, edge_Th, e1, e2]
  exact eψ w

/-- **The phase of the terminal pair near a real interval, α = p/s ≤ 1/2** (13b_precision.tex:60-78): under the premises of
`DPsi_terminal` p_U' converges in probability to the holomorphic extension of T_J, uniformly on compact subsets of the rectangle
of half-width min(τ, πc_J) about [x₁,x₂] - it_J, t_J = `hgtT α J`. -/
theorem phase_terminal (hΛ : Λ = J) {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {ς : ∀ L, Ω L → ℂ} (hς : ∀ L ω, ‖ς L ω‖ = 1)
    {x₁ x₂ τ : ℝ} (hτ : 0 < τ) (h0 : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      (arcsT (row α J).u (row α J).v) (Rect x₁ x₂ (hgtT α J) τ) (F L ω)}) atTop (𝓝 0)) :
    PhaseLim P (row α J).σ (fun L => ((e.r * L : ℕ) : ℝ)) (fun L ω => PsiT (ς L ω) (F L ω) (row α J).u (row α J).v)
      (TE α b z J) x₁ x₂ (hgtT α J) (min τ (π * (row α J).c)) := by
  subst hΛ
  have hJ := hL.complete
  have hπ := Real.pi_pos
  obtain ⟨hc, hd, hA', hA1⟩ := row_data hL hJ.one_le le_rfl
  have hA : (row α J).A = (row α J).c := by rw [hA', hJ.d_last, add_zero]
  have hv : 1 ≤ (row α J).v := (hJ.inv J le_rfl).v_pos
  have hu : 1 ≤ (row α J).u := u_pos α J hJ.one_le
  set s₀ := hgtT α J with hs₀
  have es : s₀ = π * (1 - (row α J).σ * (row α J).A) := rfl
  set τ' := min τ (π * (row α J).c) with hτ'
  have t0 : 0 < τ' := lt_min hτ (by positivity)
  have t1 : τ' ≤ τ := min_le_left _ _
  have t2 : τ' ≤ π * (row α J).c := min_le_right _ _
  set U := Rect x₁ x₂ s₀ τ' with hUdef
  have hU : IsOpen U := Rect_open _ _ _ _
  have hU0 : ∀ w ∈ U, w.re ≠ 0 := fun w hw => h0 w.re ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
  obtain ⟨hJU, hJV⟩ := harm_UV hL b z hJ.one_le le_rfl
  have a1 := (harm_Th2 s₀ ((row α J).σ * π * (row α J).A) hU0).add ((harm_height hJU s₀).mono fun w hw => hw.2.trans_le t2)
  have a2 := (harm_Th3 s₀ ((row α J).σ * π * (row α J).c) hU0).add
    ((harm_height hJV s₀).mono fun w hw => by rw [hA]; exact hw.2.trans_le t2)
  have eψ : ∀ w : ℂ, psT α (hE J α b z) J w.re (w.im + s₀) =
      Th w.re (w.im + s₀ + (row α J).σ * π * (row α J).A) + JU α (hE J α b z) J w.re (w.im + s₀) -
      (Th w.re (w.im + s₀ - (row α J).σ * π * (row α J).c) + JV α (hE J α b z) J w.re (w.im + s₀)) := fun w => by
    unfold psT
    rw [show π * ((row α J).σ * (row α J).c) = (row α J).σ * π * (row α J).c by ring, hA]
    ring
  have har : HarmonicOnNhd (fun w : ℂ => psT α (hE J α b z) J w.re (w.im + s₀)) U := by
    rw [show (fun w : ℂ => psT α (hE J α b z) J w.re (w.im + s₀)) = _ from funext eψ]
    exact a1.sub a2
  refine phaseLim_of (ψ := fun w : ℂ => psT α (hE J α b z) J w.re (w.im + s₀)) (sg_sq α J) t0 har (fun x => ?_) (fun x => ?_)
    fun K hK hKU ε hε => ?_
  · have e1 : ((x:ℂ) - s₀ * Complex.I).re = x := by simp
    have e2 : ((x:ℂ) - s₀ * Complex.I).im + s₀ = 0 := by simp
    rw [e1, e2, psT_zero]
  · simp only [line_re, line_im, sub_add_cancel]
    exact (psi_terminal hJ b z x).2
  refine prob_seq P hL b z hI hI0 hId e r hr hν h315 hZ fun φ ω m₀ hm₀ hφ hφ1 hB hZ' h3 h7 => ?_
  have hUZ : ∀ k, ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) (Qplane (r (φ k) (ω k))) (π*α)
      (arcsT (row α J).u (row α J).v) U (F (φ k) (ω k)) := fun k => (hZ' k).mono (Rect_mono t1)
  have hlim := h7.mono fun w hw (hwU : w ∈ U) => arcsT_lim hL hw hJ le_rfl (y := w.im + s₀) (hwU.2.trans_le t2) (by rw [es]; ring)
  have nU := arc_planeF e (fun k => r (φ k) (ω k)) hφ hφ1 h3 hU hU0 hUZ (i := 0) (j := (row α J).u) (by omega) (by simp [arcsT])
    a1 (hlim.mono fun w hw hwU => (hw hwU).1)
  have nV := arc_planeF e (fun k => r (φ k) (ω k)) hφ hφ1 h3 hU hU0 hUZ (i := (row α J).u) (j := (row α J).u + (row α J).v)
    (by omega) (by simp [arcsT]) a2 (hlim.mono fun w hw hwU => (hw hwU).2)
  refine FLim.contra (N := fun k => ((e.r * φ k : ℕ) : ℝ))
    (f := fun k w => F (φ k) (ω k) 0 (row α J).u w / F (φ k) (ω k) (row α J).u ((row α J).u + (row α J).v) w)
    (ψ := fun w : ℂ => psT α (hE J α b z) J w.re (w.im + s₀)) ?_ hU (sg_sq α J) hK hKU hε fun k => ?_
  · convert nU.div nV hU using 1
    exact funext eψ
  · obtain ⟨w, hw, h5⟩ := hB k
    refine ⟨w, hw, h5.trans (le_of_eq ?_)⟩
    have h6 : ς (φ k) (ω k) ≠ 0 := norm_ne_zero_iff.1 (by rw [hς]; exact one_ne_zero)
    unfold dph PsiT
    simp only [mul_div_assoc]
    rw [logDeriv_const_mul _ _ h6]

end FromLimits

/-! ### The second terminal type -/

/-- The logarithmic derivative of the multiplier m is bounded on compact sets away from Re w = 0, uniformly in the length. -/
theorem logDeriv_mult (e : Ends) {p : ℤ} {s : ℕ} (hp : (s:ℝ) * α = p) {U : Set ℂ} (hU : IsOpen U) (hU0 : ∀ w ∈ U, w.re ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M : ℝ, ∀ (L : ℕ), ∀ w ∈ K, ‖logDeriv (mult e ((π*α : ℝ) * Complex.I) L p s) w‖ ≤ M := by
  obtain ⟨g1, g2⟩ := mult_good e hp 0 hU0
  have g3 := g1.analyticOnNhd hU
  have g4 : ContinuousOn (logDeriv (mult e ((π*α : ℝ) * Complex.I) 0 p s)) K :=
    ((g3.deriv.continuousOn.div g1.continuousOn g2).mono hKU).congr fun w _ => logDeriv_apply _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn g4
  have g5 : ∀ (L : ℕ) (w : ℂ), logDeriv (mult e ((π*α : ℝ) * Complex.I) L p s) w =
      logDeriv (Ang.Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) e s) w := fun L w =>
    logDeriv_const_mul w _ (zpow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))
  exact ⟨M, fun L w hw => by rw [g5 L w, ← g5 0 w]; exact hM w hw⟩

/-- Ψ_V'/Ψ_V = -Ψ_U'/Ψ_U - m'/m (13b_precision.tex:41). -/
theorem logDeriv_psiV {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {t : ℝ} {U : Set ℂ} (hU : IsOpen U) {u v : ℕ} {F : ℕ → ℕ → ℂ → ℂ}
    (hZ : ZeroFree h Q t (arcsT u v) U F) {ς : ℂ} (hς : ς ≠ 0) {m : ℂ → ℂ} (hm : DifferentiableOn ℂ m U)
    (hm0 : ∀ w ∈ U, m w ≠ 0) {w : ℂ} (hw : w ∈ U) :
    logDeriv (PsiV ς m F u v) w = -logDeriv (PsiT ς F u v) w - logDeriv m w := by
  obtain ⟨a1, b1⟩ := hZ (0, u) (by simp [arcsT])
  obtain ⟨a2, b2⟩ := hZ (u, u+v) (by simp [arcsT])
  have hn := hU.mem_nhds hw
  have d1 := a1.differentiableAt hn
  have d2 := a2.differentiableAt hn
  have dm := hm.differentiableAt hn
  have n1 := (b1 w hw).1
  have n2 := (b2 w hw).1
  have e1 : logDeriv (PsiV ς m F u v) w = logDeriv (F u (u+v)) w - (logDeriv m w + logDeriv (F 0 u) w) := by
    change logDeriv ((fun w => ς * F u (u+v) w) / fun w => m w * F 0 u w) w = _
    rw [logDeriv_div (f := fun w => ς * F u (u+v) w) (g := fun w => m w * F 0 u w) w (mul_ne_zero hς n2)
      (mul_ne_zero (hm0 w hw) n1) (d2.const_mul ς) (dm.fun_mul d1), logDeriv_const_mul w ς hς]
    congr 1
    exact logDeriv_mul w (hm0 w hw) n1 dm d1
  have e2 : logDeriv (PsiT ς F u v) w = logDeriv (F 0 u) w - logDeriv (F u (u+v)) w := by
    change logDeriv ((fun w => ς * F 0 u w) / F u (u+v)) w = _
    rw [logDeriv_div (f := fun w => ς * F 0 u w) (g := F u (u+v)) w (mul_ne_zero hς n1) n2 (d1.const_mul ς) d2,
      logDeriv_const_mul w ς hς]
  rw [e1, e2]; ring

/-- **The phase of the second terminal type**: with p_V = -σ_J log Ψ_V/(2πi rL), the limit of p_V' is that of p_U'
(13b_precision.tex:37-43 and 60-78). -/
theorem phase_V (e : Ends) {p : ℤ} {u v : ℕ} (hp : ((u + v : ℕ) : ℝ) * α = p) {Q : ∀ L, Ω L → ℂ → ℂ} {t : ℝ}
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {ς : ∀ L, Ω L → ℂ} (hς : ∀ L ω, ς L ω ≠ 0) {T : ℝ → ℝ} {x₁ x₂ s τ τ' σ : ℝ}
    (h0 : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0) (hτ' : τ' ≤ τ) (hσ : σ * σ = 1)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Q L ω) t
      (arcsT u v) (Rect x₁ x₂ s τ) (F L ω)}) atTop (𝓝 0))
    (h : PhaseLim P σ (fun L => ((e.r * L : ℕ) : ℝ)) (fun L ω => PsiT (ς L ω) (F L ω) u v) T x₁ x₂ s τ') :
    PhaseLim P (-σ) (fun L => ((e.r * L : ℕ) : ℝ))
      (fun L ω => PsiV (ς L ω) (mult e ((π*α : ℝ) * Complex.I) L p (u+v)) (F L ω) u v) T x₁ x₂ s τ' := by
  obtain ⟨q, h1, h2, h3⟩ := h
  refine ⟨q, h1, h2, fun K hK hKU ε hε => ?_⟩
  set U := Rect x₁ x₂ s τ with hUd
  have hU : IsOpen U := Rect_open _ _ _ _
  have hU0 : ∀ w ∈ U, w.re ≠ 0 := fun w hw => h0 _ hw.1
  have hKU' : K ⊆ U := hKU.trans (Rect_mono hτ')
  obtain ⟨M, hM⟩ := logDeriv_mult e hp hU hU0 hK hKU'
  have hN : Tendsto (fun L => ((e.r * L : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp e.tendsto_rL
  have hs : ‖(σ:ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  have h4 := (h3 K hK hKU (ε/2) (half_pos hε)).add hZ
  rw [add_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hN.eventually (eventually_gt_atTop (max 0 (2 * M / ε)))] with L hL
  have hL0 : 0 < ((e.r * L : ℕ) : ℝ) := (le_max_left _ _).trans_lt hL
  have hL1 : 2 * M / ε < ((e.r * L : ℕ) : ℝ) := (le_max_right _ _).trans_lt hL
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  obtain ⟨w, hw, h5⟩ := hω
  by_cases hz : ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Q L ω) t (arcsT u v) U (F L ω)
  swap
  · exact Or.inr hz
  refine Or.inl ⟨w, hw, ?_⟩
  obtain ⟨m1, m2⟩ := mult_good e hp L hU0
  have e1 : dph (-σ) ((e.r * L : ℕ) : ℝ) (PsiV (ς L ω) (mult e ((π*α : ℝ) * Complex.I) L p (u+v)) (F L ω) u v) w =
      dph σ ((e.r * L : ℕ) : ℝ) (PsiT (ς L ω) (F L ω) u v) w +
        dph σ ((e.r * L : ℕ) : ℝ) (mult e ((π*α : ℝ) * Complex.I) L p (u+v)) w := by
    unfold dph
    rw [logDeriv_psiV hU hz (hς L ω) m1 m2 (hKU' hw)]
    push_cast; ring
  have e2 : ‖dph σ ((e.r * L : ℕ) : ℝ) (mult e ((π*α : ℝ) * Complex.I) L p (u+v)) w‖ ≤ ε/2 := by
    unfold dph
    rw [(div_two_pi_I _).2, norm_mul, hs, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0,
      div_div, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hL1
    have h6 := hM L w hw
    have h7 := Real.two_le_pi
    have h8 : 0 < ((e.r * L : ℕ) : ℝ) * ε := by positivity
    nlinarith
  beta_reduce at h5
  rw [e1] at h5
  have h6 := norm_add_le (dph σ ((e.r * L : ℕ) : ℝ) (PsiT (ς L ω) (F L ω) u v) w - q w)
    (dph σ ((e.r * L : ℕ) : ℝ) (mult e ((π*α : ℝ) * Complex.I) L p (u+v)) w)
  rw [sub_add_eq_add_sub] at h6
  linarith

/-! ### From the estimates of Section 3.2 -/

section FromEst
variable (hL : IsLen α Λ) (b z : ℝ) (e : Ends) (he : UnitTwist e) {n : ∀ L, Ω L → ℕ}
  (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
  {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
    (fDf α (fun i => (hole α b z i).fn) j) (d j)) {x₁ x₂ : ℝ}
include hL he hr hν hF h34

/-- **The phase of an ordinary row for 0 ≤ Δ < 1, from the estimates of Section 3.2** (13b_precision.tex:60-78).  Let R + 1 ≤ Λ,
and let [x₁,x₂] be a compact interval without the point 0.  Under the premises of `Inv.DPsi_ordinary_of_est`, on some rectangle
about [x₁,x₂] - is_R the functions p_U' = σ_R Ψ_U'/(2πi rLΨ_U) converge in probability, uniformly on compact subsets, to a
holomorphic function equal to T_R on the real line; and on a smaller closed rectangle Re p_U' ≥ c₁ > 0 and |p_U'| ≤ C with
probability tending to one. -/
theorem phase_ordinary_of_est {R : ℕ} (h1 : 1 ≤ R) (h2 : ((R+1:ℕ):ℕ∞) ≤ Λ) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    let Ψ := fun L ω => PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α R).u (row α R).v
    (∃ τ : ℝ, 0 < τ ∧ PhaseLim P (row α R).σ (fun L => ((e.r * L : ℕ) : ℝ)) Ψ (TE α b z R) x₁ x₂ (hgtO α R) τ) ∧
      PhaseBd P (row α R).σ (fun L => ((e.r * L : ℕ) : ℝ)) Ψ x₁ x₂ (hgtO α R) := by
  intro Ψ
  have hI := fun (j : ℕ) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ) => exists_I hL b z h1 h2
  have h315 := limitABp_of_est P hL b z e he r hr hF h34 fun j h1 h2 => ⟨(hI j h1 h2).1, (hI j h1 h2).2.1, (hI j h1 h2).2.2⟩
  have hR : (R:ℕ∞) ≤ Λ := (by exact_mod_cast Nat.le_succ R : (R:ℕ∞) ≤ ((R+1:ℕ):ℕ∞)).trans h2
  have c1 := mul_pos Real.pi_pos (hL.c_pos h1 hR)
  have c2 := mul_pos Real.pi_pos (hL.c_pos (show 1 ≤ R+1 by omega) h2)
  obtain ⟨τ, h3, h4, h5⟩ := exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx (lt_min c1 c2)
  have h6 := phase_ordinary P hL b z (fun j h1 h2 => (hI j h1 h2).1) (fun j h1 h2 => (hI j h1 h2).2.1)
    (fun j h1 h2 => (hI j h1 h2).2.2) e r hr hν h315 h1 h2 h3 (fun x hx' => h5 (Ioo_subset_Icc_self hx'))
    (zeroFree_ordinary e hr hF hL (fun j h1 h2 => (h34 j h1 h2).p1) h1 h2 (h4.trans_le (min_le_left _ _))
      (h4.trans_le (min_le_right _ _)) fun x hx' => h5 hx')
  have h7 := lt_min h3 (lt_min c1 c2)
  exact ⟨⟨_, h7, h6⟩, h6.bd h7 h12 fun x _ => (pos_all hL.pos hL.le_half b z R h1 (hL.eq_len ▸ hR) x).1⟩

/-- **The phases of the two terminal types, α = p/s ≤ 1/2, from the estimates of Section 3.2** (13b_precision.tex:37-43 and
60-78): the statements of `phase_ordinary_of_est` for p_U' = σ_J Ψ_U'/(2πi rLΨ_U) and for p_V' = -σ_J Ψ_V'/(2πi rLΨ_V), both
with the limit T_J, under the premises of `Inv.DPsi_terminal_of_est` and with the integer p = (u_J+v_J)α, which enters the
multiplier m of Ψ_V. -/
theorem phase_terminal_of_est (hΛ : Λ = J) {p : ℤ} (hp : (((row α J).u + (row α J).v : ℕ) : ℝ) * α = p)
    {ς : ∀ L, Ω L → ℂ} (hς : ∀ L ω, ‖ς L ω‖ = 1) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    let m := fun L => mult e ((π*α : ℝ) * Complex.I) L p ((row α J).u + (row α J).v)
    let ΨU := fun L ω => PsiT (ς L ω) (F L ω) (row α J).u (row α J).v
    let ΨV := fun L ω => PsiV (ς L ω) (m L) (F L ω) (row α J).u (row α J).v
    (∃ τ : ℝ, 0 < τ ∧ PhaseLim P (row α J).σ (fun L => ((e.r * L : ℕ) : ℝ)) ΨU (TE α b z J) x₁ x₂ (hgtT α J) τ ∧
      PhaseLim P (-(row α J).σ) (fun L => ((e.r * L : ℕ) : ℝ)) ΨV (TE α b z J) x₁ x₂ (hgtT α J) τ) ∧
      PhaseBd P (row α J).σ (fun L => ((e.r * L : ℕ) : ℝ)) ΨU x₁ x₂ (hgtT α J) ∧
      PhaseBd P (-(row α J).σ) (fun L => ((e.r * L : ℕ) : ℝ)) ΨV x₁ x₂ (hgtT α J) := by
  intro m ΨU ΨV
  subst hΛ
  have hJ := hL.complete
  have hI := fun (j : ℕ) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ (J:ℕ∞)) => exists_I hL b z h1 h2
  have h315 := limitABp_of_est P hL b z e he r hr hF h34 fun j h1 h2 => ⟨(hI j h1 h2).1, (hI j h1 h2).2.1, (hI j h1 h2).2.2⟩
  have c1 := mul_pos Real.pi_pos (hL.c_pos hJ.one_le le_rfl)
  obtain ⟨τ, h3, h4, h5⟩ := exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx c1
  have h5' : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0 := fun x hx' => h5 (Ioo_subset_Icc_self hx')
  have hZ := zeroFree_terminal e hr hF hJ (fun j h1 h2 => (h34 j h1 h2).p1) h4 fun x hx' => h5 hx'
  have h6 := phase_terminal P hL b z (fun j h1 h2 => (hI j h1 h2).1) (fun j h1 h2 => (hI j h1 h2).2.1)
    (fun j h1 h2 => (hI j h1 h2).2.2) e r hr hν h315 rfl hς h3 h5' hZ
  have h7 := lt_min h3 c1
  have hς0 : ∀ L ω, ς L ω ≠ 0 := fun L ω => norm_ne_zero_iff.1 (by rw [hς]; exact one_ne_zero)
  have h8 := phase_V P e hp hς0 h5' (min_le_left _ _) (sg_sq α J) hZ h6
  have hT : ∀ x ∈ Icc x₁ x₂, 0 < TE α b z J x := fun x _ =>
    (pos_all hL.pos hL.le_half b z J hJ.one_le (hL.eq_len ▸ le_rfl) x).1
  exact ⟨⟨_, h7, h6, h8⟩, h6.bd h7 h12 hT, h8.bd h7 h12 hT⟩

end FromEst

#print axioms phase_ordinary
#print axioms phase_terminal
#print axioms phase_V
#print axioms phase_ordinary_of_est
#print axioms phase_terminal_of_est
end XXZ.AnnalsGibbs.TBA.Har
end
