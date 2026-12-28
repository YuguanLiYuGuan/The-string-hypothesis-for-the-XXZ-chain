import Bridge.SixState
import Bridge.SixPhase
import Bridge.SixPieceL
import AnnalsGibbs.ClaudeTBAMainHf
import AnnalsGibbs.ClaudeTBAMainHg

/-!
The available positions of the statement files (`Avail` for `rowPsi`, `endPsi` of `Bridge.SixState`) and those of the library
(`Pos` for `psiRow`, `psiP`, `psiL`).

The first are defined with the sums (2.8), F_ij = Q_iQ_j Σ_l h_l/(Q_lQ_{l+1}), which are not defined where Q vanishes at a vertex;
the second with the functions F_ij, holomorphic off the excluded lines, that extend these sums (`Inv.HolExt`).

* `fused_near`: near every point off the excluded lines the two agree except at isolated points.
* `avail_quot`: for a quotient Φ = A/B of continuous functions and Ψ = Φ near x, x excepted: `Avail Ψ x` implies `Pos Φ x`, and
  the converse holds if Φ(x) ≠ 0.
* `rowE`, `endE`, `posE`, `planeE`: the phase functions and the positions for the boundary terms `Lim.Ends` of the library, with
  `posAxis_eq`, `posPlane_eq`.
* `row_avail`, `end_avail` and the forms `axis_avail` (Δ ≥ 1) and `plane_avail` (an ordinary row, 0 < α ≤ 1/2).  All types at a
  rational angle are treated in `Bridge.SixChainEnd`.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lim Inv Plane
open Har (EdgeReg PsiO PsiT c₀_good)
open Trunc (psiRow rowSh psiP rowTau psiL lastTy lastTau lastTauV)

/-! ### The sums (2.8) and their extensions -/

section Near
variable {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {t : ℝ} {E : Set ℝ} {F : ℕ → ℕ → ℂ → ℂ}

/-- The zeros of an entire function with countably many zeros are isolated. -/
theorem zeros_near (hQ : Differentiable ℂ Q) (hZ : {v | Q v = 0}.Countable) (c w₀ : ℂ) : ∀ᶠ w in 𝓝[≠] w₀, Q (w + c) ≠ 0 := by
  have h1 : AnalyticAt ℂ (fun w => Q (w + c)) w₀ :=
    (hQ.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w + c)).analyticAt w₀
  refine h1.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h2 => ?_
  obtain ⟨U, hU, hUo, hw⟩ := eventually_nhds_iff.1 h2
  have h3 : {w : ℂ | Q (w + c) = 0}.Countable := hZ.preimage (add_left_injective c)
  obtain ⟨y, hy1, hy2⟩ := (h3.dense_compl ℝ).inter_open_nonempty U hUo ⟨w₀, hw⟩
  exact hy2 (hU y hy1)

/-- Near a point off the excluded lines the extension of the sum (2.8) is this sum, except at isolated points. -/
theorem fused_near (hF : HolExt h Q t E F) (hE : IsClosed E) (hQ : Differentiable ℂ Q) (hZ : {v | Q v = 0}.Countable)
    (hh : ∀ l, ContinuousOn (h l) {w | w.re ∉ E}) {i j : ℕ} (hij : i < j) {w₀ : ℂ} (hw : w₀.re ∉ E) :
    ∀ᶠ w in 𝓝[≠] w₀, fused h Q t i j w = F i j w := by
  have hq : ∀ l : ℕ, Continuous fun w : ℂ => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) := fun l =>
    hQ.continuous.comp (by fun_prop)
  let V : Set ℂ := {w | w.re ∉ E} ∩ ⋂ l ∈ Finset.Icc i j, {w | Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0}
  have hV : IsOpen V := (open_off hE).inter (isOpen_biInter_finset fun l _ => isOpen_ne_fun (hq l) continuous_const)
  have hne : ∀ w ∈ V, ∀ l ∈ Finset.Icc i j, Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0 := fun w hw l hl =>
    mem_iInter₂.1 hw.2 l hl
  have hg : ContinuousOn (fused h Q t i j) V := by
    refine ((hq i).mul (hq j)).continuousOn.mul (continuousOn_finsetSum _ fun l hl => ?_)
    have h1 := Finset.mem_Ico.1 hl
    refine ((hh l).mono inter_subset_left).div ((hq l).mul (hq (l+1))).continuousOn fun w hw => mul_ne_zero ?_ ?_
    · exact hne w hw l (Finset.mem_Icc.2 ⟨h1.1, h1.2.le⟩)
    · exact hne w hw (l+1) (Finset.mem_Icc.2 ⟨by omega, h1.2⟩)
  have h1 : V ∈ 𝓝[≠] w₀ := by
    filter_upwards [nhdsWithin_le_nhds ((open_off hE).mem_nhds hw), (Finset.eventually_all (Finset.Icc i j)).2 fun l _ =>
      zeros_near hQ hZ (((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) w₀] with w h2 h3
    exact ⟨h2, mem_iInter₂.2 h3⟩
  filter_upwards [h1] with w h2
  exact eq_off_countable hV hg ((hF.hol i j hij).continuousOn.mono inter_subset_left) (countable_verts hZ t)
    (fun w hw hn => (hF.eq i j hij w hw.1 (not_not.1 hn)).symm) h2

/-- An available position of a quotient that agrees near x with a quotient A/B of continuous functions. -/
theorem avail_quot {A B A' B' : ℂ → ℂ} {x : ℝ} (hA : ContinuousAt A x) (hB : ContinuousAt B x)
    (h : ∀ᶠ w in 𝓝[≠] (x : ℂ), A' w = A w ∧ B' w = B w) :
    (Avail (fun w => A' w / B' w) x → Pos (fun w => A w / B w) x) ∧
      (A x / B x ≠ 0 → Pos (fun w => A w / B w) x → Avail (fun w => A' w / B' w) x) := by
  have h1 : (fun w => A' w / B' w) =ᶠ[𝓝[≠] (x : ℂ)] fun w => A w / B w := h.mono fun w hw => by
    change A' w / B' w = A w / B w
    rw [hw.1, hw.2]
  constructor
  · intro h2
    change A x / B x = -((‖A x / B x‖ : ℝ) : ℂ)
    by_cases h3 : B x = 0
    · rw [h3]; simp
    · obtain ⟨y, hy, h4⟩ := (avail_iff h1 (hA.div hB h3)).1 h2
      change A x / B x = _ at h4
      rw [h4, norm_neg, Complex.norm_real, Real.norm_of_nonneg hy.le]
  · intro h2 h3
    exact (avail_iff h1 (hA.div hB (div_ne_zero_iff.1 h2).2)).2 ⟨‖A x / B x‖, norm_pos_iff.2 h2, h3⟩

end Near

/-! ### The phase functions for the boundary terms of the library -/

section Ends
variable (R : Regime) (e : Lim.Ends) (L : ℕ) (Q : ℂ → ℂ)

/-- Ψ_U of an ordinary row (`rowPsi`) for the boundary terms e. -/
def rowE (t' : ℝ) (u v : ℕ) (w : ℂ) : ℂ :=
  PsiO (e.h R.s R.c (R.t * Complex.I) L) (fused (e.h R.s R.c (R.t * Complex.I) L) Q R.t) u v
    (w + ((-(t' + 2 * v * R.t) : ℝ) : ℂ) * Complex.I)

/-- Ψ_U of a terminal type (`endPsi`) for the boundary terms e. -/
def endE (ω : ℂ) (t' : ℝ) (u v : ℕ) (w : ℂ) : ℂ :=
  PsiT ω (fused (e.h R.s R.c (R.t * Complex.I) L) Q R.t) u v (w + ((-t' : ℝ) : ℂ) * Complex.I)

theorem rowPsi_eq (e : Bdry) (t' : ℝ) (u v : ℕ) : rowPsi R e L Q t' u v = rowE R (e.toEnds L) L Q t' u v := by
  funext w
  unfold rowPsi rowE PsiO
  have h1 : w - ((t' + 2 * v * R.t : ℝ) : ℂ) * Complex.I = w + ((-(t' + 2 * v * R.t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp only [h1, Regime.h_eq, Regime.fused_eq]

theorem endPsi_eq (e : Bdry) (ω : ℂ) (t' : ℝ) (u v : ℕ) : endPsi R e L Q ω t' u v = endE R (e.toEnds L) L Q ω t' u v := by
  funext w
  unfold endPsi endE PsiT
  have h1 : w - (t' : ℂ) * Complex.I = w + ((-t' : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp only [h1, Regime.fused_eq]

/-- The available positions of the strings of length j for Δ ≥ 1 (`posAxis`). -/
def posE (j : ℕ) : Set ℝ := {x | Avail (rowE R e L Q (j * R.t) j 1) x}

theorem posAxis_eq (e : Bdry) (j : ℕ) : posAxis R e L Q j = posE R (e.toEnds L) L Q j := by
  unfold posAxis posE
  rw [rowPsi_eq]

open Classical in
/-- The available positions of the j-th recorded type for 0 < α ≤ 1/2 (`posPlane`). -/
def planeE (α : ℝ) (e : Lim.Ends) (L : ℕ) (Q : ℂ → ℂ) (m j : ℕ) : Set ℝ :=
  {x | Avail (if Reached α (j+1) then rowE (hyperbolic α) e L Q (height α j) (entry α j).u (other α j) else
    endE (hyperbolic α) e L Q ((-1) ^ (⌊α * ((entry α j).u + other α j : ℕ)⌋₊ * m)) (height α j) (entry α j).u (other α j)) x}

theorem posPlane_eq (α : ℝ) (e : Bdry) (m j : ℕ) : posPlane α e L Q m j = planeE α (e.toEnds L) L Q m j := by
  unfold posPlane planeE
  rw [rowPsi_eq, endPsi_eq]

end Ends

/-! ### Comparison off the excluded lines -/

/-- The properties of the weights 𝗌, 𝖼 and of the Baxter polynomials that are used off the lines Re w ∈ E. -/
structure Off (R : Regime) (E : Set ℝ) : Prop where
  closed : IsClosed E
  s : Differentiable ℂ R.s
  c : Differentiable ℂ R.c
  eta : (R.s (R.t * Complex.I)).re = 0
  reg : ∀ w : ℂ, w.re ∉ E → EdgeReg R.s R.c (R.t * Complex.I) w
  diff : ∀ {m : ℕ} (r : Fin m → ℂ ⊕ R.E), Differentiable ℂ (R.Q r)
  zeros : ∀ {m : ℕ} (r : Fin m → ℂ ⊕ R.E), {v | R.Q r v = 0}.Countable

theorem off_rational : Off rational {0} where
  closed := isClosed_singleton
  s := differentiable_id
  c := differentiable_const _
  eta := by change (((1:ℝ):ℂ) * Complex.I).re = 0; simp
  reg w hw := by
    have h1 : ((rational.t : ℝ) : ℂ) * Complex.I = Complex.I := by
      change ((1:ℝ):ℂ) * Complex.I = _
      rw [Complex.ofReal_one, one_mul]
    rw [h1]
    exact Har.reg_line hw
  diff r := (congrArg (Differentiable ℂ) (Main.Qline_eq r)).mp (Trunc.Qline_diff _)
  zeros r := (congrArg (fun Q : ℂ → ℂ => {v | Q v = 0}.Countable) (Main.Qline_eq r)).mp (Qline_zeros _)

theorem off_trigonometric (Δ : ℝ) : Off (trigonometric Δ) {x | Real.sin x = 0} where
  closed := isClosed_eq Real.continuous_sin continuous_const
  s := Complex.differentiable_sin
  c := Complex.differentiable_cos
  eta := Har.sin_eta _
  reg _ hw := Har.reg_circ hw
  diff r := (congrArg (Differentiable ℂ) (Main.Qcirc_eq (Δ := Δ) r)).mp (Trunc.Qcirc_diff _)
  zeros r := (congrArg (fun Q : ℂ → ℂ => {v | Q v = 0}.Countable) (Main.Qcirc_eq (Δ := Δ) r)).mp (Qcirc_zeros _)

theorem off_hyperbolic (α : ℝ) : Off (hyperbolic α) {0} where
  closed := isClosed_singleton
  s := Complex.differentiable_sinh
  c := Complex.differentiable_cosh
  eta := Har.sinh_eta _
  reg _ hw := Har.reg_plane hw
  diff r := (congrArg (Differentiable ℂ) (Regime.Qplane_eq (α := α) r)).mp (Trunc.Qplane_diff _)
  zeros r := (congrArg (fun Q : ℂ → ℂ => {v | Q v = 0}.Countable) (Regime.Qplane_eq (α := α) r)).mp (Qplane_zeros _)

section Rows
variable {R : Regime} {E : Set ℝ} (O : Off R E) (e : Lim.Ends) (L : ℕ) {m : ℕ} (r : Fin m → ℂ ⊕ R.E) {F : ℕ → ℕ → ℂ → ℂ}
  (hF : HolExt (e.h R.s R.c (R.t * Complex.I) L) (R.Q r) R.t E F)
include O

theorem Off.edge (l : ℕ) : ContinuousOn (e.h R.s R.c (R.t * Complex.I) L l) {w | w.re ∉ E} := by
  have h1 := (c₀_good e O.s O.c O.eta (U := {w | w.re ∉ E}) (fun w hw => O.reg w hw) l).2
  have h2 : Differentiable ℂ fun w : ℂ => R.s (w/2 + l*(R.t * Complex.I)) ^ (e.r * L) :=
    (O.s.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + l*(R.t * Complex.I))).pow _
  exact ((h1.mul h2.differentiableOn).congr fun w _ => e.h_eq _ _ _ L l w).continuousOn

include hF

/-- The extension and the sum on the line of the centres, displaced by τ. -/
theorem Off.near {i j : ℕ} (hij : i < j) (y : ℝ) {x : ℝ} (hx : x ∉ E) :
    ContinuousAt (fun w : ℂ => F i j (w + (y : ℂ) * Complex.I)) x ∧ ∀ᶠ w in 𝓝[≠] (x : ℂ),
      fused (e.h R.s R.c (R.t * Complex.I) L) (R.Q r) R.t i j (w + (y : ℂ) * Complex.I) = F i j (w + (y : ℂ) * Complex.I) := by
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re ∉ E := by simpa using hx
  have hc : ContinuousAt (fun w : ℂ => w + (y : ℂ) * Complex.I) x := by fun_prop
  constructor
  · exact ContinuousAt.comp (f := fun w : ℂ => w + (y : ℂ) * Complex.I)
      (((hF.hol i j hij).continuousOn).continuousAt ((open_off O.closed).mem_nhds hre)) hc
  · refine Tendsto.eventually (f := fun w : ℂ => w + (y : ℂ) * Complex.I) ?_
      (fused_near hF O.closed (O.diff r) (O.zeros r) (O.edge e L) hij hre)
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun w hw h => hw (add_right_cancel h))

/-- **An ordinary row**: an available position of the function `rowE` is one of the extension Ψ, and conversely if Ψ(x) ≠ 0. -/
theorem row_avail {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (t' : ℝ) {x : ℝ} (hx : x ∉ E) :
    (Avail (rowE R e L (R.Q r) t' u v) x →
      Pos (fun w => PsiO (e.h R.s R.c (R.t * Complex.I) L) F u v (w + ((-(t' + 2 * v * R.t) : ℝ) : ℂ) * Complex.I)) x) ∧
    (PsiO (e.h R.s R.c (R.t * Complex.I) L) F u v (x + ((-(t' + 2 * v * R.t) : ℝ) : ℂ) * Complex.I) ≠ 0 →
      Pos (fun w => PsiO (e.h R.s R.c (R.t * Complex.I) L) F u v (w + ((-(t' + 2 * v * R.t) : ℝ) : ℂ) * Complex.I)) x →
        Avail (rowE R e L (R.Q r) t' u v) x) := by
  obtain ⟨a1, b1⟩ := O.near e L r hF (show v < u+v by omega) (-(t' + 2 * v * R.t)) hx
  obtain ⟨a2, b2⟩ := O.near e L r hF (show 0 < u+2*v by omega) (-(t' + 2 * v * R.t)) hx
  obtain ⟨a3, b3⟩ := O.near e L r hF (show u+v+1 < u+2*v+1 by omega) (-(t' + 2 * v * R.t)) hx
  obtain ⟨a4, b4⟩ := O.near e L r hF (show 0 < v by omega) (-(t' + 2 * v * R.t)) hx
  have hh : ∀ l, ContinuousAt (fun w : ℂ => e.h R.s R.c (R.t * Complex.I) L l
      (w + ((-(t' + 2 * v * R.t) : ℝ) : ℂ) * Complex.I)) x := fun l =>
    ContinuousAt.comp (f := fun w : ℂ => w + ((-(t' + 2 * v * R.t) : ℝ) : ℂ) * Complex.I)
      ((O.edge e L l).continuousAt ((open_off O.closed).mem_nhds (by simpa using hx))) (by fun_prop)
  refine avail_quot ((a1.mul a2).mul a3) (((hh _).mul (hh _)).mul a4) ?_
  filter_upwards [b1, b2, b3, b4] with w c1 c2 c3 c4
  exact ⟨by rw [c1, c2, c3], by rw [c4]⟩

/-- **A terminal type**: the same for the function `endE`. -/
theorem end_avail {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (ω : ℂ) (t' : ℝ) {x : ℝ} (hx : x ∉ E) :
    (Avail (endE R e L (R.Q r) ω t' u v) x → Pos (fun w => PsiT ω F u v (w + ((-t' : ℝ) : ℂ) * Complex.I)) x) ∧
    (PsiT ω F u v (x + ((-t' : ℝ) : ℂ) * Complex.I) ≠ 0 →
      Pos (fun w => PsiT ω F u v (w + ((-t' : ℝ) : ℂ) * Complex.I)) x → Avail (endE R e L (R.Q r) ω t' u v) x) := by
  obtain ⟨a1, b1⟩ := O.near e L r hF (show 0 < u by omega) (-t') hx
  obtain ⟨a2, b2⟩ := O.near e L r hF (show u < u+v by omega) (-t') hx
  refine avail_quot (a1.const_mul ω) a2 ?_
  filter_upwards [b1, b2] with w c1 c2
  exact ⟨by rw [c1], c2⟩

/-- **Δ ≥ 1**: the positions of the strings of length j and those of the function `psiRow` of the library. -/
theorem axis_avail {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : x ∉ E) :
    (x ∈ posE R e L (R.Q r) j → Pos (psiRow (e.h R.s R.c (R.t * Complex.I) L) F R.t j) x) ∧
    (psiRow (e.h R.s R.c (R.t * Complex.I) L) F R.t j x ≠ 0 →
      Pos (psiRow (e.h R.s R.c (R.t * Complex.I) L) F R.t j) x → x ∈ posE R e L (R.Q r) j) := by
  have h1 := row_avail O e L r hF hj le_rfl (j * R.t) hx
  have h2 : ((-(j * R.t + 2 * (1:ℕ) * R.t) : ℝ) : ℂ) * Complex.I = rowSh R.t j := by unfold rowSh; push_cast; ring
  rw [h2] at h1
  exact h1

end Rows

/-! ### The easy plane -/

section Plane
variable {α : ℝ} (e : Lim.Ends) (L : ℕ) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) {F : ℕ → ℕ → ℂ → ℂ}
  (hF : HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) {0} F)

theorem height_row {j : ℕ} (hj : 1 ≤ j) (hr : Reached α j) : height α j = tU α j ∧ (entry α j).u = (row α j).u ∧
    other α j = (row α j).v := by
  obtain ⟨e1, e2, e3, e4, -⟩ := pair_eq α j hj
  have h1 : entry α j = ⟨(pair α j).u, (pair α j).A, (pair α j).σ⟩ := ite_eq_left hr
  have h2 : other α j = (pair α j).v := ite_eq_left hr
  unfold height tU
  rw [h1, h2]
  exact ⟨by rw [← e2, ← e3], e1, e4⟩

include hF

/-- **An ordinary row for 0 < α ≤ 1/2**: the positions of the j-th type and those of the function `psiP` of the library. -/
theorem plane_avail (h0 : 0 < α) (h : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hr : Reached α (j+1)) {x : ℝ} (hx : x ≠ 0) (m' : ℕ) :
    (x ∈ planeE α e L ((hyperbolic α).Q r) m' j →
      Pos (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F α j) x) ∧
    (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F α j x ≠ 0 →
      Pos (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F α j) x →
        x ∈ planeE α e L ((hyperbolic α).Q r) m' j) := by
  have hr' : Reached α j := fun i h1 h2 => hr i h1 (by omega)
  obtain ⟨e1, e2, e3⟩ := height_row hj hr'
  have hv : 1 ≤ (row α j).v := ((hr'.adm h0 h hj).inv j le_rfl).v_pos
  rw [Regime.Qplane_eq (α := α)] at hF
  have h1 := row_avail (off_hyperbolic α) e L r hF (u_pos α j hj) hv (tU α j) (x := x) hx
  have h2 : ∀ x, x ∈ planeE α e L ((hyperbolic α).Q r) m' j ↔
      Avail (rowE (hyperbolic α) e L ((hyperbolic α).Q r) (tU α j) (row α j).u (row α j).v) x := fun x => by
    unfold planeE
    rw [ite_eq_left hr, e1, e2, e3]
    exact Iff.rfl
  rw [h2]
  exact h1

omit hF in
/-- Q(w + 2πi) = (-1)^m Q(w) for the polynomials with m roots, those at the ends included. -/
theorem Qplane_turn (w : ℂ) : Qplane r (w + (2 * π : ℝ) * Complex.I) = (-1) ^ m * Qplane r w := by
  have h : ∀ i, facP (w + (2 * π : ℝ) * Complex.I) (r i) = -1 * facP w (r i) := fun i => by
    rcases r i with w' | b
    · change Complex.sinh _ = -1 * Complex.sinh _
      rw [show (w + (2 * π : ℝ) * Complex.I - w')/2 = (w - w')/2 + π * Complex.I by push_cast; ring, Complex.sinh_add_pi_mul_I]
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
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

end Plane

#print axioms fused_near
#print axioms axis_avail
#print axioms plane_avail
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
