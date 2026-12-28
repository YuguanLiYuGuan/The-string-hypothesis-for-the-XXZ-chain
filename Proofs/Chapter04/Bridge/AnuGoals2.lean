import Bridge.StepsAngleTay
import Bridge.StepsAxisResp
import Bridge.StepsBase
import Bridge.StepsEnergy
import Bridge.HamiltonLines
import Bridge.ThmAiii
import Bridge.FieldZ
import Bridge.LinesAxisThm

/-!
Goals of the ANU account in their notation, from the declarations of the bridge: the physical response of the extra pair and the
physical ensembles, groups R and E of their file `notes/REQUESTS.md`, section "Requests for independent verification of the
reported revision", in the state of 2026-12-26.  Group P is in `AnuGoals.lean`.

The physical functions d_D of (3.12) are `AxPass.dRat b z D` at Δ = 1, `AxPass.dSin hΔ b z D` for Δ > 1 and
`dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z` for Δ = cos πα, D = D_k.  The function I_D of (3.15) is `Inv.ID`.

* `response_isotropic`, `response_easyAxis`, `response_easyPlane`: Im d_D/π is `Model.fTBA` resp. `Plane.fDf` off the excluded
  points, for all real b and z, and has the limit f_D(0) at x = 0.
* `trace_isotropic`, `trace_easyAxis`, `trace_easyPlane`: for the same d there is exactly one function I with the data (3.16); off
  the excluded points it is I_D of (3.15), and its normal derivative holds for all real x.
* `respAngle`: `Plane.RespAngle` for the physical d at an irrational angle.  For rational angles see `Bridge.respPlane`, and for
  the axis `PairAxis.respLine_dRat` and `PairAxis.respCirc_half`.
* Group E: the names of the theorems are the `#check` lines at the end.  Lengths are n + 2 there.

There is no premise about the chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Anu

/-! ### Group R -/

section Axis
open AxPass (dRat dSin)
open Inv (ID edge0 edgeD NormalLine NormalCirc)
open Axis (lineHeights circHeights)

/-- f_{k+1} = s * (a_k - a_{k+2}) - 2s * H_k is continuous. -/
private theorem fAx_continuous {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (M : Model X μ) {H : ℕ → X → ℝ} {m : ℕ} (hH : BM (H (m+1))) : Continuous (M.fAx H (m+1)) := by
  have h1 : Continuous (M.S.cv fun y => M.a (m+1) y - M.a (m+1+2) y) := M.S.cv_continuous ((M.a_bm m).sub (M.a_bm (m+2)))
  have h2 : Continuous (M.S.cv (H (m+1))) := M.S.cv_continuous hH
  exact h1.sub (continuous_const.mul h2)

/-- **REQUESTS.md, R, Δ = 1**: the conclusion of `Column.response_of_chain_isotropic` for the physical function d_{k+1} = `dRat`
of (3.12), for every k ≥ 1, all real b, z and x ≠ 0.  The extra pair at x = 0 is excluded (04_inversion.tex:19-21); the limit at
x = 0 is f_{k+1}(0). -/
theorem response_isotropic {z : ℝ} {l T : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b))
    (hT : ∀ b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l b j x)) (T b)) (b : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    let f := Model.fTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2)))
      (l b) (T b) k
    (∀ x : ℝ, x ≠ 0 → dRat b z (k+1) x = ((π * f x : ℝ) : ℂ) * Complex.I ∧ (dRat b z (k+1) x).im / π = f x) ∧
    Tendsto (fun x : ℝ => (dRat b z (k+1) x).im / π) (𝓝[≠] 0) (𝓝 (f 0)) := by
  intro f
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hf : f = lineModel.fAx (holes (l b) (T b)) (m+1) := by
    funext x
    obtain ⟨hs, ha, -⟩ := line_kernels
    rw [← Column.fTBA_fAx, hs, ha]
  have h1 : ∀ x : ℝ, x ≠ 0 → dRat b z (m+1+1) x = ((π * f x : ℝ) : ℂ) * Complex.I := fun x hx => by
    rw [hf]; exact (Steps.pair_coeff_isotropic hl hT hk hx).2 b
  have h2 : ∀ x : ℝ, x ≠ 0 → (dRat b z (m+1+1) x).im / π = f x := fun x hx => by
    rw [h1 x hx, Complex.mul_I_im, Complex.ofReal_re, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  refine ⟨fun x hx => ⟨h1 x hx, h2 x hx⟩, Tendsto.congr' (eventually_nhdsWithin_of_forall fun x hx => (h2 x hx).symm) ?_⟩
  rw [hf]
  exact ((fAx_continuous lineModel (Axis.line_holes (hl b) (hT b) m).2).tendsto 0).mono_left nhdsWithin_le_nhds

/-- **REQUESTS.md, R, Δ = 1, the function I**: there is exactly one family I with the data (3.16) of the physical d, harmonic for
|y| < 1 and zero at y = 0, with ∂_yI_D(x,0) = π(a_D(x) + Im d_D(x)/π) for x ≠ 0.  For x ≠ 0 it is the function of (3.15),
I_D(x,y) = (H_D - H_0)/2 + ∫_0^y Im d_D(x+ih) dh, H_i = log|u_i|, and ∂_yI_{n+1} = π(C_y/C)(a_n - H_n) for all real x. -/
theorem trace_isotropic {z : ℝ} {l T : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b))
    (hT : ∀ b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l b j x)) (T b)) (b : ℝ) :
    ∃ I : ℕ → ℝ → ℝ → ℝ, NormalLine (fun D x => dRat b z D x) I ∧
      (∀ n (x y : ℝ), x ≠ 0 → |y| < 1 →
        I (n+2) x y = ID (edge0 id 1 0 (n+2)) (edgeD id 1 0 (n+2)) (dRat b z (n+2)) (x + y * Complex.I)) ∧
      (∀ n (x y : ℝ), |y| < 1 → HasDerivAt (I (n+2) x)
        (π * conv volume (lineHeights.κ y) (fun u => lineModel.a (n+1) u - holes (l b) (T b) (n+1) u) x) y) ∧
      ∀ I', NormalLine (fun D x => dRat b z D x) I' → ∀ n (x y : ℝ), |y| < 1 → I' (n+1) x y = I (n+1) x y := by
  have hH : ∀ n, BM (holes (l b) (T b) (n+1)) := fun n => (Axis.line_holes (hl b) (hT b) n).2
  have h3 : ∀ D : ℕ, 2 ≤ D → ∀ x₀ : ℝ, x₀ ≠ 0 → Column.RespLine z (D-1) x₀ fun b => dRat b z D x₀ :=
    fun D hD x₀ hx => PairAxis.respLine_dRat hD hx z
  have h4 := fun I => Inv.normalLine_iff hH (d := fun D x => dRat b z D x)
    (fun n x hx => (h3 (n+2) (by omega) x hx).im_eq hl hT (by omega) b) (I := I)
  have hM := lineHeights.IM_momentum hH
  refine ⟨_, (h4 _).2 hM, fun n x y hx hy => ?_, fun n x y hy => hM.deriv n x hy, fun I' hI' n x y hy =>
    Axis.Heights.Momentum.unique lineHeights hH ((h4 I').1 hI') hM n x hy⟩
  have h5 : (x + y * Complex.I : ℂ) ∈ Inv.offLines 1 {0} := ⟨by simpa using hy, by simpa using hx⟩
  refine Eq.trans ?_
    (Inv.ID_isotropic (d := fun D b => dRat b z D) hl hT (fun D hD => AxPass.dRat_holomorphic b z hD) h3 n h5).symm
  congr 1 <;> simp

/-- **REQUESTS.md, R, Δ > 1**: the conclusion of `Column.response_of_chain_easyAxis` for the physical function d_{k+1} = `dSin`,
for every k ≥ 1, all real b, z and sin(x/2) ≠ 0; the limit at x = 0 is f_{k+1}(0). -/
theorem response_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {z : ℝ} {l T : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b))
    (hT : ∀ b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l b j x)) (T b)) (b : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    let f := Model.fTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (l b) (T b) k
    (∀ x : ℝ, Real.sin (x/2) ≠ 0 → dSin hΔ b z (k+1) x = ((π * f (x : Circ) : ℝ) : ℂ) * Complex.I ∧
      (dSin hΔ b z (k+1) x).im / π = f (x : Circ)) ∧
    Tendsto (fun x : ℝ => (dSin hΔ b z (k+1) x).im / π) (𝓝[≠] 0) (𝓝 (f 0)) := by
  intro f
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hf : f = (circleModel Δ hΔ).fAx (holes (l b) (T b)) (m+1) :=
    funext fun x => Column.fTBA_fAx (circleModel Δ hΔ) _ _ _ _
  have h1 : ∀ x : ℝ, Real.sin (x/2) ≠ 0 → dSin hΔ b z (m+1+1) x = ((π * f (x : Circ) : ℝ) : ℂ) * Complex.I := fun x hx => by
    rw [hf]; exact (Steps.pair_coeff_easyAxis (hΔ := hΔ) hl hT hk hx).2 b
  have h2 : ∀ x : ℝ, Real.sin (x/2) ≠ 0 → (dSin hΔ b z (m+1+1) x).im / π = f (x : Circ) := fun x hx => by
    rw [h1 x hx, Complex.mul_I_im, Complex.ofReal_re, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  have h3 : ∀ᶠ x : ℝ in 𝓝[≠] 0, Real.sin (x/2) ≠ 0 := by
    have h4 : ∀ᶠ x : ℝ in 𝓝 0, |x| < 1 := by simpa using (continuous_abs.tendsto (0:ℝ)).eventually (gt_mem_nhds (by simp))
    filter_upwards [self_mem_nhdsWithin, h4.filter_mono nhdsWithin_le_nhds] with x hx h5 h6
    have h7 := abs_lt.1 h5
    have h8 := Real.pi_gt_three
    have h9 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h6
    exact hx (show x = 0 by linarith)
  refine ⟨fun x hx => ⟨h1 x hx, h2 x hx⟩, Tendsto.congr' (h3.mono fun x hx => (h2 x hx).symm) ?_⟩
  rw [hf]
  have h5 : Continuous fun x : ℝ => (circleModel Δ hΔ).fAx (holes (l b) (T b)) (m+1) (x : Circ) :=
    (fAx_continuous (circleModel Δ hΔ) (Axis.Reg.of_circ (Axis.circ_holes hΔ (hl b) (hT b) m)).bm).comp
      (AddCircle.continuous_mk' _)
  exact (h5.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **REQUESTS.md, R, Δ > 1, the function I**: the statement of `trace_isotropic` with t = arcosh Δ, H_i = log|sin u_i| and the
exceptional set sin x = 0. -/
theorem trace_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {z : ℝ} {l T : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b))
    (hT : ∀ b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l b j x)) (T b)) (b : ℝ) :
    ∃ I : ℕ → Circ → ℝ → ℝ, NormalCirc Δ hΔ (fun D x => dSin hΔ b z D x) I ∧
      (∀ n (x y : ℝ), Real.sin x ≠ 0 → |y| < Real.arcosh Δ → I (n+2) (x : Circ) y =
        ID (edge0 Complex.sin (Real.arcosh Δ) 0 (n+2)) (edgeD Complex.sin (Real.arcosh Δ) 0 (n+2)) (dSin hΔ b z (n+2))
          (x + y * Complex.I)) ∧
      (∀ n (x : Circ) (y : ℝ), |y| < Real.arcosh Δ → HasDerivAt (I (n+2) x) (π * conv volume ((circHeights Δ hΔ).κ y)
        (fun u => (circleModel Δ hΔ).a (n+1) u - holes (l b) (T b) (n+1) u) x) y) ∧
      ∀ I', NormalCirc Δ hΔ (fun D x => dSin hΔ b z D x) I' → ∀ n (x : Circ) (y : ℝ), |y| < Real.arcosh Δ →
        I' (n+1) x y = I (n+1) x y := by
  have hc := Axis.circ_holes hΔ (hl b) (hT b)
  have hH : ∀ n, BM (holes (l b) (T b) (n+1)) := fun n => (Axis.Reg.of_circ (hc n)).bm
  have h3 : ∀ D : ℕ, 2 ≤ D → ∀ x₀ : ℝ, Real.sin x₀ ≠ 0 → Column.RespCirc Δ z (D-1) x₀ fun b => dSin hΔ b z D x₀ :=
    fun D hD x₀ hx => PairAxis.respCirc_dSin hΔ hD hx z
  have h4 := fun I => Inv.normalCirc_iff hΔ hc (d := fun D x => dSin hΔ b z D x)
    (fun n x hx => (h3 (n+2) (by omega) x hx).im_eq hΔ hl hT (by omega) b) (I := I)
  have hM := (circHeights Δ hΔ).IM_momentum hH
  refine ⟨_, (h4 _).2 hM, fun n x y hx hy => ?_, fun n x y hy => hM.deriv n x hy, fun I' hI' n x y hy =>
    Axis.Heights.Momentum.unique (circHeights Δ hΔ) hH ((h4 I').1 hI') hM n x hy⟩
  have h5 : (x + y * Complex.I : ℂ) ∈ Inv.offLines (Real.arcosh Δ) {x | Real.sin x = 0} :=
    ⟨by simpa using hy, by simpa using hx⟩
  refine Eq.trans ?_ (Inv.ID_easyAxis hΔ (d := fun D b => dSin hΔ b z D) hl hT
    (fun D hD => AxPass.dSin_holomorphic hΔ b z hD) h3 n h5).symm
  congr 1 <;> simp

end Axis

section Angle
open Plane Smooth
open Inv (ID edge0 edgeD dimR)

/-- **REQUESTS.md, R, easy plane**, 0 < α ≤ 1/2 rational or irrational, all real b, z, every row k of the table, D = D_k: the
first conclusions of `Plane.planeX_rational`, `Plane.planeX_irrational` for the physical function d_D of (3.12), whose centre is
raised by φ_D.  Im d_D/π = f_D of (4.28) for x ≠ 0, and the limit at the excluded point x = 0 is f_D(0). -/
theorem response_easyPlane {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α) :
    let d := dMean (dimR α k - 2) (π*α) (parityD α k) b z
    let f := fDf α (fun j => (hole α b z j).fn) k
    (∀ x : ℝ, x ≠ 0 → d x = Complex.I * ((π * f x : ℝ) : ℂ) ∧ (d x).im / π = f x) ∧
    Tendsto (fun x : ℝ => (d x).im / π) (𝓝[≠] 0) (𝓝 (f 0)) := by
  intro d f
  have h2 : ∀ x : ℝ, x ≠ 0 → (d x).im / π = f x := fun x hx => ((Steps.planeX_chain h0 h1 b z hk hk2).1 x hx).1
  exact ⟨fun x hx => ⟨Steps.imag_plane h0 h1 b z hk hk2 hx, h2 x hx⟩,
    Tendsto.congr' (eventually_nhdsWithin_of_forall fun x hx => (h2 x hx).symm)
      (((fX_ft h0 h1 b z hk hk2).1.1.cont.tendsto 0).mono_left nhdsWithin_le_nhds)⟩

/-- **REQUESTS.md, R, easy plane, the function I**: there is exactly one function I with the data `Plane.NormalData` of the
physical d_D, harmonic for |y| < πc_k, zero at y = 0 and with the normal derivative Im d_D plus that of the edge term for x ≠ 0.
For x ≠ 0 it is the function of (3.15), and ∂_yI = πC_{y/π}X_D with X_D of (4.28) for all real x. -/
theorem trace_easyPlane {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α) :
    let d := dMean (dimR α k - 2) (π*α) (parityD α k) b z
    ∃ I : ℝ → ℝ → ℝ, NormalData α k (fun x => d x) I ∧
      (∀ x y : ℝ, x ≠ 0 → |y| < π * (row α k).c → I x y = ID (edge0 Complex.sinh (π*α) (Ang.phD α k) (dimR α k))
        (edgeD Complex.sinh (π*α) (Ang.phD α k) (dimR α k)) d (x + y * Complex.I)) ∧
      (∀ x y : ℝ, |y| < π * (row α k).c → HasDerivAt (I x) (π * (mulC (XS α b z k) y x).re) y) ∧
      ∀ I', NormalData α k (fun x => d x) I' → ∀ x y : ℝ, |y| < π * (row α k).c → I' x y = I x y := by
  intro d
  have h2 := fun I => normalData_iff (I := I) h0 h1 hk hk2 fun x hx => ((Steps.planeX_chain h0 h1 b z hk hk2).1 x hx).1
  obtain ⟨e1, e2, e3, -, -⟩ := Ang.second_identity_easyPlane h0 h1 b z hk hk2
  refine ⟨_, (h2 _).2 e1, fun x y hx hy => ?_, e3, fun I' hI' => e2 I' ((h2 I').1 hI')⟩
  have e4 := (Steps.planeX_chain h0 h1 b z hk hk2).2.1 x
  obtain ⟨m, hm⟩ := Ang.phD_int α k
  have G := Inv.geo_plane (π*α) m (r := fun i : Fin 0 => i.elim0) ⟨1, fun i => i.elim0⟩
  rw [← hm] at G
  have e5 := (Inv.edges_row (D := dimR α k) Complex.differentiable_sinh G
    (fun ζ hζ => Inv.sinh_row (isLen_len h0 h1) hk hk2 hζ)).2.2.2.2 x
  have hs : IsPreconnected (Ioo (-(π * (row α k).c)) (π * (row α k).c)) := isPreconnected_Ioo
  have hy0 : (0:ℝ) ∈ Ioo (-(π * (row α k).c)) (π * (row α k).c) := by
    have := (abs_nonneg y).trans_lt hy
    exact ⟨by linarith, this⟩
  refine isOpen_Ioo.eqOn_of_deriv_eq hs (fun u hu => (e3 x u (abs_lt.2 hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => (e4 u hx (abs_lt.2 hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => (e3 x u (abs_lt.2 hu)).deriv.trans (e4 u hx (abs_lt.2 hu)).deriv.symm) hy0 ?_ (abs_lt.1 hy)
  beta_reduce
  rw [e1.zero x, show ((x:ℂ) + ((0:ℝ):ℂ) * Complex.I) = x by simp]
  unfold ID Inv.vertI
  rw [Complex.ofReal_im, intervalIntegral.integral_same, e5, Complex.conj_ofReal, sub_self, zero_div, add_zero]

/-- REQUESTS.md, R: `Plane.RespAngle` for the physical d at an irrational angle and x₀ ≠ 0, without a premise. -/
theorem respAngle {α b z x₀ : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) {k : ℕ} (hk : 1 ≤ k) (hx : x₀ ≠ 0) :
    RespAngle α b z k x₀ fun a b => dMean (dimR a k - 2) (π*a) (parityD a k) b z x₀ :=
  Bridge.respAngle_of_rational h0 h1 hi hk hx (Bridge.temperatures z _ b) fun _ h2 h3 h4 h5 =>
    Bridge.respPlane h2 h3 h4 hk h5 hx
end Angle

/-! ### Group E

The declarations below are the theorems themselves; nothing is restated.  E1: `Main.JointBasis`, `Lines.Roots`,
`LinesAxis.RootsZ`, `Lines.PresetRoots` and the existence theorems.  E2: `FieldZ.theorem_A*`.  E3: `theorem_A_iii_*`, `thermo_*`,
`Ham.hamilton_*`, `Ham.energy_*`, `Steps.energy_*`. -/

#check @Main.JointBasis
#check @Lines.Roots
#check @LinesAxis.RootsZ
#check @Lines.PresetRoots
#check @LinesAxis.exists_roots_isotropic
#check @LinesAxis.exists_roots_easyAxis
#check @FieldZ.exists_basis
#check @Rational.exists_basis
#check @FieldZ.theorem_A_isotropic
#check @FieldZ.theorem_A_easyAxis
#check @FieldZ.theorem_A
#check @FieldZ.theorem_A_large
#check @theorem_A_iii_isotropic
#check @theorem_A_iii_easyAxis
#check @theorem_A_iii_easyPlane
#check @theorem_A_iii_easyPlane_large
#check @thermo_isotropic
#check @thermo_easyAxis
#check @thermo_easyPlane
#check @thermo_easyPlane_large
#check @Ham.hamilton_isotropic
#check @Ham.hamilton_easyAxis
#check @Ham.hamilton_easyPlane
#check @Ham.energy_isotropic
#check @Ham.energy_easyAxis
#check @Ham.energy_easyPlane
#check @Steps.energy_isotropic
#check @Steps.energy_easyAxis
#check @Steps.energy_easyPlane
#check @Steps.energy_easyPlane_large

#print axioms response_isotropic
#print axioms trace_isotropic
#print axioms response_easyAxis
#print axioms trace_easyAxis
#print axioms response_easyPlane
#print axioms trace_easyPlane
#print axioms respAngle
end XXZ.AnnalsGibbs.TBA.Bridge.Anu
end
