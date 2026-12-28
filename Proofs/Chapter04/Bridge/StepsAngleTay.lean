import Bridge.StepsAngleCol
import Bridge.StepsSplit
import AnnalsGibbs.ClaudeTBATayP6
import AnnalsGibbs.ClaudeTBATayP8

/-!
The Taylor coefficients of the columns of Section 3.3 at a rational angle α = p/s, 0 < α ≤ 1/2, and (4.28) for the functions d_D
and I_D of the chain (08_easyplane.tex:156-170, 307-333, 05_column.tex:49-58, 04_inversion.tex:362-376).

The temperature pairs have the displacements λ_i = 2i sin(πα)β_i.  The extra pair has a dimension D_k of the table, the centre
x₀ + iφ_{D_k}, x₀ ≠ 0, and the displacement λ.  The number n ≥ 0 of temperature pairs and the field z are arbitrary, and l(b) is
the solution of (4.22) at b, z.  `Taylor.mixed n F` is the derivative ∂_1⋯∂_n F at 0; log Λ is holomorphic near 0 (`log_plane`).

* `coeff_plane`: for n temperature pairs ∂_{β_1}⋯∂_{β_n} at β = 0 of δl_j(x) and of log Λ are the n-th derivatives at b = 0 of
  l_j(x; b) - l_j⁰ and of P(b) + bΔ, P from (4.27), and the latter is also that of p(b,z) + bΔ, the first line of (3.19).
* `derivs_plane`: p and P have the same derivatives of every order at b = 0, and p = P for all real b.
* `respond_coeff_plane`: with the extra pair, the coefficients of δl_j(x) at λ = 0 are those of l_j(x; b) - l_j⁰, and those of
  ∂_λδl_j(x) are those of u_j(x; b) = iπ(I - 𝒦q)⁻¹a^{(k)}(x₀ - ·).
* `pair_coeff_plane`: the coefficients of ∂_λ log Λ are those of d_{D_k}(x₀; b, z), the second line of (3.19), and those of
  iπf_{D_k}(x₀; b); d_{D_k} = iπf_{D_k} for all real b.
* `planeX_chain`: (4.28) for d_D and I_D at every angle 0 < α ≤ 1/2, rational or not.
There is no premise on the columns and none on the chain; the column with the extra pair exists (`exists_pair_plane`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real BoundedContinuousFunction ContDiff

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Distinct.ColumnTrace
open Plane Src Taylor
open Plane.Tay (TabC KC PhiC wC srcC mulQ rowC IsDir Family)
open StringsIX.QtmClose (Angle)
open StringsIX.QtmClose.Expansion
open Step61.Site.Fusion.Spin.MetricForm (Line.phase)
open ExtraPair (extT extR)

/-! ### One row as an analytic function of the source -/

section General
variable {α : ℝ} {J : ℕ}

/-- The value of a function on the table at the row i + 1 and the rapidity x. -/
def evT {J : ℕ} (i : Fin J) (x : ℝ) : TabC J →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin J => (ℝ →ᵇ ℂ)) i)

/-- **δl_j(x) as an analytic function of the source of a finite table.**  There is a function f, analytic near 0, with
f(Y - 𝒦Φ(Y)) = Y_j(x) for Y near 0.  Along the source 4πb sin(πα) e₁s_α of the temperature pairs it is l_j(x; b) - l_j⁰, and its
derivative there in the direction v is U_j(x) for the solution U = 𝒦(q(b)U) + v. -/
theorem exists_row (hC : Complete α J) (z : ℝ) (i : Fin J) (x : ℝ) : ∃ f : TabC J → ℂ, ContDiffAt ℂ ω f 0 ∧
    (∀ᶠ Y in 𝓝 (0 : TabC J), f (Y - KC α J (PhiC α z J Y)) = Y i x) ∧
    (∀ᶠ b : ℝ in 𝓝 0, f ((b:ℂ) • srcC hC.pos J) = wC α z J b i x) ∧
    ∀ v : TabC J, ∀ᶠ b : ℝ in 𝓝 0, ∀ U : TabC J, U = KC α J (mulQ α b z U) + v →
      fderiv ℂ f ((b:ℂ) • srcC hC.pos J) v = U i x := by
  obtain ⟨f, hf, h1, h2⟩ := (Tay.closed hC z).exists_value ((evT i x).comp (KC α J)) 0
  let M : TabC J →L[ℂ] TabC J × ℂ := (ContinuousLinearMap.id ℂ (TabC J)).prod (-(evT i x))
  have hM0 : M 0 = 0 := map_zero M
  have hf' : ContDiffAt ℂ ω (fun y => f (M y)) 0 := by
    have h3 : ContDiffAt ℂ ω f (M 0) := by rw [hM0]; exact hf
    exact h3.comp 0 M.contDiff.contDiffAt
  have hw := Tay.wC_tendsto hC z
  have key : ∀ᶠ b : ℝ in 𝓝 0, (b:ℂ) • srcC hC.pos J = wC α z J b - KC α J (PhiC α z J (wC α z J b)) :=
    (Tay.wC_eq hC z).mono fun b hb => (sub_eq_of_eq_add' hb).symm
  have e1 : ∀ Y : TabC J, (∀ r, f (Y - KC α J (PhiC α z J Y), r) =
      0 + ((evT i x).comp (KC α J)) (PhiC α z J Y) - r) → f (M (Y - KC α J (PhiC α z J Y))) = Y i x := fun Y h => by
    refine (h _).trans ?_
    change 0 + evT i x (KC α J (PhiC α z J Y)) - -(evT i x (Y - KC α J (PhiC α z J Y))) = evT i x Y
    rw [map_sub]; ring
  refine ⟨fun y => f (M y), hf', h1.mono e1, ?_, fun v => ?_⟩
  · filter_upwards [key, hw.eventually h1] with b h3 h4
    rw [h3]; exact e1 _ h4
  · have hd : ∀ᶠ y in 𝓝 (0 : TabC J), DifferentiableAt ℂ f (M y) :=
      (M.continuous.tendsto' 0 0 hM0).eventually ((hf.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp))
    have hb0 : Tendsto (fun b : ℝ => (b:ℂ) • srcC hC.pos J) (𝓝 0) (𝓝 0) := by
      have h3 : Continuous fun b : ℝ => (b:ℂ) • srcC hC.pos J := Complex.continuous_ofReal.smul continuous_const
      exact h3.tendsto' 0 0 (by rw [Complex.ofReal_zero, zero_smul])
    filter_upwards [key, hw.eventually h2, hw.eventually (Tay.PhiC_deriv α z J), hb0.eventually hd] with b h3 h4 h5 h6 U hU
    have h7 : ∀ V, fderiv ℂ (PhiC α z J) (wC α z J b) V = mulQ α b z V := by
      intro V; funext i; ext x
      rw [h5 i x _ (Tay.wC_apply z b i x) V, Tay.mulQ_apply, lE_apply, qP_shift α z (by omega)]
    have h8 : HasFDerivAt (fun y => f (M y)) ((fderiv ℂ f (M ((b:ℂ) • srcC hC.pos J))).comp M) ((b:ℂ) • srcC hC.pos J) :=
      h6.hasFDerivAt.comp _ M.hasFDerivAt
    rw [h8.fderiv, h3]
    refine (h4 _ U v (-(evT i x v)) (by rw [h7]; exact hU)).trans ?_
    rw [h7]
    change evT i x (KC α J (mulQ α b z U)) - -(evT i x v) = evT i x U
    conv_rhs => rw [hU, map_add]
    ring

/-- The restriction to the real axis of a function that is analytic near 0. -/
theorem real_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} (hf : ContDiffAt ℂ ω f 0) (v : E) :
    ContDiffAt ℝ ω (fun b : ℝ => f ((b:ℂ) • v)) 0 := by
  have h1 : ContDiffAt ℂ ω (fun c : ℂ => f (c • v)) 0 :=
    ContDiffAt.comp (0:ℂ) (f := fun c : ℂ => c • v) (g := f) (by simpa using hf) (contDiffAt_id.smul contDiffAt_const)
  have h2 : ContDiffAt ℝ ω (fun c : ℂ => f (c • v)) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]; exact h1.restrict_scalars ℝ
  exact ContDiffAt.comp (0:ℝ) (f := fun b : ℝ => (b:ℂ)) (g := fun c : ℂ => f (c • v)) h2 Complex.ofRealCLM.contDiff.contDiffAt

/-- b ↦ l_j(x; b) is real analytic near b = 0, and so are the solutions of U = 𝒦(q(b)U) + v. -/
theorem row_smooth (hC : Complete α J) (z : ℝ) (i : Fin J) (x : ℝ) :
    ContDiffAt ℝ ω (fun b : ℝ => (dev α b z (i+1)).fn x) 0 ∧
    ∀ (v : TabC J) (V : ℝ → TabC J), (∀ b, V b = KC α J (mulQ α b z (V b)) + v) → ContDiffAt ℝ ω (fun b : ℝ => V b i x) 0 := by
  obtain ⟨f, hf, -, h2, h3⟩ := exists_row hC z i x
  refine ⟨?_, fun v V hV => ?_⟩
  · have h4 : ContDiffAt ℝ ω (fun b : ℝ => wC α z J b i x) 0 :=
      (real_smooth hf (srcC hC.pos J)).congr_of_eventuallyEq (h2.mono fun b hb => hb.symm)
    exact Complex.reCLM.contDiff.contDiffAt.comp (0:ℝ) h4
  · have h4 : ContDiffAt ℂ ω (fun y => fderiv ℂ f y v) 0 := (hf.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const
    exact (real_smooth h4 (srcC hC.pos J)).congr_of_eventuallyEq ((h3 v).mono fun b hb => (hb _ (hV b)).symm)

/-- The sources of temperature pairs have one common derivative s at 0, and 2i sin(πα) s = 4π sin(πα) e₁s_α. -/
theorem thermal_source (hC : Complete α J) {n : ℕ} {S : Fin n → ℂ → TabC J × ℂ}
    (hS : ∀ ν, ∃ s, HasDerivAt (S ν) s 0 ∧ IsDir α J 1 0 s) : ∃ s : TabC J,
      (2 * Complex.I * (Real.sin (π*α) : ℝ)) • s = srcC hC.pos J ∧ ∀ ν, HasDerivAt (fun l => (S ν l).1) s 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsin : 0 < Real.sin (π*α) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hC.pos)
      (by nlinarith [Real.pi_pos, hC.le_half])
    have hg : (2 * Complex.I * (Real.sin (π*α) : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hsin.ne')
    exact ⟨(2 * Complex.I * (Real.sin (π*α) : ℝ))⁻¹ • srcC hC.pos J, smul_inv_smul₀ hg _, fun ν => ν.elim0⟩
  · obtain ⟨s, h1, h2⟩ := hS ⟨0, hn⟩
    refine ⟨s.1, congrArg Prod.fst (h2.thermal hC), fun ν => ?_⟩
    obtain ⟨t, h3, h4⟩ := hS ν
    rw [h4.unique h2] at h3
    exact (ContinuousLinearMap.fst ℂ (TabC J) ℂ).hasFDerivAt.comp_hasDerivAt (0:ℂ) h3

/-- The exact relations of the elimination express δl_j(x) by the source. -/
theorem row_map {ι : Type*} [Fintype ι] {z : ℝ} {k : ι → ℕ} {x₀ : ι → ℝ} {L : (ι → ℂ) → ℂ} {X : (ι → ℂ) → TabC J}
    {S : ι → ℂ → TabC J × ℂ} (F : Family α J z k x₀ L X S) {i : Fin J} {x : ℝ} {f : TabC J → ℂ}
    (hf : ∀ᶠ Y in 𝓝 (0 : TabC J), f (Y - KC α J (PhiC α z J Y)) = Y i x) :
    ∀ᶠ lam in 𝓝 0, X lam i x = f (∑ ν, (S ν (lam ν)).1) := by
  filter_upwards [F.small.eventually hf, F.elim] with lam h1 h2
  rw [← h1]
  exact congrArg f (sub_eq_of_eq_add' h2)

/-- The coefficients of δl for n temperature pairs. -/
theorem row_pairs (hC : Complete α J) {z : ℝ} {n : ℕ} {L : (Fin n → ℂ) → ℂ} {X : (Fin n → ℂ) → TabC J}
    {S : Fin n → ℂ → TabC J × ℂ} (F : Family α J z (fun _ => 1) (fun _ => 0) L X S) (i : Fin J) (x : ℝ) :
    mixed n (fun β : Fin n → ℂ => X (fun ν => 2 * Complex.I * (Real.sin (π*α) : ℝ) * β ν) i x) =
      iteratedDeriv n (fun b : ℝ => wC α z J b i x) 0 := by
  obtain ⟨f, hf, h1, h2, -⟩ := exists_row hC z i x
  obtain ⟨s, h3, h4⟩ := thermal_source hC F.deriv
  have h5 := (mixed_pairs hf (L := fun lam => X lam i x) (e := fun ν l => (S ν l).1) (fun ν => by rw [F.zero]; rfl) h4
    (row_map F h1) (2 * Complex.I * (Real.sin (π*α) : ℝ))).2
  rw [h3, EventuallyEq.iteratedDeriv_eq n h2] at h5
  exact h5

/-- The coefficients of δl and of ∂_λδl for one more pair of dimension D_k centred at x₀ + iφ_{D_k}. -/
theorem row_pair (hC : Complete α J) {z : ℝ} {n k : ℕ} {x₀ : ℝ} {L : (Fin (n+1) → ℂ) → ℂ} {X : (Fin (n+1) → ℂ) → TabC J}
    {S : Fin (n+1) → ℂ → TabC J × ℂ} (F : Family α J z (Fin.cons k fun _ : Fin n => 1) (Fin.cons x₀ fun _ => 0) L X S)
    {v : TabC J} (hv : ∀ i x, v i x = Complex.I * π * (aker α k (i+1) (x₀ - x) : ℝ)) {V : ℝ → TabC J}
    (hV : ∀ b, V b = KC α J (mulQ α b z (V b)) + v) (i : Fin J) (x : ℝ) :
    mixed n (fun β : Fin n → ℂ => X (Fin.cons 0 fun ν => 2 * Complex.I * (Real.sin (π*α) : ℝ) * β ν) i x) =
        iteratedDeriv n (fun b : ℝ => wC α z J b i x) 0 ∧
      mixed (n+1) (fun w : Fin (n+1) → ℂ => X (Fin.cons (w 0) fun ν => 2 * Complex.I * (Real.sin (π*α) : ℝ) * w ν.succ) i x) =
        iteratedDeriv n (fun b : ℝ => V b i x) 0 := by
  obtain ⟨f, hf, h1, h2, h6⟩ := exists_row hC z i x
  obtain ⟨s, h3, h4⟩ := thermal_source hC (S := fun ν : Fin n => S ν.succ) fun ν => F.deriv ν.succ
  obtain ⟨t, h7, h8⟩ := F.deriv 0
  have h9 : HasDerivAt (fun l => (S 0 l).1) v 0 := by
    have e : t.1 = v := by funext i; ext x; exact (h8.1 i x).trans (hv i x).symm
    rw [← e]
    exact (ContinuousLinearMap.fst ℂ (TabC J) ℂ).hasFDerivAt.comp_hasDerivAt (0:ℂ) h7
  have hz : ∀ ν, (S ν 0).1 = 0 := fun ν => by rw [F.zero]; rfl
  have hX := row_map F h1
  constructor
  · have h10 : ∀ᶠ β in 𝓝 (0 : Fin n → ℂ), X (Fin.cons 0 β) i x = f (∑ ν : Fin n, (S ν.succ (β ν)).1) := by
      filter_upwards [near hX] with β hβ
      rw [hβ.self_of_nhds, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hz, zero_add]
    have h5 := (mixed_pairs hf (L := fun β => X (Fin.cons 0 β) i x) (e := fun (ν : Fin n) l => (S ν.succ l).1)
      (fun ν => hz ν.succ) h4 h10 (2 * Complex.I * (Real.sin (π*α) : ℝ))).2
    rw [h3, EventuallyEq.iteratedDeriv_eq n h2] at h5
    exact h5
  · have h5 := (mixed_pairs_extra hf (L := fun lam => X lam i x) (e := fun ν l => (S ν l).1) hz h9 h4 hX
      (2 * Complex.I * (Real.sin (π*α) : ℝ))).2
    rw [h3, EventuallyEq.iteratedDeriv_eq n ((h6 v).mono fun b hb => hb _ (hV b))] at h5
    exact h5
end General

/-! ### The columns of the chain -/

section Columns
variable {α : ℝ} {J : ℕ} {a : Angle}

theorem scale_tendsto {n : ℕ} (g : ℂ) : Tendsto (fun β : Fin n → ℂ => fun ν => g * β ν) (𝓝 0) (𝓝 0) :=
  Continuous.tendsto' (by fun_prop) 0 0 (by funext i; simp)

theorem scale_cons {n : ℕ} (g : ℂ) :
    Tendsto (fun w : Fin (n+1) → ℂ => (Fin.cons (w 0) fun ν => g * w ν.succ : Fin (n+1) → ℂ)) (𝓝 0) (𝓝 0) :=
  Continuous.tendsto' (Continuous.finCons (by fun_prop) (by fun_prop)) 0 0 (by
    funext ν; refine Fin.cases ?_ (fun i => ?_) ν <;> simp)

/-- **log Λ is holomorphic in the displacements near 0** for every column of `ColPlane`, with the value log(2cosh(z/2)) at 0. -/
theorem log_plane {n : ℕ} {z : ℝ} {k : Fin n → ℕ} {x₀ : Fin n → ℝ} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ} (hC : Complete α J)
    (ha : a.t = π * α) (h : ColPlane α a z k x₀ T Tr) :
    (∀ᶠ lam in 𝓝 0, DifferentiableAt ℂ (fun lam => Complex.log (LamP α k x₀ Tr lam)) lam) ∧
      Complex.log (LamP α k x₀ Tr 0) = (Real.log (2 * Real.cosh (z/2)) : ℝ) := by
  obtain ⟨-, hp⟩ := angle_table hC ha
  obtain ⟨U, H⟩ := fusion_plane hC ha h
  refine ⟨H.logΛ_diff hC hp (h.dims hC), ?_⟩
  rw [H.Lam_zero hC.isLen (h.dims hC), Complex.ofReal_log (by positivity)]

/-- The coefficients of l(b) - l⁰ as real numbers. -/
theorem coeff_real (hC : Complete α J) (z : ℝ) (n : ℕ) (i : Fin J) (x : ℝ) :
    iteratedDeriv n (fun b : ℝ => wC α z J b i x) 0 = (iteratedDeriv n (fun b => lE α b z (i+1) x - lP0 α z (i+1)) 0 : ℝ) := by
  have h1 : (fun b : ℝ => lE α b z (i+1) x - lP0 α z (i+1)) = fun b => (dev α b z (i+1)).fn x := by
    funext b; rw [lE_apply, add_sub_cancel_left]
  rw [h1]
  exact iteratedDeriv_cast ((row_smooth hC z i x).1.of_le (by simp))

/-- **The Taylor coefficients for n temperature pairs at a rational angle** (08_easyplane.tex:307-317, 05_column.tex:49-58),
λ_i = 2i sin(πα)β_i, n ≥ 0.  Let l(b) be the solution of (4.22) and P(b) the function (4.27).  At β = 0 the derivative
∂_{β_1}⋯∂_{β_n} of δl_j(x) is the n-th derivative of l_j(x; b) - l_j⁰ at b = 0, for all rows j ≤ J_* and all real x, and that of
log Λ is the n-th derivative of P(b) + bΔ, Δ = cos πα, and also the one of p(b,z) + bΔ, the first line of (3.19). -/
theorem coeff_plane (hC : Complete α J) (ha : a.t = π * α) (z : ℝ) (n : ℕ) :
    (∀ j, 1 ≤ j → j ≤ J → ∀ x : ℝ, mixed n (fun β : Fin n → ℂ => dlP α J a.p z (fun _ => 1) (fun _ => 0)
        (redT n (colT (Physical.sinh a.t) a.nonzero z n)) j (fun i => 2 * Complex.I * Real.sin (π * α) * β i) x) =
      (iteratedDeriv n (fun b => lE α b z j x - lP0 α z j) 0 : ℝ)) ∧
    mixed n (fun β : Fin n → ℂ => Complex.log (LamP α (fun _ => 1) (fun _ => 0)
        (redT n (colT (Physical.sinh a.t) a.nonzero z n)) fun i => 2 * Complex.I * Real.sin (π * α) * β i)) =
      (iteratedDeriv n (fun b => Pr α b z + b * Real.cos (π * α)) 0 : ℝ) ∧
    mixed n (fun β : Fin n → ℂ => Complex.log (LamP α (fun _ => 1) (fun _ => 0)
        (redT n (colT (Physical.sinh a.t) a.nonzero z n)) fun i => 2 * Complex.I * Real.sin (π * α) * β i)) =
      (iteratedDeriv n (fun b => Gibbs.Bond.pressure b (Real.cos (π * α)) z + b * Real.cos (π * α)) 0 : ℝ) := by
  obtain ⟨-, hp⟩ := angle_table hC ha
  have h0 := ColPlane.thermal (α := α) (a := a) (z := z) n
  obtain ⟨U, H⟩ := fusion_plane hC ha h0
  have h2 := taylor_pressure hC hp H
  refine ⟨fun j hj hJ x => ?_, h2, h2.trans ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i : Fin J, j = i + 1 := ⟨⟨j-1, by omega⟩, by simp; omega⟩
    refine (mixed_congr ?_).trans ((row_pairs hC (Tay.family_plane H hC hp (h0.dims hC)) i x).trans (coeff_real hC z n i x))
    filter_upwards [(scale_tendsto _).eventually (elimination_plane H hC.isLen hp (h0.dims hC))] with β E
    exact (Tay.XC_apply E i x).symm
  · simp only [pressure_easyPlane hC.pos hC.le_half]

/-- **p and P have the same derivatives of every order at b = 0, and p = P for all real b** (08_easyplane.tex:312-317, 324-325),
0 < α ≤ 1/2, where p(b,z) is the free energy per site of the chain with Δ = cos πα and P the function (4.27). -/
theorem derivs_plane (h0 : 0 < α) (h1 : α ≤ 1/2) (z : ℝ) :
    (∀ n, iteratedDeriv n (fun b => Gibbs.Bond.pressure b (Real.cos (π * α)) z) 0 = iteratedDeriv n (fun b => Pr α b z) 0) ∧
      ∀ b, Gibbs.Bond.pressure b (Real.cos (π * α)) z = Pr α b z :=
  ⟨fun n => by simp only [pressure_easyPlane h0 h1], fun b => pressure_easyPlane h0 h1 b z⟩

variable {k : ℕ} {x₀ : ℝ}

/-- **The Taylor coefficients of the response at a rational angle** (08_easyplane.tex:307-320), for the extra pair of dimension
D_k, k ≤ J_*, centred at x₀ + iφ_{D_k}, x₀ ≠ 0.  For every real b let u(b) be the bounded continuous solution of
u = 𝒦(q(b)u) + iπa^{(k)}(x₀ - ·), q_j = ∂h_j/∂l_j at l_j(b), so that u = iπ(I - 𝒦q)⁻¹a^{(k)}(x₀ - ·); it is unique
(`Plane.Tay.lin_unique`) and real analytic near b = 0.  For every number n of temperature pairs, all rows j ≤ J_* and all real x:
the coefficients of δl_j(x) at λ = 0 are those of l_j(x; b) - l_j⁰, and those of ∂_λδl_j(x) at λ = 0 are those of u_j(x; b). -/
theorem respond_coeff_plane (hC : Complete α J) (ha : a.t = π * α) (z : ℝ) (hk : 1 ≤ k) (hk2 : k ≤ J) (hx : x₀ ≠ 0) :
    ∃ u : ℝ → ℕ → ℝ → ℂ, (∀ b, (∃ C, ∀ j x, ‖u b j x‖ ≤ C) ∧ (∀ j, Continuous (u b j)) ∧ ∀ j, 1 ≤ j → j ≤ J → ∀ x,
        u b j x = KPc α J (fun i y => (qP α z i (lE α b z i y) : ℂ) * u b i y) j x +
          Complex.I * π * (aker α k j (x₀ - x) : ℝ)) ∧
      (∀ j, 1 ≤ j → j ≤ J → ∀ x, AnalyticAt ℝ (fun b => u b j x) 0) ∧
      ∀ (n m : ℕ) (_ : dimD α k = m+1) (A : Extra.Line n m a z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I)) (j : ℕ),
        1 ≤ j → j ≤ J → ∀ x : ℝ,
        mixed n (fun β : Fin n → ℂ => dlP α J a.p z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) (extR A α k x₀) j
            (Fin.cons 0 fun i => 2 * Complex.I * Real.sin (π * α) * β i) x) =
          (iteratedDeriv n (fun b => lE α b z j x - lP0 α z j) 0 : ℝ) ∧
        mixed (n+1) (fun w : Fin (n+1) → ℂ => dlP α J a.p z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0)
            (extR A α k x₀) j (Fin.cons (w 0) fun i => 2 * Complex.I * Real.sin (π * α) * w i.succ) x) =
          iteratedDeriv n (fun b => u b j x) 0 := by
  obtain ⟨-, hp⟩ := angle_table hC ha
  obtain ⟨s, -, hs⟩ := Tay.srcP_deriv hC hk hk2 x₀
  choose V hV using fun b => Tay.lin_exists hC b z s.1
  have hj : ∀ j, 1 ≤ j → j ≤ J → ∃ i : Fin J, j = i + 1 := fun j h1 h2 => ⟨⟨j-1, by omega⟩, by simp; omega⟩
  refine ⟨fun b j x => rowC j (V b) x, fun b => ⟨⟨‖V b‖, fun j x => ?_⟩, fun j => (rowC j (V b)).continuous,
    fun j h1 h2 x => ?_⟩, fun j h1 h2 x => ?_, fun n m hd A j h1 h2 x => ?_⟩
  · refine ((rowC j (V b)).norm_coe_le_norm x).trans ?_
    by_cases h3 : 1 ≤ j ∧ j ≤ J
    · rw [Tay.rowC_of _ h3.1 h3.2]; exact norm_le_pi_norm (V b) _
    · have h4 : rowC j (V b) = 0 := by unfold rowC; rw [dite_eq_right h3]; rfl
      rw [h4, norm_zero]; exact norm_nonneg _
  · obtain ⟨i, rfl⟩ := hj j h1 h2
    have h3 : V b i x = KC α J (mulQ α b z (V b)) i x + s.1 i x := by nth_rewrite 1 [hV b]; rfl
    have h4 := Tay.KC_apply hC.isLen (mulQ α b z (V b)) i
      (f := fun j y => (qP α z j (lE α b z j y) : ℂ) * rowC j (V b) y) (fun l y => by rw [Tay.mulQ_apply, Tay.rowC_succ]) x
    beta_reduce
    rw [Tay.rowC_succ, h3, hs.1, h4]
  · obtain ⟨i, rfl⟩ := hj j h1 h2
    simp only [Tay.rowC_succ]
    exact ((row_smooth hC z i x).2 s.1 V hV).analyticAt
  · obtain ⟨i, rfl⟩ := hj j h1 h2
    have h0 := ColPlane.pair (n := n) (z := z) hk (by rw [← hC.isLen.eq_len]; exact_mod_cast hk2) hd hx A
    obtain ⟨U, H⟩ := fusion_plane hC ha h0
    have hE := elimination_plane H hC.isLen hp (h0.dims hC)
    obtain ⟨h3, h4⟩ := row_pair hC (Tay.family_plane H hC hp (h0.dims hC)) hs.1 hV i x
    simp only [Tay.rowC_succ]
    refine ⟨(mixed_congr ?_).trans (h3.trans (coeff_real hC z n i x)), (mixed_congr ?_).trans h4⟩
    · filter_upwards [(tendsto_cons.comp (scale_tendsto _)).eventually hE] with β E
      exact (Tay.XC_apply E i x).symm
    · filter_upwards [(scale_cons _).eventually hE] with w E
      exact (Tay.XC_apply E i x).symm

/-- **The Taylor coefficients of ∂_λ log Λ at a rational angle** (08_easyplane.tex:317-325, 05_column.tex:49-58), k ≤ J_*, x₀ ≠ 0.
For every n they are the n-th derivatives at b = 0 of d_{D_k}(x₀; b, z), the second line of (3.19), and of iπf_{D_k}(x₀; b), where
f_{D_k} = -s_α * r'_1 + Σ_j H_j * a_j^{(k)} for the solution of (4.22) at b, z.  And d_{D_k} = iπf_{D_k} for all real b.  Here
d_{D_k}(x₀; b, z) is the limit (3.12) at x₀ + iφ_{D_k}. -/
theorem pair_coeff_plane (hC : Complete α J) (ha : a.t = π * α) (z : ℝ) (hk : 1 ≤ k) (hk2 : k ≤ J) (hx : x₀ ≠ 0) :
    (∀ (n m : ℕ) (_ : dimD α k = m+1) (A : Extra.Line n m a z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I)),
      mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (LamP α (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0)
          (extR A α k x₀) (Fin.cons (w 0) fun i => 2 * Complex.I * Real.sin (π * α) * w i.succ))) =
        iteratedDeriv n (fun b => dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀) 0 ∧
      mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (LamP α (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0)
          (extR A α k x₀) (Fin.cons (w 0) fun i => 2 * Complex.I * Real.sin (π * α) * w i.succ))) =
        iteratedDeriv n (fun b : ℝ => ((π * fDf α (fun j => (hole α b z j).fn) k x₀ : ℝ) : ℂ) * Complex.I) 0) ∧
    ∀ b, dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀ =
      ((π * fDf α (fun j => (hole α b z j).fn) k x₀ : ℝ) : ℂ) * Complex.I := by
  obtain ⟨-, hp⟩ := angle_table hC ha
  have hk3 : (k:ℕ∞) ≤ len α := by rw [← hC.isLen.eq_len]; exact_mod_cast hk2
  have h1 : ∀ b, dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀ =
      ((π * fDf α (fun j => (hole α b z j).fn) k x₀ : ℝ) : ℂ) * Complex.I := fun b =>
    (imag_plane hC.pos hC.le_half b z hk hk3 hx).trans (mul_comm _ _)
  refine ⟨fun n m hd A => ?_, h1⟩
  obtain ⟨U, H⟩ := fusion_plane hC ha (ColPlane.pair (n := n) (z := z) hk hk3 hd hx A)
  have h2 := taylor_response hC hp hk hk2 x₀ H
  exact ⟨h2.trans (by simp only [h1]), h2⟩
end Columns

/-! ### (4.28) for the chain -/

section Continuation
open Inv (ID edge0 edgeD offLines dimR)
variable {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α)
include h0 h1 hj hj2

/-- d_{D_j} is holomorphic for |y| < πc_j, x ≠ 0. -/
theorem dMean_hol : DifferentiableOn ℂ (dMean (dimR α j - 2) (π*α) (parityD α j) b z) (offLines (π * (row α j).c) {0}) := by
  obtain ⟨ν, m, hν, hν', hm, hn, hz⟩ := AxPass.exists_density b z (Real.cos (π*α))
  have : ∀ L, Nonempty (Sector L (m L)) := fun L => Q.Generic.sector_index_nonempty (hm L)
  choose V f hV using fun L => exists_joint false L (m L) (π*α) 0 0
  choose q hF using fun L => (hV L).fixed
  exact (sec_plane hF h0 h1 hm hν hν' hn hz hj hj2).hol

/-- **(4.28) for the functions d_D and I_D of the chain** (08_easyplane.tex:156-170, 327-332, 464-466; 04_inversion.tex:362-376),
for 0 < α ≤ 1/2, rational or not, all real b, z and every row j, D = D_j.  I_D = (H_D - H_0)/2 + ∫_0^y Im d_D(x+ih) dh is the
function of (3.15), H_i = log|𝗌(u_i)|.  For x ≠ 0, Im d_D/π on the midline is f_D of (4.28), π⁻¹∂_yI_D(x,0) is X_D of (4.28),
and ∂_yI_D(x,y) = πC_{y/π}X_D(x) for |y| < πc_j.  Every function I with the data (3.16) satisfies this for all real x.
C_{y/π}X_D, with the transform cosh(yκ)X̂_D(κ), is real and continuous in (x,y) up to the edges |y| = πc_j. -/
theorem planeX_chain : let d := dMean (dimR α j - 2) (π*α) (parityD α j) b z
    let I := fun x y : ℝ => ID (edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j))
      (edgeD Complex.sinh (π*α) (Ang.phD α j) (dimR α j)) d (x + y * Complex.I)
    (∀ x : ℝ, x ≠ 0 → (d x).im / π = fDf α (fun i => (hole α b z i).fn) j x ∧
      HasDerivAt (I x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) ∧
    (∀ x y : ℝ, x ≠ 0 → |y| < π * (row α j).c → HasDerivAt (I x) (π * (Smooth.mulC (XS α b z j) y x).re) y) ∧
    (∀ I' : ℝ → ℝ → ℝ, NormalData α j (fun x => d x) I' → ∀ x y : ℝ, |y| < π * (row α j).c →
      HasDerivAt (I' x) (π * (Smooth.mulC (XS α b z j) y x).re) y) ∧
    (∀ x y : ℝ, |y| ≤ π * (row α j).c → (Smooth.mulC (XS α b z j) y x).im = 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => Smooth.mulC (XS α b z j) p.2 p.1) {p | |p.2| ≤ π * (row α j).c} := by
  intro d I
  have hL := isLen_len h0 h1
  have hc : 0 < π * (row α j).c := mul_pos Real.pi_pos (hL.c_pos hj hj2)
  have hd : ∀ x : ℝ, x ≠ 0 → d x = Complex.I * (π * fDf α (fun i => (hole α b z i).fn) j x : ℝ) := fun x hx =>
    imag_plane h0 h1 b z hj hj2 hx
  have hd1 : ∀ x : ℝ, x ≠ 0 → (d x).im = π * fDf α (fun i => (hole α b z i).fn) j x := fun x hx => by
    rw [hd x hx, Complex.im_mul_ofReal, Complex.I_im, one_mul]
  have hd2 : ∀ x : ℝ, x ≠ 0 → (d x).im / π = fDf α (fun i => (hole α b z i).fn) j x := fun x hx => by
    rw [hd1 x hx, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  obtain ⟨k, hk⟩ := Ang.phD_int α j
  have G := Inv.geo_plane (π*α) k (r := fun i : Fin 0 => i.elim0) ⟨1, fun i => i.elim0⟩
  rw [← hk] at G
  obtain ⟨g1, g2, g3, g4, g5⟩ := Inv.edges_row (D := dimR α j) Complex.differentiable_sinh G
    (fun ζ hζ => Inv.sinh_row hL hj hj2 hζ)
  obtain ⟨s1, s2, -, s4⟩ := Inv.ID_spec hc isClosed_singleton g1.differentiableOn (fun ζ hζ => g3 ζ hζ.1) g2.differentiableOn
    (fun ζ hζ => g4 ζ hζ.1) (fun ζ _ => g5 ζ) (dMean_hol h0 h1 b z hj hj2)
    (fun x hx => by rw [show dMean _ _ _ _ _ (x:ℂ) = _ from hd x hx, Complex.re_mul_ofReal, Complex.I_re, zero_mul])
  have he := fun x : ℝ => Ang.edge_kernel (hL.adm hj hj2) hj le_rfl x
  have hn : ∀ x : ℝ, x ≠ 0 → HasDerivAt (I x) ((d x).im + π * ((row α j).σ * KK (row α j).d x)) 0 := fun x hx =>
    s4 x hx _ ((he x).congr_of_eventuallyEq (Eventually.of_forall fun y => by
      beta_reduce; rw [← Inv.shiftD_wP]; rfl))
  have hI : NormalOff α j (fun x => d x) I := by
    refine ⟨fun w hw => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have e : (fun w : ℂ => I w.re w.im) = ID (edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j))
          (edgeD Complex.sinh (π*α) (Ang.phD α j) (dimR α j)) d := by
        funext w; change ID _ _ _ (w.re + w.im * Complex.I) = _; rw [Complex.re_add_im]
      rw [e]; exact s1 w hw
    · change ID _ _ _ (x + (0:ℝ) * Complex.I) = 0
      rw [Complex.ofReal_zero, zero_mul, add_zero]; exact s2 x hx
    · rw [(he x).deriv]; exact hn x hx
  obtain ⟨-, -, -, c2, c3⟩ := Ang.second_identity_easyPlane h0 h1 b z hj hj2
  refine ⟨fun x hx => ⟨hd2 x hx, (hn x hx).congr_deriv ?_⟩, fun x y hx hy => hI.deriv_eq h0 h1 hj hj2 hd2 hx hy,
    fun I' hI' x y hy => ?_, c2, c3⟩
  · rw [hd1 x hx]; unfold XDf; ring
  · have h2 := (normalData_iff h0 h1 hj hj2 hd2).1 hI'
    exact (Smooth.prop_4_6_continuation h0 h1 b z hj hj2 h2.harm h2.zero h2.normal).1 x y hy
end Continuation

#print axioms log_plane
#print axioms coeff_plane
#print axioms derivs_plane
#print axioms respond_coeff_plane
#print axioms pair_coeff_plane
#print axioms planeX_chain
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
