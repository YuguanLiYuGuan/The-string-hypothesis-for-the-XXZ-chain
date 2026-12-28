import Bridge.ImpNull
import Bridge.ImpSource
import AnnalsGibbs.ClaudeTBAGapC12

/-!
The first identity of (6.11) at a rational angle α = p/s, in the rows before the last (13c_distinct.tex:112-123).

For n temperature pairs with displacements λ_i = 2𝗌(η)β_i the eigenvalues 𝒯_D of `Bridge.fusionP` satisfy
e^{l_j} 𝒯_v(ξ + Dη) 𝒯_v(ξ - Dη) = 𝒯_u(ξ) 𝒯_{u+2v}(ξ) exactly (`row_exact`).  Up to functions whose derivatives of first order in
each β_i vanish at 0 (`Taylor.Null`), 𝒯_D/g_D^n is Z_D at the temperature β_1 + ⋯ + β_n by (6.8) (`extension`), and e^{l_j} is
the exponential of the solution l_j of (4.22) at b = β_1 + ⋯ + β_n (`null_row`).  Hence all derivatives at b = 0 of the two sides
of (6.11) agree, and both sides are real analytic in b.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter Set BoundedContinuousFunction
open scoped Topology Real ContDiff

namespace XXZ.AnnalsGibbs.TBA.Bridge.ImpZ
open XXZ.AnnalsGibbs.TBA.Taylor Distinct.ColumnTrace

/-! ### The row identity for the column -/

section Row
open Plane Plane.Src
variable {α : ℝ} {J p : ℕ} {z : ℝ} {ι : Type*} [Fintype ι] {k : ι → ℕ} {x₀ : ι → ℝ} {U : Set (ι → ℂ)}
  {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}

theorem row_alg {A B V₁ V₂ N R Cu Cd C₁ C₂ D : ℂ} (h1 : V₁ ≠ 0) (h2 : V₂ ≠ 0) (hR : R ≠ 0) (c1 : C₁ * C₂ = D)
    (c2 : Cu * Cd * R = D * N) : A * B / (V₁ * V₂) * (N / R) * ((V₁ * C₁) * (V₂ * C₂)) = (A * Cu) * (B * Cd) := by
  field_simp
  linear_combination A * B * N * c1 - A * B * c2

/-- e^{l_j} 𝒯_v(ξ + Dη) 𝒯_v(ξ - Dη) = 𝒯_u(ξ) 𝒯_{D+v}(ξ) for the column, where ξ = x + iφ_u and D = u + v, for j < J. -/
theorem row_exact (H : FusionP α J p z k x₀ U T Tr) (hL : IsLen α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) {lam : ι → ℂ}
    (hl : lam ∈ U) {j : ℕ} (hj : 1 ≤ j) (hJ : j < J) {x : ℂ} (hne : elP α J p k x₀ Tr j lam x ≠ 0) :
    elP α J p k x₀ Tr j lam x * (T (row α j).v lam (x + phU α j * Complex.I + dimD α j * etaP α) *
        T (row α j).v lam (x + phU α j * Complex.I - dimD α j * etaP α)) =
      T (row α j).u lam (x + phU α j * Complex.I) * T (dimD α j + (row α j).v) lam (x + phU α j * Complex.I) := by
  obtain ⟨-, s2, s3⟩ := H.shifts hl hj x
  have hv := v_pos α j
  have hu := u_pos α j hj
  have hPB : PB α J k x₀ j lam x = PR α k x₀ j lam x := by
    unfold PB PR
    refine Finset.prod_congr rfl fun ν _ => ?_
    unfold restB
    rw [ite_eq_left (by exact_mod_cast hJ)]
  unfold elP quoL at hne ⊢
  rw [ite_eq_left hJ, hPB] at hne ⊢
  rw [s2, s3, H.red hl hu (phU α j) x, H.red hl (show 1 ≤ dimD α j + (row α j).v by omega) (phD α j + phV α j - π) x,
    H.red hl hv (phV α j) (x + (π * (row α j).d : ℝ) * Complex.I), H.red hl hv (phV α j) (x - (π * (row α j).d : ℝ) * Complex.I)]
  exact row_alg (fun h => hne (by rw [h, zero_mul, div_zero, zero_mul])) (fun h => hne (by rw [h, mul_zero, div_zero, zero_mul]))
    (fun h => hne (by rw [h, div_zero, mul_zero])) (cuts_V lam x) (cuts_B hL hk lam x hj hJ)

end Row

/-! ### The solution of (4.22) as a function of the source -/

section Solution
open Plane Plane.Src Plane.Tay
variable {α : ℝ} {J p : ℕ} {z : ℝ}

/-- On a finite table l_j(x) is real analytic in b, for all real x, z. -/
theorem lE_analytic (hC : Complete α J) (z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h3 : j ≤ J) (x : ℝ) :
    AnalyticOnNhd ℝ (fun b => lE α b z j x) univ := by
  have hL := hC.isLen
  have key : ∀ b, dev α b z j = Sys.rowL j (hC.toAdm.W (b, z)) := fun b => by
    have hP := planeSol hL.pos hL.le_half b z
    rw [← hL.eq_len] at hP
    have hs : PlaneSolAE α J b z (fun j x => lP0 α z j + (dev α b z j).fn x)
        (fun j x => (tot α b z j).fn x) (fun j x => (hole α b z j).fn x) := by
      refine ⟨fun i _ _ => ?_, fun i _ _ => LL.of_bdd _, fun i a b => Eventually.of_forall (hP.nl i a b),
        fun i a b => Eventually.of_forall (hP.lin i a b), fun i a b => Eventually.of_forall (hP.hole i a b)⟩
      have e : (fun x => lP0 α z i + (dev α b z i).fn x - lP0 α z i) = (dev α b z i).fn :=
        funext fun x => add_sub_cancel_left _ _
      rw [e]; exact LL.of_bdd _
    obtain ⟨a1, -, -⟩ := hC.unique hs h1 h3
    refine BInt.ext (DFunLike.coe_injective
      ((Continuous.ae_eq_iff_eq MeasureTheory.volume (map_continuous _) (map_continuous _)).1 ?_))
    filter_upwards [a1] with x hx
    exact add_left_cancel hx
  have e : (fun b => lE α b z j x) = fun b => lP0 α z j +
      ((evalCLM ℝ x).comp BInt.incl) (Sys.rowL j (hC.toAdm.W (b, z))) := funext fun b => by rw [lE_apply, key]; rfl
  rw [e]
  intro b _
  refine analyticAt_const.add ((ContinuousLinearMap.analyticAt _ _).comp ?_)
  exact AnalyticAt.comp (g := fun p : ℝ × ℝ => Sys.rowL j (hC.toAdm.W p)) (f := fun b : ℝ => (b, z))
    (hC.toAdm.W_analytic j (b, z) (mem_univ _)) (analyticAt_id.prod analyticAt_const)

/-- e^{l_j(x)} is one analytic function f of the source y of δl = 𝒦Φ(δl) + y, and f(b·4π sin(πα)e₁s_α) = e^{l_j(x)} at b. -/
theorem exp_row (hC : Complete α J) (z : ℝ) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) (x : ℝ) :
    ∃ f : TabC J → ℂ, ContDiffAt ℂ ω f 0 ∧
      (∀ᶠ y in 𝓝 (0 : TabC J), f (y - KC α J (PhiC α z J y)) = Complex.exp ((lP0 α z j : ℝ) + y ⟨j-1, by omega⟩ x)) ∧
      ∀ᶠ b : ℝ in 𝓝 0, f ((b:ℂ) • srcC hC.pos J) = (Real.exp (lE α b z j x) : ℝ) := by
  obtain ⟨G, hG, hG0, hG1, hG2⟩ := (closed hC z).exists_map
  let A : TabC J →L[ℂ] ℂ :=
    (evalCLM ℂ x).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin J => (ℝ →ᵇ ℂ)) ⟨j-1, by omega⟩)
  refine ⟨fun y => Complex.exp ((lP0 α z j : ℝ) + A (G y)), ?_, ?_, ?_⟩
  · exact Complex.contDiff_exp.contDiffAt.comp 0 (contDiffAt_const.add (A.contDiff.contDiffAt.comp 0 hG))
  · filter_upwards [hG2] with y hy
    rw [hy]; rfl
  · filter_upwards [(wC_tendsto hC z).eventually hG2, wC_eq hC z] with b h1 h2
    have h3 : (b:ℂ) • srcC hC.pos J = wC α z J b - KC α J (PhiC α z J (wC α z J b)) := (sub_eq_of_eq_add' h2).symm
    have h4 : A (wC α z J b) = ((dev α b z j).fn x : ℝ) := by
      change wC α z J b ⟨j-1, by omega⟩ x = _
      rw [wC_apply, show ((⟨j-1, by omega⟩ : Fin J) : ℕ) + 1 = j by simp; omega]
    rw [h3, h1, h4, Complex.ofReal_exp, lE_apply, Complex.ofReal_add]

/-- For n temperature pairs with λ_i = gβ_i, g = 2i sin(πα), the function e^{l_j(x)} of the column has the same derivatives at 0
of order at most one in each β_i as f((β_1 + ⋯ + β_n)·4π sin(πα)e₁s_α), with f as in `exp_row`. -/
theorem null_row (hC : Complete α J) (hp : dimD α J * α = p) {n : ℕ} {U : Set (Fin n → ℂ)} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}
    (H : FusionP α J p z (fun _ => 1) (fun _ => 0) U T Tr) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) (x : ℝ) {f : TabC J → ℂ}
    (hf : ContDiffAt ℂ ω f 0) (hf2 : ∀ᶠ y in 𝓝 (0 : TabC J),
      f (y - KC α J (PhiC α z J y)) = Complex.exp ((lP0 α z j : ℝ) + y ⟨j-1, by omega⟩ x))
    {g : ℂ} (hg : g = 2 * Complex.I * (Real.sin (π*α) : ℝ)) :
    Eqv n (fun β => elP α J p (fun _ => 1) (fun _ => 0) Tr j (fun i => g * β i) x) fun β => f ((∑ i, β i) • srcC hC.pos J) := by
  have hk : ∀ _ : Fin n, 1 ≤ 1 ∧ 1 ≤ J := fun _ => ⟨le_rfl, hC.one_le⟩
  have F := family_plane H hC hp hk
  have hs : ∀ _ : Fin n, HasDerivAt (fun t : ℂ => (srcP α J 1 0 (g * t)).1) (srcC hC.pos J) 0 := fun i => by
    obtain ⟨s, h1, h2⟩ := F.deriv i
    have h3 : HasDerivAt (fun t : ℂ => g * t) g 0 := by simpa using (hasDerivAt_id (0:ℂ)).const_mul g
    have h4 := HasDerivAt.scomp_of_eq (0:ℂ) h1 h3 (mul_zero g).symm
    have h5 := (ContinuousLinearMap.fst ℂ (TabC J) ℂ).hasFDerivAt.comp_hasDerivAt (0:ℂ) h4
    have h6 : (g • s).1 = srcC hC.pos J := by rw [hg, IsDir.thermal hC h2]; rfl
    exact h5.congr_deriv h6
  have hs' : ∀ _ : Fin n, HasDerivAt (fun t : ℂ => t • srcC hC.pos J) (srcC hC.pos J) 0 := fun _ => by
    simpa using (hasDerivAt_id (0:ℂ)).smul_const (srcC hC.pos J)
  have N := null_source hf (e := fun _ t => (srcP α J 1 0 (g * t)).1) (e' := fun _ t => t • srcC hC.pos J)
    (fun i => by have := F.zero i; simp only [mul_zero]; exact congrArg Prod.fst this) (fun _ => zero_smul _ _) hs hs'
  have hc : Tendsto (fun β : Fin n → ℂ => fun i => g * β i) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 0 (by funext i; simp)
  constructor
  · refine N.congr ?_
    filter_upwards [hc.eventually (elimination_plane H hC.isLen hp hk), hc.eventually (H.good hC.isLen hk),
      hc.eventually F.elim, hc.eventually (F.small.eventually hf2)] with β E hG h1 h2
    have h3 := (row_ne H hC.isLen hp hk hG.1 hG.2 hj hJ x).1
    have h4 : ∑ i, (srcP α J 1 0 (g * β i)).1 = _ := (sub_eq_of_eq_add' h1).symm
    have h5 := XC_apply E ⟨j-1, by omega⟩ x
    rw [show ((⟨j-1, by omega⟩ : Fin J) : ℕ) + 1 = j by simp; omega] at h5
    rw [zero_add, zero_add, h4, h2, h5, ← Finset.sum_smul]
    unfold dlP
    rw [add_sub_cancel, Complex.exp_log h3]
  · have h1 : ContDiffAt ℂ n (fun c : ℂ => f (c • srcC hC.pos J)) 0 := by
      refine ContDiffAt.comp (0:ℂ) (f := fun c : ℂ => c • srcC hC.pos J) (g := f) ?_ (contDiffAt_id.smul contDiffAt_const)
      rw [zero_smul]; exact hf.of_le le_top
    simpa only [zero_add] using Reg.comp_sum (c := 0) h1

end Solution

/-! ### The functions Z_d -/

section Limit
open Distinct.ColumnTrace.Charge.Grid Distinct.ColumnTrace.Charge.Grid.Impurity

/-- (6.8): Z_d(y, b) extends to a function H of complex b near 0, and 𝒯_d/g_d^n for n temperature pairs has the same derivatives
at 0 of order at most one in each β_i as H(β_1 + ⋯ + β_n). -/
theorem extension {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) {d : ℕ} (hd : 1 ≤ d) {y : ℂ}
    (hy : Distinct.Good W d y) : ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ (fun t : ℝ => H t) =ᶠ[𝓝 0] (fun b => Z W z b d y) ∧
      ∀ n, Eqv n (fun β => ((Distinct.gFactor W d y)^n)⁻¹ * (thermal hW hw z n).q d y β) fun β => H (∑ i, β i) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨V, f, ho, h0, he, hn, h⟩ := uniform_zero hW hw z hy
  have hD : ∀ᶠ R in atTop, DifferentiableOn ℂ (ratioC W z R m y) V := by
    filter_upwards [hn] with R hr
    intro w hw
    exact ((partition_entire _ _ w).div (partition_entire _ _ w) (hr w hw)).differentiableAt.differentiableWithinAt
  have hf : AnalyticAt ℂ f 0 := (h.differentiableOn hD ho).analyticAt (ho.mem_nhds h0)
  refine ⟨f, hf, he, fun n => ⟨null_series ((thermal hW hw z n).regular _ _) hf _ fun S => ?_, ?_⟩⟩
  · rw [← restrict_jet hf, he.iteratedDeriv_eq, thermal_series hW hw z hy S, div_eq_inv_mul]
    rfl
  · simpa only [zero_add] using Reg.comp_sum (c := 0) (hf.contDiffAt (n := n))

end Limit

/-! ### The first identity of (6.11) -/

section Main
open Plane Plane.Src Plane.Tay TBA.Imp Distinct.ColumnTrace.Charge.Grid.Impurity
variable {α : ℝ} {J : ℕ}

/-- The factors g_d in (6.8) cancel in (6.11). -/
theorem factor_eq (W : Q.Weights) (u v : ℕ) (ξ : ℂ) : Distinct.gFactor W v (ξ + ((u + v : ℕ) : ℂ) * W.η) *
      Distinct.gFactor W v (ξ - ((u + v : ℕ) : ℂ) * W.η) = Distinct.gFactor W u ξ * Distinct.gFactor W (u + v + v) ξ := by
  unfold Distinct.gFactor
  push_cast
  rw [show -(ξ + (u + v) * W.η) + v * W.η = -ξ - u * W.η by ring,
    show -(ξ + (u + v) * W.η) - v * W.η = -ξ - (u + v + v) * W.η by ring,
    show -(ξ - (u + v) * W.η) + v * W.η = -ξ + (u + v + v) * W.η by ring,
    show -(ξ - (u + v) * W.η) - v * W.η = -ξ + u * W.η by ring]
  ring

theorem cancel_alg {A q₁ q₂ q₃ q₄ i₁ i₂ i₃ i₄ : ℂ} (h : A * (q₁ * q₂) = q₃ * q₄) (h' : i₁ * i₂ = i₃ * i₄) :
    A * (i₁ * q₁ * (i₂ * q₂)) = i₃ * q₃ * (i₄ * q₄) := by
  linear_combination i₃ * i₄ * h + A * q₁ * q₂ * h'

/-- **The first identity of (6.11) at a rational angle** (13c_distinct.tex:112-123): on a complete table with J rows, for every
row j < J, all real b, z and x. -/
theorem row_rational (hC : Complete α J) (z : ℝ) {j : ℕ} (hj : 1 ≤ j) (hJ : j < J) (b x : ℝ) : RowId α z (Zd α z) j b x := by
  have h1 : α < 1 := hC.le_half.trans_lt (by norm_num)
  obtain ⟨p, hp⟩ := exists_num hC
  obtain ⟨a, rfl, h2, h3⟩ := angle_of hC hp
  have hZ : ∀ {d : ℕ} {y : ℂ}, 1 ≤ d → gI α d y ≠ 0 → AnalyticOnNhd ℝ (fun t => Z (Q.hyperbolic a.t) z t d y) univ :=
    fun hd hy => by rw [h3]; exact analytic_b hC.pos h1 z hd hy
  have g : ∀ {d : ℕ} {y : ℂ}, gI α d y ≠ 0 → Distinct.Good (Q.hyperbolic a.t) d y := fun hy => by
    rw [h3]; exact (good_iff α _ _).2 hy
  set W := Q.hyperbolic a.t with hWd
  have hW : Physical W := Physical.sinh a.t
  have hw : W.s W.η ≠ 0 := a.nonzero
  have hη : W.η = etaP α := by
    change Complex.I * (a.t:ℂ) = _
    rw [h3, mul_comm]
  have hs : 2 * W.s W.η = 2 * Complex.I * (Real.sin (π*α) : ℝ) := by
    change 2 * Complex.sinh (Complex.I * a.t) = _
    rw [mul_comm Complex.I, Complex.sinh_mul_I, ← Complex.ofReal_sin, h3]; ring
  have hv := v_pos α j
  have hu := u_pos α j hj
  have hD : ((dimD α j : ℕ) : ℂ) = (row α j).u + (row α j).v := by unfold dimD; push_cast; rfl
  obtain ⟨r1, r2, r3, r4⟩ := row_defined hC.pos hC.le_half hj
    (by rw [← hC.isLen.eq_len]; exact_mod_cast hJ.le) x
  set ξ : ℂ := x + phU α j * Complex.I with hξ
  have e4 : (row α j).u + 2 * (row α j).v = dimD α j + (row α j).v := by unfold dimD; ring
  have eη : Imp.eta α = etaP α := rfl
  rw [eη, ← hD] at r3 r4
  rw [e4] at r2
  obtain ⟨H1, a1, b1, c1⟩ := extension hW hw z hv (g r3)
  obtain ⟨H2, a2, b2, c2⟩ := extension hW hw z hv (g r4)
  obtain ⟨H3, a3, b3, c3⟩ := extension hW hw z hu (g r1)
  obtain ⟨H4, a4, b4, c4⟩ := extension hW hw z (show 1 ≤ dimD α j + (row α j).v by omega) (g r2)
  obtain ⟨f, hf, hf2, hf3⟩ := exp_row hC z hj hJ.le x
  -- all derivatives at b = 0 agree
  have key : ∀ n, iteratedDeriv n (fun c : ℂ => f (c • srcC hC.pos J) * (H1 c * H2 c) - H3 c * H4 c) 0 = 0 := by
    intro n
    obtain ⟨U, HF⟩ := fusionP a h2.symm h3 z n
    have hk : ∀ _ : Fin n, 1 ≤ 1 ∧ 1 ≤ J := fun _ => ⟨le_rfl, hC.one_le⟩
    have N0 := null_row hC hp HF hj hJ.le x hf hf2 hs
    have M1 := N0.mul ((c1 n).mul (c2 n))
    have M2 := (c3 n).mul (c4 n)
    have hc : Tendsto (fun β : Fin n → ℂ => fun i => 2 * W.s W.η * β i) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by funext i; simp)
    have N : Null n fun β : Fin n → ℂ => (fun c : ℂ => f (c • srcC hC.pos J) * (H1 c * H2 c) - H3 c * H4 c) (∑ i, β i) := by
      refine (M2.1.sub M1.1).congr ?_
      filter_upwards [hc.eventually (HF.good hC.isLen hk)] with β hG
      have h5 := (row_ne HF hC.isLen hp hk hG.1 hG.2 hj hJ.le x).1
      have h6 := row_exact HF hC.isLen hk hG.1 hj hJ h5
      have h7 : ∀ (D : ℕ) (y : ℂ), colT hW hw z n D (fun i => 2 * W.s W.η * β i) y = (thermal hW hw z n).q D y β := fun D y => by
        unfold colT
        congr 1
        funext i
        exact mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hw)
      rw [h7, h7, h7, h7] at h6
      have h8 := factor_eq W (row α j).u (row α j).v ξ
      change Distinct.gFactor W (row α j).v (ξ + (dimD α j : ℕ) * W.η) *
        Distinct.gFactor W (row α j).v (ξ - (dimD α j : ℕ) * W.η) =
        Distinct.gFactor W (row α j).u ξ * Distinct.gFactor W (dimD α j + (row α j).v) ξ at h8
      rw [hη] at h8
      have h9 := congrArg (fun c => (c^n)⁻¹) h8
      simp only [mul_pow, mul_inv] at h9
      have h10 := cancel_alg h6 h9
      linear_combination -h10
    exact (mixed_sum _).symm.trans N.mixed
  -- both sides are real analytic in b
  have hE : AnalyticAt ℂ (fun c : ℂ => f (c • srcC hC.pos J) * (H1 c * H2 c) - H3 c * H4 c) 0 := by
    have h1 : ContDiffAt ℂ ω (fun c : ℂ => f (c • srcC hC.pos J)) 0 := by
      refine ContDiffAt.comp (0:ℂ) (f := fun c : ℂ => c • srcC hC.pos J) (g := f) ?_ (contDiffAt_id.smul contDiffAt_const)
      rw [zero_smul]; exact hf
    exact (h1.analyticAt.mul (a1.mul a2)).sub (a3.mul a4)
  have hl : AnalyticOnNhd ℝ (fun t => ((Real.exp (lE α t z j x) : ℝ) : ℂ)) univ := fun t _ =>
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_rexp.comp (lE_analytic hC z hj hJ.le x t (mem_univ _)))
  let Φ : ℝ → ℂ := fun t => ((Real.exp (lE α t z j x) : ℝ) : ℂ) *
    (Z W z t (row α j).v (ξ + dimD α j * etaP α) * Z W z t (row α j).v (ξ - dimD α j * etaP α)) -
      Z W z t (row α j).u ξ * Z W z t (dimD α j + (row α j).v) ξ
  have hA : AnalyticOnNhd ℝ Φ univ := (hl.mul ((hZ hv r3).mul (hZ hv r4))).sub
    ((hZ hu r1).mul (hZ (show 1 ≤ dimD α j + (row α j).v by omega) r2))
  have hΦ : (fun t : ℝ => (fun c : ℂ => f (c • srcC hC.pos J) * (H1 c * H2 c) - H3 c * H4 c) (t:ℂ)) =ᶠ[𝓝 0] Φ := by
    filter_upwards [b1, b2, b3, b4, hf3] with t e1 e2 e3 e4 e5
    rw [e1, e2, e3, e4, e5]
  have h0 : Φ = fun _ => 0 := TBA.eq_of_taylor hA analyticOnNhd_const fun n => by
    rw [← hΦ.iteratedDeriv_eq n, Distinct.ColumnTrace.Charge.Grid.restrict_jet hE, key]
    simp
  have h1 := sub_eq_zero.1 (congrFun h0 b)
  unfold RowId Zd
  rw [eη, ← hD, e4, ← h3]
  exact h1

/-- **The first identity of (6.11) at all rational angles** 0 < α ≤ 1/2 in the rows before the last, for all real b, z and x. -/
theorem ratio_rational (h0 : 0 < α) (h : α ≤ 1/2) (hq : ¬ Irrational α) (z : ℝ) {j : ℕ} (hj : 1 ≤ j) (hJ : (j:ℕ∞) < len α)
    (b x : ℝ) : RowId α z (Zd α z) j b x := by
  obtain ⟨J, hC⟩ := exists_complete' h0 h hq
  rw [← hC.isLen.eq_len] at hJ
  exact row_rational hC z hj (by exact_mod_cast hJ) b x

end Main

#print axioms row_exact
#print axioms lE_analytic
#print axioms row_rational
#print axioms ratio_rational
end XXZ.AnnalsGibbs.TBA.Bridge.ImpZ
end
