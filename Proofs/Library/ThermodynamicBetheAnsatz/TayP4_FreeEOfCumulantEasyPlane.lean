import AnnalsGibbs.ClaudeTBATayP3
import AnnalsGibbs.ClaudeTBATayC

/-!
The pressure and the response kernels at rational angles 0 < α ≤ 1/2 from (3.19) (08_easyplane.tex:307-325).

At a rational angle the table is finite, J rows, with last dimension s and α = p/s.  For n temperature pairs with displacements
λ_i = 2i sin(πα) β_i, and for one more pair of dimension D_k centred at x₀ + iφ_{D_k}, let Λ be the leading eigenvalue (3.20)
given by the fused transfer eigenvalues with the properties `Plane.FusionP`.  Then the mixed derivatives of log Λ at zero
displacements are the derivatives at b = 0 of P(b) + b cos πα and of iπ f_{D_k}(x₀; b), where P is the function (4.27) and f_{D_k}
the kernel -s_α * r'_1 + Σ_j H_j * a_j^{(k)} of the solution of (4.22).  With (3.19) and real analyticity in b this gives
p = P and d_{D_k}(x₀; b) = iπ f_{D_k}(x₀; b) for every real b, and L⁻¹ log Z_L → P for every angle 0 < α ≤ 1/2.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter BoundedContinuousFunction
open scoped Topology Real Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA
open Taylor

/-- The derivatives of a real function of a real variable do not change when it is regarded as complex valued. -/
theorem iteratedDeriv_cast {n : ℕ} {f : ℝ → ℝ} (h : ContDiffAt ℝ n f 0) :
    iteratedDeriv n (fun b => ((f b : ℝ) : ℂ)) 0 = (iteratedDeriv n f 0 : ℝ) := by
  rw [← mixed_sum, ← mixed_sum]
  have h1 : Reg n fun β : Fin n → ℝ => f (∑ i, β i) := by
    simpa only [zero_add] using Reg.comp_sum (c := 0) h
  exact mixed_clm Complex.ofRealCLM h1

namespace Plane

section Analytic
variable {α : ℝ} {J : ℕ}

/-- On a finite table the hole densities are the analytic family of Lemma 4.5. -/
theorem hole_eq (hC : Complete α J) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h3 : j ≤ J) :
    hole α b z j = Sys.rowL j (hC.toAdm.H (b, z)) := by
  have hL := hC.isLen
  have hP := planeSol hL.pos hL.le_half b z
  rw [← hL.eq_len] at hP
  have hs : PlaneSolAE α J b z (fun j x => lP0 α z j + (dev α b z j).fn x)
      (fun j x => (tot α b z j).fn x) (fun j x => (hole α b z j).fn x) := by
    refine ⟨fun i _ _ => ?_, fun i _ _ => LL.of_bdd _, fun i a b => Eventually.of_forall (hP.nl i a b),
      fun i a b => Eventually.of_forall (hP.lin i a b), fun i a b => Eventually.of_forall (hP.hole i a b)⟩
    have e : (fun x => lP0 α z i + (dev α b z i).fn x - lP0 α z i) = (dev α b z i).fn := funext fun x => add_sub_cancel_left _ _
    rw [e]; exact LL.of_bdd _
  obtain ⟨-, -, a3⟩ := hC.unique hs h1 h3
  exact BInt.ext (DFunLike.coe_injective ((Continuous.ae_eq_iff_eq volume (map_continuous _) (map_continuous _)).1 a3))

/-- **The kernels f_{D_k} are real analytic in b** (08_easyplane.tex:324-325), on a finite table, for k ≤ J and all real x, z. -/
theorem fDf_analytic (hC : Complete α J) (z : ℝ) {k : ℕ} (hk : k ≤ J) (x : ℝ) :
    AnalyticOnNhd ℝ (fun b => fDf α (fun j => (hole α b z j).fn) k x) univ := by
  unfold fDf
  refine analyticOnNhd_const.add (Finset.analyticOnNhd_fun_sum _ fun j hj => ?_)
  have hj1 : j + 1 ≤ J := by have := Finset.mem_range.1 hj; omega
  have hA := aker_ci hC.toAdm hk (j+1)
  obtain ⟨C, hB⟩ := hA.bdd
  obtain ⟨L, hL⟩ := exists_functional (g := fun y : ℝ => ((aker α k (j+1) (x - y) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (hA.cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable (C := C) fun y => by
      rw [Complex.norm_real]; exact hB _
  have e : (fun b => conv (fun y => (hole α b z (j+1)).fn y) (aker α k (j+1)) x) =
      fun b => Complex.reCLM (L (Sys.rowL (j+1) (hC.toAdm.H (b, z)))) := by
    funext b
    rw [hL, ← hole_eq hC b z (by omega) hj1, conv_comm]
    have h1 : (∫ y, ((hole α b z (j+1)).fn y : ℂ) * ((aker α k (j+1) (x - y) : ℝ) : ℂ)) =
        ((∫ y, aker α k (j+1) (x - y) * (hole α b z (j+1)).fn y : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Eventually.of_forall fun y => by push_cast; ring)
    rw [h1]; rfl
  have h2 : AnalyticOnNhd ℝ (fun b => Complex.reCLM (L (Sys.rowL (j+1) (hC.toAdm.H (b, z))))) univ := fun b _ => by
    have h3 : AnalyticAt ℝ (fun b : ℝ => (b, z)) b := analyticAt_id.prod analyticAt_const
    have h4 : AnalyticAt ℝ (fun b : ℝ => Sys.rowL (j+1) (hC.toAdm.H (b, z))) b :=
      AnalyticAt.comp (g := fun p : ℝ × ℝ => Sys.rowL (j+1) (hC.toAdm.H p)) (f := fun b : ℝ => (b, z))
        (hC.toAdm.H_analytic (j+1) (b, z) (mem_univ _)) h3
    exact (Complex.reCLM.analyticAt _).comp ((L.analyticAt _).comp h4)
  rw [← e] at h2
  exact h2

end Analytic

open Src

section Coefficients
variable {α : ℝ} {J p : ℕ} {z : ℝ}

/-- **The Taylor coefficients of the pressure at a rational angle** (08_easyplane.tex:307-317).  Let the table of α have J rows
and let α D_J = p for its last dimension D_J.  Let 𝒯_D be the fused transfer eigenvalues of n temperature pairs, of dimension 2
and centre 0, at the field z, and let Λ be the leading eigenvalue (3.20) at the displacements λ_i = 2i sin(πα) β_i.  Then
∂_{β_1} ⋯ ∂_{β_n} log Λ at β = 0 is the n-th derivative of P(b) + b cos πα at b = 0, with P of (4.27). -/
theorem taylor_pressure (hC : Complete α J) (hp : dimD α J * α = p) {n : ℕ} {U : Set (Fin n → ℂ)}
    {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ} (H : FusionP α J p z (fun _ => 1) (fun _ => 0) U T Tr) :
    mixed n (fun β : Fin n → ℂ => Complex.log
        (LamP α (fun _ => 1) (fun _ => 0) Tr fun i => 2 * Complex.I * Real.sin (π * α) * β i)) =
      (iteratedDeriv n (fun b => Pr α b z + b * Real.cos (π * α)) 0 : ℝ) := by
  rw [((Tay.family_plane H hC hp fun _ => ⟨le_rfl, hC.one_le⟩).pressure hC).2]
  exact iteratedDeriv_cast ((Pr_analytic hC z 0 (mem_univ _)).add (analyticAt_id.mul analyticAt_const)).contDiffAt

/-- **The Taylor coefficients of the response at a rational angle** (08_easyplane.tex:317-320).  Let one pair have the dimension
D_k, the centre x₀ + iφ_{D_k} and the displacement λ, and let n temperature pairs have the displacements 2i sin(πα) β_i.  Then
∂_{β_1} ⋯ ∂_{β_n} ∂_λ log Λ at zero displacements is the n-th derivative at b = 0 of iπ f_{D_k}(x₀; b), where
f_{D_k} = -s_α * r'_1 + Σ_j H_j * a_j^{(k)} for the solution of (4.22) at b. -/
theorem taylor_response (hC : Complete α J) (hp : dimD α J * α = p) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ J) (x₀ : ℝ) {n : ℕ}
    {U : Set (Fin (n+1) → ℂ)} {T Tr : ℕ → (Fin (n+1) → ℂ) → ℂ → ℂ}
    (H : FusionP α J p z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) U T Tr) :
    mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (LamP α (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) Tr
        (Fin.cons (w 0) fun i => 2 * Complex.I * Real.sin (π * α) * w i.succ))) =
      iteratedDeriv n (fun b : ℝ => ((π * fDf α (fun j => (hole α b z j).fn) k x₀ : ℝ) : ℂ) * Complex.I) 0 := by
  have hk : ∀ ν : Fin (n+1), 1 ≤ (Fin.cons k fun _ => 1 : Fin (n+1) → ℕ) ν ∧
      (Fin.cons k fun _ => 1 : Fin (n+1) → ℕ) ν ≤ J := by
    refine Fin.cases ⟨hk1, hk2⟩ fun i => ?_
    simpa using hC.one_le
  have h1 := ((Tay.family_plane H hC hp hk).response hC hk1 hk2).2
  have e : (fun b : ℝ => ((π * fDf α (fun j => (hole α b z j).fn) k x₀ : ℝ) : ℂ) * Complex.I) =
      fun b : ℝ => Complex.I * π * (fDf α (fun j => (hole α b z j).fn) k x₀ : ℝ) := by
    funext b; push_cast; ring
  rw [e, ← h1]
  rfl

end Coefficients

section All
variable {α : ℝ} {J p : ℕ} {z : ℝ}

/-- **P and p have the same derivatives at b = 0 at a rational angle** (08_easyplane.tex:312-317).  For every n ≥ 1 let the fused
transfer eigenvalues of n temperature pairs be given and let the first line of (3.19) hold for the function q in place of p:
∂_{β_1} ⋯ ∂_{β_n} log Λ at β = 0 is the n-th derivative of q(b) + b cos πα at b = 0.  If q is real analytic at 0 with
q(0) = log(2 cosh(z/2)), then all its derivatives at b = 0 are those of the function P of (4.27). -/
theorem derivatives_rational (hC : Complete α J) (hp : dimD α J * α = p) {U : ∀ n, Set (Fin n → ℂ)}
    {T Tr : ∀ n, ℕ → (Fin n → ℂ) → ℂ → ℂ} (H : ∀ n, 1 ≤ n → FusionP α J p z (fun _ => 1) (fun _ => 0) (U n) (T n) (Tr n))
    {q : ℝ → ℝ} (hq : AnalyticAt ℝ q 0) (h0 : q 0 = Real.log (2 * Real.cosh (z/2)))
    (hcum : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log
        (LamP α (fun _ => 1) (fun _ => 0) (Tr n) fun i => 2 * Complex.I * Real.sin (π * α) * β i)) =
      (iteratedDeriv n (fun b => q b + b * Real.cos (π * α)) 0 : ℝ)) (n : ℕ) :
    iteratedDeriv n q 0 = iteratedDeriv n (fun b => Pr α b z) 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [iteratedDeriv_zero, iteratedDeriv_zero, h0, Pr_zero hC.pos hC.le_half]
  · have h1 := (hcum n hn).symm.trans (taylor_pressure hC hp (H n hn))
    exact iteratedDeriv_cancel hq (Pr_analytic hC z 0 (mem_univ _)) _ (Complex.ofReal_injective h1)

/-- **p = P for every real b at a rational angle** (08_easyplane.tex:312-317, 324-325), under the conditions of
`derivatives_rational`, for q real analytic on ℝ. -/
theorem pressure_rational (hC : Complete α J) (hp : dimD α J * α = p) {U : ∀ n, Set (Fin n → ℂ)}
    {T Tr : ∀ n, ℕ → (Fin n → ℂ) → ℂ → ℂ} (H : ∀ n, 1 ≤ n → FusionP α J p z (fun _ => 1) (fun _ => 0) (U n) (T n) (Tr n))
    {q : ℝ → ℝ} (hq : AnalyticOnNhd ℝ q univ) (h0 : q 0 = Real.log (2 * Real.cosh (z/2)))
    (hcum : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log
        (LamP α (fun _ => 1) (fun _ => 0) (Tr n) fun i => 2 * Complex.I * Real.sin (π * α) * β i)) =
      (iteratedDeriv n (fun b => q b + b * Real.cos (π * α)) 0 : ℝ)) (b : ℝ) : q b = Pr α b z :=
  congrFun (TBA.eq_of_taylor hq (Pr_analytic hC z) (derivatives_rational hC hp H (hq 0 (mem_univ _)) h0 hcum)) b

/-- **The kernels f_{D_k} at a rational angle** (08_easyplane.tex:317-325).  For every n let the fused transfer eigenvalues of one
pair of dimension D_k centred at x₀ + iφ_{D_k} and of n temperature pairs be given.  Let the function d(b) = d_{D_k}(x₀; b, z) be
real analytic in b, and let the second line of (3.19) hold: ∂_{β_1} ⋯ ∂_{β_n} ∂_λ log Λ at zero displacements is the n-th
derivative of d at b = 0, for every n ≥ 0.  Then d(b) = iπ f_{D_k}(x₀; b) for every real b, so that Im d_{D_k}/π = f_{D_k} at
x₀. -/
theorem response_rational (hC : Complete α J) (hp : dimD α J * α = p) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ J) (x₀ : ℝ)
    {U : ∀ n, Set (Fin (n+1) → ℂ)} {T Tr : ∀ n, ℕ → (Fin (n+1) → ℂ) → ℂ → ℂ}
    (H : ∀ n, FusionP α J p z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) (U n) (T n) (Tr n))
    {d : ℝ → ℂ} (hd : AnalyticOnNhd ℝ d univ)
    (hcum : ∀ n, mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (LamP α (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0)
        (Tr n) (Fin.cons (w 0) fun i => 2 * Complex.I * Real.sin (π * α) * w i.succ))) = iteratedDeriv n d 0) (b : ℝ) :
    d b = ((π * fDf α (fun j => (hole α b z j).fn) k x₀ : ℝ) : ℂ) * Complex.I ∧
      (d b).im / π = fDf α (fun j => (hole α b z j).fn) k x₀ := by
  have h1 : AnalyticOnNhd ℝ (fun b : ℝ => ((π * fDf α (fun j => (hole α b z j).fn) k x₀ : ℝ) : ℂ) * Complex.I) univ :=
    fun b _ => ((Complex.ofRealCLM.analyticAt _).comp
      (analyticAt_const.mul (fDf_analytic hC z hk2 x₀ b (mem_univ _)))).mul analyticAt_const
  have h2 := congrFun (TBA.eq_of_taylor hd h1 fun n => (hcum n).symm.trans (taylor_response hC hp hk1 hk2 x₀ (H n))) b
  refine ⟨h2, ?_⟩
  rw [h2, Complex.mul_I_im, Complex.ofReal_re, mul_div_cancel_left₀ _ Real.pi_ne_zero]

end All
end Plane

namespace Chain
variable {J : ℝ} (h hL hR φ : ℝ) (per : Bool) {z : ℝ}

/-- **The free energy per site at a rational angle from (3.19).**  Let L⁻¹ log Z_L converge to q(b), real analytic in b, and let
the first line of (3.19) hold for q and the leading eigenvalue Λ of n temperature pairs, n ≥ 1, whose fused transfer eigenvalues
satisfy `Plane.FusionP`.  Then L⁻¹ log Z_L converges for every real b to the function P(b) of (4.27). -/
theorem freeE_of_cumulant_rational {α : ℝ} {N p : ℕ} (hC : Plane.Complete α N) (hp : Plane.Src.dimD α N * α = p)
    {U : ∀ n, Set (Fin n → ℂ)} {T Tr : ∀ n, ℕ → (Fin n → ℂ) → ℂ → ℂ}
    (H : ∀ n, 1 ≤ n → Plane.FusionP α N p z (fun _ => 1) (fun _ => 0) (U n) (T n) (Tr n)) {q : ℝ → ℝ}
    (hlim : ∀ b, Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (q b))) (hq : AnalyticOnNhd ℝ q univ)
    (hcum : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log
        (Plane.LamP α (fun _ => 1) (fun _ => 0) (Tr n) fun i => 2 * Complex.I * Real.sin (π * α) * β i)) =
      (iteratedDeriv n (fun b => q b + b * Real.cos (π * α)) 0 : ℝ)) (b : ℝ) :
    Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)) := by
  rw [← Plane.pressure_rational hC hp H hq (limit_zero h hL hR φ per hlim) hcum b]; exact hlim b

/-- **The free energy per site for 0 < α ≤ 1/2 from (3.19) at the rational angles.**  For every α = p/s in lowest terms with
0 < p/s ≤ 1/2 let L⁻¹ log Z_L converge to q(α, b), real analytic in b, and for every n ≥ 1 let there be fused transfer eigenvalues
of n temperature pairs with the properties `Plane.FusionP` and with the first line of (3.19) for q(α, ·).  Then L⁻¹ log Z_L
converges to the function P of (4.27) at every angle 0 < α ≤ 1/2, rational or not, and every real b. -/
theorem freeE_of_cumulant_easyPlane (hJ : J ≠ 0) {q : ℝ → ℝ → ℝ}
    (hlim : ∀ p s : ℕ, p.Coprime s → 0 < p → 2 * p ≤ s → ∀ b,
      Tendsto (freeE J h hL hR φ per (Real.cos (π * (p / s))) b z) atTop (𝓝 (q (p / s) b)))
    (hq : ∀ p s : ℕ, p.Coprime s → 0 < p → 2 * p ≤ s → AnalyticOnNhd ℝ (q (p / s)) univ)
    (H : ∀ p s N : ℕ, p.Coprime s → 0 < p → 2 * p ≤ s → Plane.Complete ((p:ℝ) / s) N → ∀ n, 1 ≤ n →
      ∃ (U : Set (Fin n → ℂ)) (T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ),
        Plane.FusionP ((p:ℝ) / s) N p z (fun _ => 1) (fun _ => 0) U T Tr ∧
        mixed n (fun β : Fin n → ℂ => Complex.log
          (Plane.LamP ((p:ℝ) / s) (fun _ => 1) (fun _ => 0) Tr fun i => 2 * Complex.I * Real.sin (π * (p / s)) * β i)) =
            (iteratedDeriv n (fun b => q (p / s) b + b * Real.cos (π * (p / s))) 0 : ℝ))
    {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b : ℝ) :
    Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)) := by
  refine pressure_all hJ h hL hR φ per (fun α a0 a1 hr => ?_) h0 h1
  obtain ⟨p, s, hc, hs, rfl⟩ : ∃ p s : ℕ, p.Coprime s ∧ 0 < s ∧ (p:ℝ) / s = α := by
    obtain ⟨r, rfl⟩ : ∃ r : ℚ, (r : ℝ) = α := by simpa [Irrational] using hr
    have hr0 : 0 < r := by exact_mod_cast a0
    refine ⟨r.num.toNat, r.den, ?_, r.den_pos, ?_⟩
    · have h2 : r.num.toNat = r.num.natAbs := by have := Rat.num_nonneg.2 hr0.le; omega
      rw [h2]; exact r.reduced
    · have h2 : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hr0.le)
      have h3 : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by exact_mod_cast congrArg (fun n : ℤ => (n : ℝ)) h2
      rw [h3]; exact (Rat.cast_def r).symm
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | h2
    · simp at a0
    · exact h2
  have hp2 : 2 * p ≤ s := by
    rw [div_le_iff₀ hs'] at a1
    have h2 : (2 * p : ℝ) ≤ s := by linarith
    exact_mod_cast h2
  obtain ⟨N, hC⟩ := Plane.exists_complete p s hs rfl a0 a1
  have hp : Plane.Src.dimD ((p:ℝ) / s) N * ((p:ℝ) / s) = p := by
    rw [Plane.dim_last hs hc hC.isLen]; field_simp
  have H1 := H p s N hc hp0 hp2 hC
  choose! U T Tr H2 H3 using H1
  exact freeE_of_cumulant_rational h hL hR φ per hC hp H2 (hlim p s hc hp0 hp2) (hq p s hc hp0 hp2) H3 b

end Chain

#print axioms Plane.fDf_analytic
#print axioms Plane.taylor_pressure
#print axioms Plane.taylor_response
#print axioms Plane.derivatives_rational
#print axioms Plane.pressure_rational
#print axioms Plane.response_rational
#print axioms Chain.freeE_of_cumulant_rational
#print axioms Chain.freeE_of_cumulant_easyPlane

end XXZ.AnnalsGibbs.TBA
end
