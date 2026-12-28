import Bridge.StepsImp
import Bridge.ImpFinal
import AnnalsGibbs.ClaudeTBAGapC10
import AnnalsGibbs.ClaudeTBAGapC28

/-!
The functions F_ij in the proof of Lemma 6.4 at Δ = cos πα (13c_distinct.tex:134-148, 193-203).

F_ij(δ) = Z_{j-i}(δ + (i+j)η) for i < j, extended by antisymmetry, is `minorZ W z b i j δ` with the hyperbolic weight W of
η = iπα and the function Z_d of (6.7).  All Plücker relations of 13c_distinct.tex:94-101 hold for every angle 0 < α < 1, rational
or irrational, and for Δ ≥ 1: `Steps.plucker`.  The theorems below hold for every irrational α with 0 < α ≤ 1/2, the angles of the
infinite tables with |Δ| < 1, without a premise on the chain:
* `minors_zero`: the F_ij with distinct nonzero indices at δ = 0, and F_0d = A_d exp(b f_+) + B_d exp(b f_-), for all real b, z.
* `ratio_transc`: E = F_01/F_{-1,0} = exp(b(f_+ - f_-)) satisfies no polynomial relation over the meromorphic germs, b ≠ 0.
* `residue_plane`, `residue_ne`: the residues of ∂_b log F_0d and of ∂_b log(F_0d/F_0v) at b = 0, for all real z.
For 1/2 < α < 1 the paper takes the types of 1 - α (Definition 1.1).  Lemma 6.4 for Δ ≥ 1 is proved in the library without these
germs (`Main.lemma_6_4_isotropic`, `Main.lemma_6_4_easyAxis`), and the germs are not stated for Δ ≥ 1.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Imp ImpZ
variable {α : ℝ}

theorem minorZ_lt (α z b : ℝ) {i j : ℤ} (h : i < j) (δ : ℂ) :
    minorZ (Q.hyperbolic (π * α)) z b i j δ = FF α (Zd α z) i j b δ := by
  rw [minorZ_le z b h.le]
  exact minor_eq α (fun b d y => Zd α z d b y) b h δ

theorem minorZ_fun (α z b : ℝ) {i j : ℤ} (h : i < j) : minorZ (Q.hyperbolic (π * α)) z b i j = FF α (Zd α z) i j b :=
  funext fun δ => minorZ_lt α z b h δ

/-- **The germs at δ = 0** (13c_distinct.tex:134-146) for irrational 0 < α ≤ 1/2 and all real b, z.  For distinct nonzero i, j the
function F_ij is holomorphic at δ = 0 and not zero nearby.  For d ≥ 2 one has near δ = 0
F_0d = A_d exp(b f_+) + B_d exp(b f_-), f_± = f(δ ± η) with f of (6.10), and A_d = F_{-1,d}/F_{-1,1}, B_d = F_{1,d}/F_{-1,1} are
meromorphic at zero and not zero nearby. -/
theorem minors_zero (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (b z : ℝ) :
    let F := minorZ (Q.hyperbolic (π * α)) z b
    (∀ i j : ℤ, i ≠ j → i ≠ 0 → j ≠ 0 → AnalyticAt ℂ (F i j) 0 ∧ ∀ᶠ δ in 𝓝[≠] 0, F i j δ ≠ 0) ∧
    ∀ d : ℕ, 2 ≤ d →
      (∀ᶠ δ in 𝓝[≠] (0:ℂ), F 0 d δ = F (-1) d δ / F (-1) 1 δ * Complex.exp (b * fI α (δ + eta α)) +
        F 1 d δ / F (-1) 1 δ * Complex.exp (b * fI α (δ - eta α))) ∧
      (MeromorphicAt (fun δ => F (-1) d δ / F (-1) 1 δ) 0 ∧ ∀ᶠ δ in 𝓝[≠] (0:ℂ), F (-1) d δ / F (-1) 1 δ ≠ 0) ∧
      MeromorphicAt (fun δ => F 1 d δ / F (-1) 1 δ) 0 ∧ ∀ᶠ δ in 𝓝[≠] (0:ℂ), F 1 d δ / F (-1) 1 δ ≠ 0 := by
  have hZ := impurity h0 h hi z
  refine ⟨fun i j hij hi0 hj0 => ?_, fun d hd => ?_⟩
  · rcases hij.lt_or_gt with h1 | h1
    · rw [minorZ_fun α z b h1]; exact hZ.at_zero hi b h1 hi0 hj0
    · rw [show minorZ (Q.hyperbolic (π * α)) z b i j = -minorZ (Q.hyperbolic (π * α)) z b j i from
        funext fun δ => minorZ_anti z b j i δ, minorZ_fun α z b h1]
      obtain ⟨h2, h3⟩ := hZ.at_zero hi b h1 hj0 hi0
      exact ⟨h2.neg, h3.mono fun δ hδ => neg_ne_zero.2 hδ⟩
  · rw [minorZ_fun α z b (show (0:ℤ) < d by omega), minorZ_fun α z b (show (-1:ℤ) < d by omega),
      minorZ_fun α z b (show (-1:ℤ) < 1 by omega), minorZ_fun α z b (show (1:ℤ) < d by omega)]
    exact hZ.linear hi b hd

theorem ray_punctured {r : ℂ} (hr : r ≠ 0) : Tendsto (fun t : ℝ => (t:ℂ) * r) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Continuous fun t : ℝ => (t:ℂ) * r := by fun_prop
    exact (h1.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ht)) hr

/-- **Transcendence of E** (13c_distinct.tex:146-148) for irrational 0 < α ≤ 1/2, all real b ≠ 0 and z.  Near δ = 0 the quotient
E = F_01/F_{-1,0} of two functions Z_1 is exp(b(f_+ - f_-)).  Along the ray through r = -2b sinh η it grows faster than any power
of 1/|δ|, and a polynomial relation Σ_{k ≤ n} c_k E^k = 0 near zero with germs c_k meromorphic at zero has all c_k = 0. -/
theorem ratio_transc (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) {b : ℝ} (hb : b ≠ 0) (z : ℝ) :
    let E := fun δ => minorZ (Q.hyperbolic (π * α)) z b 0 1 δ / minorZ (Q.hyperbolic (π * α)) z b (-1) 0 δ
    (∀ᶠ δ in 𝓝[≠] (0:ℂ), E δ = Complex.exp (b * (fI α (δ + eta α) - fI α (δ - eta α)))) ∧
    (∀ m : ℕ, Tendsto (fun t : ℝ => t ^ m * ‖E (t * (b * (-2 * Complex.sinh (eta α))))‖) (𝓝[>] 0) atTop) ∧
    ∀ (n : ℕ) {c : ℕ → ℂ → ℂ}, (∀ k ≤ n, MeromorphicAt (c k) 0) →
      (∀ᶠ δ in 𝓝[≠] 0, ∑ k ∈ Finset.range (n+1), c k δ * E δ ^ k = 0) → ∀ k ≤ n, ∀ᶠ δ in 𝓝[≠] 0, c k δ = 0 := by
  have hZ := impurity h0 h hi z
  obtain ⟨g1, g2⟩ := EI_transc hi hb
  have e1 : ∀ δ, Reg α 0 δ → Reg α 1 δ → minorZ (Q.hyperbolic (π * α)) z b 0 1 δ = Complex.exp (b * fI α (δ + eta α)) :=
    fun δ r0 r1 => (minorZ_lt α z b (by norm_num) δ).trans (hZ.FF_plus b r0 r1)
  have e2 : ∀ δ, Reg α (-1) δ → Reg α 0 δ → minorZ (Q.hyperbolic (π * α)) z b (-1) 0 δ =
      Complex.exp (b * fI α (δ - eta α)) := fun δ r1 r0 => (minorZ_lt α z b (by norm_num) δ).trans (hZ.FF_minus b r1 r0)
  have e : ∀ᶠ δ in 𝓝[≠] (0:ℂ), minorZ (Q.hyperbolic (π * α)) z b 0 1 δ / minorZ (Q.hyperbolic (π * α)) z b (-1) 0 δ =
      EI α b δ := by
    filter_upwards [reg_near (α := α) 0 0, reg_near (α := α) 1 0, reg_near (α := α) (-1) 0] with δ r0 r1 r2
    rw [e1 δ r0 r1, e2 δ r2 r0]
    exact (Complex.exp_sub _ _).symm.trans (congrArg Complex.exp (mul_sub _ _ _).symm)
  have hr : (b : ℂ) * (-2 * Complex.sinh (eta α)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hb) (mul_ne_zero (by norm_num) (sinh_eta_ne hi))
  have ht := ray_punctured hr
  refine ⟨e, fun m => (g1 m).congr' ?_, fun n c hc hs => g2 n hc ?_⟩
  · filter_upwards [ht.eventually e] with t h2; rw [h2]
  · filter_upwards [e, hs] with δ h1 h2; rw [← h1]; exact h2

/-! ### The residues at b = 0 -/

/-- **The residue of ∂_b log F_0d at b = 0** (13c_distinct.tex:193-199) for irrational 0 < α ≤ 1/2, all real z and every d ≥ 1:
δ ↦ ∂_b log F_0d(δ)|_{b=0} is meromorphic at δ = 0 and its residue is
(Res f_+) (χ_{d+1} - χ_{d-1})/(χ_2 χ_d) with Res f_+ = -[1], [1] = sinh η. -/
theorem residue_plane (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (z : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun δ => δ * fI α (δ + eta α)) (𝓝[≠] 0) (𝓝 (-Complex.sinh (eta α))) ∧
    MeromorphicAt (fun δ => logDeriv (fun b : ℝ => minorZ (Q.hyperbolic (π * α)) z b 0 d δ) 0) 0 ∧
    Tendsto (fun δ => δ * logDeriv (fun b : ℝ => minorZ (Q.hyperbolic (π * α)) z b 0 d δ) 0) (𝓝[≠] 0)
      (𝓝 (-Complex.sinh (eta α) * (((TBA.chi z (d+1) - TBA.chi z (d-1)) / (TBA.chi z 2 * TBA.chi z d) : ℝ) : ℂ))) := by
  simp only [minorZ_lt α z _ (show (0:ℤ) < d by omega)]
  exact ⟨res_plus hi, (impurity h0 h hi z).res_log hi hd⟩

/-- **The residues cannot cancel** (13c_distinct.tex:200-203): for irrational 0 < α ≤ 1/2, all real z and 1 ≤ v < d the residue
of ∂_b log(F_0d/F_0v)|_{b=0} at δ = 0 is [1] (r_v - r_d), r_d = (χ_{d+1} - χ_{d-1})/(χ_2 χ_d), and it is not zero, since r_d
decreases strictly in d: r_d = 1/d for z = 0 and r_d = tanh(|z|/2) coth(d|z|/2) for z ≠ 0. -/
theorem residue_ne (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (z : ℝ) {v d : ℕ} (hv : 1 ≤ v) (hd : v < d) :
    Tendsto (fun δ => δ * logDeriv (fun b : ℝ => minorZ (Q.hyperbolic (π * α)) z b 0 d δ /
        minorZ (Q.hyperbolic (π * α)) z b 0 v δ) 0) (𝓝[≠] 0)
      (𝓝 (Complex.sinh (eta α) * ((resQ z v - resQ z d : ℝ) : ℂ))) ∧
    Complex.sinh (eta α) * ((resQ z v - resQ z d : ℝ) : ℂ) ≠ 0 ∧ resQ z d < resQ z v ∧
    ∀ d : ℕ, 1 ≤ d → resQ z d = (TBA.chi z (d+1) - TBA.chi z (d-1)) / (TBA.chi z 2 * TBA.chi z d) ∧
      (z = 0 → resQ z d = 1 / d) ∧
      (z ≠ 0 → resQ z d = Real.tanh (|z|/2) * (Real.cosh (d * |z| / 2) / Real.sinh (d * |z| / 2))) := by
  have hZ := impurity h0 h hi z
  obtain ⟨h1, h2⟩ := hZ.res_quot hi hv hd
  simp only [minorZ_lt α z _ (show (0:ℤ) < d by omega), minorZ_lt α z _ (show (0:ℤ) < v by omega)]
  refine ⟨h1.congr' ?_, h2, resQ_lt z hv hd, fun d hd => ⟨rfl, fun e => by rw [e]; exact resQ_zero hd, fun e => resQ_ne e hd⟩⟩
  filter_upwards [reg_near (α := α) 0 0, reg_near (α := α) d 0, reg_near (α := α) v 0] with δ r0 rd rv
  have hz : ∀ e : ℕ, 1 ≤ e → Reg α e δ → FF α (Zd α z) 0 e 0 δ ≠ 0 ∧
      DifferentiableAt ℝ (fun b : ℝ => FF α (Zd α z) 0 e b δ) 0 := fun e he re => by
    refine ⟨?_, (hZ.FF_deriv 0 r0 re).differentiableAt⟩
    rw [FF_of_lt (by omega), hZ.zero (by omega) ((dfd_iff (by omega) δ).2 ⟨r0, re⟩)]
    exact Complex.ofReal_ne_zero.2 (chi_pos z (by omega)).ne'
  exact congrArg (δ * ·) (logDeriv_div (0:ℝ) (hz d (by omega) rd).1 (hz v hv rv).1 (hz d (by omega) rd).2 (hz v hv rv).2).symm

#print axioms minors_zero
#print axioms ratio_transc
#print axioms residue_plane
#print axioms residue_ne
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
