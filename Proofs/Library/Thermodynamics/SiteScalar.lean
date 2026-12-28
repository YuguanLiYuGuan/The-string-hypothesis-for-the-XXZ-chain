import XXZ.PhaseFourSiteSymbolic
import XXZ.PhaseFourSiteCoordinates

/-! Scalar recovery and simultaneous eigenvalues at imaginary
ordered shifts suffice for all site derivatives. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe

variable {n m d : ℕ} {z : ℂ} {P : Formula n}
    {θ : Shifts (2*n)} {v : Word n → ℂ} {τ : ℂ → ℂ}

def ScalarEquation (n : ℕ) (z : ℂ) (θ : Shifts (2*n)) (x : Values n 0) (τ : ℂ → ℂ) :=
  mapCoeff n (cosh z) x = fcSiteCoordinates n θ ∧
  ∀ u : ℂ, τ u * normDen n z u * (Q n x).eval (s (u+z/2)) =
    numeratorA (n:=n) θ z u * (Q n x).eval (s (u-z/2)) +
    numeratorD (n:=n) θ z u * (Q n x).eval (s (u+3*z/2))

def Recovers (m d : ℕ) (P : Formula n) : Prop :=
  ∀ᶠ z in 𝓝[≠] angle d m, ∀ θ x τ, AnalyticOnNhd ℂ τ Set.univ →
    ScalarEquation n z θ x τ → ∀ j, (P j).eval (observed n z θ τ) = unscaled n (δ m z) x j

structure PhysicalPoint (n : ℕ) (z : ℂ) (θ : Shifts (2*n)) where
  x : Word n → Values n 0
  v : Word n → Word n → ℂ
  τ : Word n → ℂ → ℂ
  ne : ∀ i, v i ≠ 0
  distinct : Function.Injective τ
  solution : ∀ i, ScalarEquation n z θ (x i) (τ i)
  eigen : ∀ i u, inhomogeneousSectorTransfer (2*n) n z θ u *ᵥ v i = τ i u • v i

def PhysicalPoints (n m d : ℕ) : Prop :=
  ∃ p : Shifts (2*n) → ℂ, AnalyticAt ℂ p 0 ∧ (∃ᶠ θ in 𝓝 0, p θ ≠ 0) ∧
    ∀ᶠ θ in 𝓝 0, Imaginary θ → p θ ≠ 0 →
      ∃ᶠ z in 𝓝[≠] angle d m, conj z = -z ∧ Nonempty (PhysicalPoint n z θ)

theorem analytic_spectrum (hs : sinh z ≠ 0) (hv : v ≠ 0)
    (he : ∀ u, inhomogeneousSectorTransfer (2*n) n z θ u *ᵥ v = τ u • v) :
    AnalyticOnNhd ℂ τ Set.univ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have h : τ = fun u => (∑ j, inhomogeneousSectorTransfer (2*n) n z θ u i j * v j) / v i := by
    funext u
    exact (eq_div_iff hi).mpr (congrFun (he u) i).symm
  rw [h]
  intro u _
  refine AnalyticAt.div ?_ analyticAt_const hi
  exact Finset.univ.analyticAt_fun_sum fun j _ =>
    (Step60.Free.Physical.entry n (η:=fun _ => z) analyticAt_const hs
      (δ:=fun _ => θ) analyticAt_const analyticAt_id i j).mul analyticAt_const

theorem pure_separate {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    (hg : AnalyticOnNhd ℂ g Set.univ) (h : f ≠ g) :
    ∃ u, conj u = -u ∧ f u ≠ g u := by
  by_contra! he
  have h₀ := one_variable (V:=ℂ) (r:=1) (f:=fun z => f z - g z) zero_lt_one
    (fun u _ => (hf u trivial).sub (hg u trivial)) (fun u _ hu => sub_eq_zero.mpr (he u hu))
  apply h
  apply hf.eq_of_eventuallyEq hg (z₀:=0)
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with u hu
  exact sub_eq_zero.mp (h₀ u hu)

theorem Recovers.test (hr : Recovers m d P) (hm : 2 ≤ m) (hd : d.Coprime m)
    (hs : ∃ᶠ z in 𝓝[≠] angle d m, conj z = -z ∧ Nonempty (PhysicalPoint n z θ)) :
    Nonempty (Test m d θ (recovered P)) := by
  obtain ⟨a,ha,h⟩ := exists_seq_forall_of_frequently
    (hs.and_eventually (hr.and (Jac.delta_event hm hd)))
  let D := fun i => (h i).1.2.some
  let v := fun i j => (‖(D i).v j‖ : ℂ)⁻¹ • (D i).v j
  have he (i j u) : inhomogeneousSectorTransfer (2*n) n (a i) θ u *ᵥ v i j =
      (D i).τ j u • v i j := by
    unfold v
    rw [mulVec_smul,(D i).eigen,smul_comm]
  have ht (i j) := analytic_spectrum (h i).2.2.1 ((D i).ne j) ((D i).eigen j)
  refine ⟨⟨a,fun i => (D i).x,v,ha,fun i => (h i).1.1,?_,
    fun i j => ((D i).solution j).1,?_,?_⟩⟩
  · intro i j
    unfold v
    exact (norm_smul _ _).trans (by
      rw [norm_inv,norm_real,Real.norm_of_nonneg (norm_nonneg _)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ((D i).ne j)))
  · intro i j k
    rw [recovered_action P (he i j),(h i).2.1 _ _ _ (ht i j) ((D i).solution j)]
  intro i j k hjk
  obtain ⟨u,hu,hn⟩ := pure_separate (ht i j) (ht i k) ((D i).distinct.ne hjk)
  exact ⟨u,_,_,hu,hn,he i j u,he i k u⟩



variable {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {t : Word n → ℂ → ℂ → ℂ}

theorem Recovers.homogeneous (hr : Recovers m d P)
    (h : Homogeneous n m d U H A B t) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∀ᶠ z in 𝓝[≠] angle d m, recovered P (z,0) = siteMatrix H A B z := by
  have he (i) : ∀ᶠ z in 𝓝[≠] angle d m, ∀ j,
      recovered P (z,0) j *ᵥ column H i z = data n (A i) (B i) z j • column H i z := by
    obtain ⟨w,hw,he⟩ := h.coordinates hm hd i
    filter_upwards [he,hw.site_eq (h.frame.line i),h.eigen.filter_mono nhdsWithin_le_nhds,
      (h.branch i).baxter.filter_mono nhdsWithin_le_nhds,
      (h.frame.line i).nonzero.filter_mono nhdsWithin_le_nhds,Jac.delta_event hm hd,hr]
      with z hx hs hz hb hv hc hr' j
    have hs' : ScalarEquation n z 0 (w z) (t i z) := by
      refine ⟨(fcSiteCoordinates_iff n 0 _ _).mpr (by simpa using hs),?_⟩
      rw [hx.1] at hb
      exact hb
    have ht : ∀ u, inhomogeneousSectorTransfer (2*n) n z 0 u *ᵥ column H i z =
        t i z u • column H i z := hz i
    rw [recovered_action P ht,hr' _ _ _ (analytic_spectrum hc.1 hv ht) hs' j,unscaled_apply]
    cases j with
    | inl j =>
      simp only [Sum.elim_inl,one_mul,data,coord,hx.1,Q,input_low]
      rfl
    | inr j =>
      have hn : j.val ≠ n := (show j.val < n from j.isLt).ne
      simp only [Sum.elim_inr,data,coord,ite_eq_right hn,hx.2,coeff_C_mul,FcWronskian.T,input_low]
      rfl
  filter_upwards [eventually_all.mpr he,h.frame.unit.filter_mono nhdsWithin_le_nhds] with z hz hu
  funext j
  have hw : recovered P (z,0) j * along H z =
      along H z * diagonal (fun i => data n (A i) (B i) z j) := by
    apply Matrix.ext
    intro k i
    rw [mul_diagonal]
    exact (congrFun (hz i j) k).trans (mul_comm _ _)
  rw [siteMatrix,localMatrix,←hw,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,mul_one]

theorem Homogeneous.variation_of_scalar (h : Homogeneous n m d U H A B t)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hr : Recovers m d P) (hs : PhysicalPoints n m d) :
    ∀ i, SiteVariation n m d (A i) (B i) := by
  have hn : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  refine h.variation hm hd (M:=recovered P)
    ⟨recovered_poles P hn,recovered_reads P _,?_,hr.homogeneous h hm hd⟩
  obtain ⟨p,hp,he,ht⟩ := hs
  refine ⟨p,hp,he,?_⟩
  filter_upwards [ht] with θ hθ hi ho
  exact hr.test hm hd (hθ hi ho)

end XXZ.Step61.Site

end

