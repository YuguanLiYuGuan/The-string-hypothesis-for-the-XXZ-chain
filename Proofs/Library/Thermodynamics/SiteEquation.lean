import XXZ.PhaseFourSiteUniversal

/-! Resolve §4. The unscaled matrix equation on ordered shifts
follows from the same imaginary-site test used to rule out poles.
The expression may be fixed once for all values of cosh η. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison

variable {n m d : ℕ} {M : ShiftOps n} {p : Shifts (2*n) → ℂ}

def matrixResidual (m : ℕ) (M : ShiftOps n) (j : Var n 0) (q : ℂ × Shifts (2*n)) : Sq n ℂ :=
  (Universal.fixed n (cosh q.1) j).matrix (scaleMatrix n (δ m q.1)⁻¹ (M q)) -
    fcSiteCoordinates n q.2 j • 1

theorem matrix_subst {α β : Type} (P : FcExpr β) (f : β → FcExpr α) (A : α → Sq n ℂ) :
    (P.subst f).matrix A = P.matrix (fun i => (f i).matrix A) := by
  induction P <;> simp_all only [FcExpr.subst,FcExpr.matrix]

set_option maxHeartbeats 500000 in
theorem ShiftPoles.matrixResidual (h : ShiftPoles (angle d m) M) (j : Var n 0) :
    FinitePole (angle d m) (Site.matrixResidual m M j) := by
  unfold Site.matrixResidual Universal.fixed
  simp only [matrix_subst]
  apply FinitePole.sub
  · apply FinitePole.expression
    rintro (_|k)
    · exact FinitePole.of_analytic
        ((analyticAt_cosh.comp analyticAt_fst).smul (analyticAt_const (v:=(1 : Sq n ℂ))))
    have hk : FinitePole (angle d m) (fun q => M q k) := h k
    rcases k with k|k
    · exact hk.scale (f:=fun _ => 1) (MeromorphicAt.const _ _)
    have hd' : MeromorphicAt (fun z => (δ m z)⁻¹) (angle d m) :=
      ((show AnalyticAt ℂ (fun z : ℂ => sinh (m*z)) (angle d m) by
        fun_prop).meromorphicAt.div analyticAt_sinh.meromorphicAt).inv
    change FinitePole (angle d m) (fun q => (δ m q.1)⁻¹ • M q (.inr k))
    exact hk.scale (f:=fun z => (δ m z)⁻¹) hd'
  apply FinitePole.of_analytic
  have ha := (analyticAt_pi_iff.mp (fcSiteCoordinates_analyticAt n 0) j)
  exact (ha.comp (f:=Prod.snd) (x:=(angle d m,(0:Shifts (2*n)))) analyticAt_snd).smul
    (analyticAt_const (v:=(1 : Sq n ℂ)))

theorem matrix_scalar {P : FcExpr (Var n 0)} {A : Var n 0 → Sq n ℂ}
    {W : Sq n ℂ} (hu : IsUnit W.det) (x : Word n → Values n 0) {a : ℂ}
    (he : ∀ j, A j * W = W * diagonal (fun k => x k j))
    (hs : ∀ k, P.eval (x k) = a) : P.matrix A = a • 1 := by
  have hh : P.matrix A * W = (a • (1:Sq n ℂ)) * W := by
    ext k l
    have h0 (j) : A j *ᵥ (fun t => W t l) = x l j • (fun t => W t l) := by
      funext i
      have hi := congrArg (fun Z : Sq n ℂ => Z i l) (he j)
      rw [mul_diagonal] at hi
      exact hi.trans (mul_comm _ _)
    have h' := (P.eigen (l:=0) (by intro; simp) h0).2
    rw [hs] at h'
    rw [Matrix.smul_mul,Matrix.one_mul]
    exact congrFun h' k
  calc
    _ = P.matrix A * W * W⁻¹ := by rw [Matrix.mul_assoc,mul_nonsing_inv _ hu,mul_one]
    _ = _ := by rw [hh,Matrix.mul_assoc,mul_nonsing_inv _ hu,mul_one]

theorem Samples.equation {θ : Shifts (2*n)}
    (h : Samples m d (fcSiteCoordinates n θ) (fun q => M (q.1,θ)))
    (j : Var n 0) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ᶠ z in 𝓝[≠] angle d m, matrixResidual m M j (z,θ) = 0 := by
  by_contra h'
  obtain ⟨i,hi,hi'⟩ := ((h.near.eventually (not_frequently.mp h')).and
    (h.near.eventually (Jac.delta_event hm hd))).exists
  apply hi
  apply sub_eq_zero.mpr
  apply matrix_scalar (h.unit i) (h.x i)
  · intro k
    rw [scaleMatrix,Matrix.smul_mul]
    have hh : M (h.z i,θ) k * h.W i = h.W i * diagonal
        (fun l => unscaled n (δ m (h.z i)) (h.x i l) k) := h.action i k
    rw [hh,←Matrix.mul_smul]
    congr 1
    ext u v
    simp only [Matrix.smul_apply,diagonal_apply,unscaled_apply]
    rcases k with k|k
    · simp
    simp [smul_eq_mul,mul_ite,inv_mul_cancel_left₀ hi'.2]
  intro k
  have hs := h.solutions i k
  rw [Universal.fixed_eval] at hs
  exact congrFun hs j

end XXZ.Step61.Site

end

/-! The matrix equation is automatic from the samples. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison

variable {n m d : ℕ} {M : ShiftOps n} {p : Shifts (2*n) → ℂ}
  {U : Mat n} {H : ℂ → Sq n ℂ} {A B : Word n → ℂ → ℂ[X]}
  {τ : Word n → ℂ → ℂ → ℂ}

theorem ShiftPoles.equation (hf : ShiftPoles (angle d m) M)
    (hm : 2 ≤ m) (hd : d.Coprime m)
    (hp : AnalyticAt ℂ p 0) (hn : ∃ᶠ θ in 𝓝 0, p θ ≠ 0)
    (hs : ∀ᶠ θ in 𝓝 0, Imaginary θ → p θ ≠ 0 → Nonempty (Test m d θ M)) :
    ∀ᶠ z in 𝓝[≠] angle d m, ∀ᶠ θ in 𝓝 0, ∀ j, Site.matrixResidual m M j (z,θ) = 0 := by
  have hη : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  have h (j : Var n 0) : ∀ᶠ z in 𝓝[≠] angle d m, ∀ᶠ θ in 𝓝 0, Site.matrixResidual m M j (z,θ) = 0 := by
    apply (hf.matrixResidual j).unique hp hn
    filter_upwards [hs,Moving.uniform (2*n) n hη] with θ hθ hY hi hn'
    obtain ⟨Y,hc,hy,he⟩ := hY hi
    obtain ⟨t⟩ := hθ hi hn'
    obtain ⟨b⟩ := t.basis hm hd hc hy he
    exact b.equation (M:=M) j hm hd
  exact (eventually_all.mpr h).mono (fun _ hz => eventually_all.mpr hz)

structure OrderedRecovery (m d : ℕ) (H : ℂ → Sq n ℂ)
    (A B : Word n → ℂ → ℂ[X]) (M : ShiftOps n) : Prop where
  poles : ShiftPoles (angle d m) M
  read : Reads M (angle d m)
  generic : ∃ p : Shifts (2*n) → ℂ, AnalyticAt ℂ p 0 ∧ (∃ᶠ θ in 𝓝 0, p θ ≠ 0) ∧
    ∀ᶠ θ in 𝓝 0, Imaginary θ → p θ ≠ 0 → Nonempty (Test m d θ M)
  homogeneous : ∀ᶠ z in 𝓝[≠] angle d m, M (z,0) = siteMatrix H A B z

theorem OrderedRecovery.ordered (h : OrderedRecovery m d H A B M)
    (hm : 2 ≤ m) (hd : d.Coprime m) : Ordered m d H A B M := by
  refine ⟨h.poles,h.read,h.generic,h.homogeneous,?_⟩
  obtain ⟨p,hp,hn,hs⟩ := h.generic
  filter_upwards [h.poles.equation hm hd hp hn hs] with z hz
  exact ⟨Universal.fixed n (cosh z),Universal.fixed_eval n _,hz.mono fun _ he j =>
    sub_eq_zero.mp (he j)⟩

theorem Homogeneous.variation (h : Homogeneous n m d U H A B τ)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hr : OrderedRecovery m d H A B M) :
    ∀ i, SiteVariation n m d (A i) (B i) :=
  (hr.ordered hm hd).variation h.frame hm hd

end XXZ.Step61.Site

end


