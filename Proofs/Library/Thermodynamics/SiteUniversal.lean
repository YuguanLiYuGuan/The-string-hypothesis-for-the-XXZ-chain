import XXZ.PhaseFourSiteOrdered
import XXZ.FcRecovery

/-! The coefficient representation from FcWronskianExpr with one
extra variable for cosh η. The ordered matrix evaluations can
therefore be continued in η without choosing expressions separately. -/
noncomputable section
open Polynomial
namespace XXZ.Step61.Site.Universal
open Step37 FcWronskian Auxiliary

variable {κ : Type*}

private def Scalar (f : (κ → ℂ) → ℂ) : Prop := ∃ p : FcExpr κ, ∀ x, f x = p.eval x

private theorem scalar_const (a : ℂ) : Scalar (κ := κ) (fun _ => a) :=
  ⟨.const a, fun _ => rfl⟩

private theorem scalar_var (i : κ) : Scalar (fun x : κ → ℂ => x i) :=
  ⟨.var i, fun _ => rfl⟩

private theorem scalar_add {f g : (κ → ℂ) → ℂ} (hf : Scalar f) (hg : Scalar g) :
    Scalar (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨.add p q, fun x => congrArg₂ (·+·) (hp x) (hq x)⟩

private theorem scalar_mul {f g : (κ → ℂ) → ℂ} (hf : Scalar f) (hg : Scalar g) :
    Scalar (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨.mul p q, fun x => congrArg₂ (·*·) (hp x) (hq x)⟩

private theorem scalar_sub {f g : (κ → ℂ) → ℂ} (hf : Scalar f) (hg : Scalar g) :
    Scalar (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    scalar_add hf (scalar_mul (scalar_const (-1)) hg)

private theorem scalar_sum {α : Type*} (s : Finset α) (f : α → (κ → ℂ) → ℂ)
    (h : ∀ i, Scalar (f i)) : Scalar (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using scalar_const (κ := κ) 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact scalar_add (h i) ih

private def Family (p : (κ → ℂ) → ℂ[X]) : Prop := ∀ i, Scalar (fun x => (p x).coeff i)

private theorem family_const (a : ℂ[X]) : Family (κ := κ) (fun _ => a) :=
  fun i => scalar_const (a.coeff i)

private theorem family_C {a : (κ → ℂ) → ℂ} (ha : Scalar a) : Family (fun x => C (a x)) := by
  intro i
  cases i with
  | zero => simpa using ha
  | succ n => simpa using scalar_const (κ := κ) 0

private theorem family_add {p q : (κ → ℂ) → ℂ[X]} (hp : Family p) (hq : Family q) :
    Family (fun x => p x + q x) := by
  intro i
  simp only [coeff_add]
  exact scalar_add (hp i) (hq i)

private theorem family_sub {p q : (κ → ℂ) → ℂ[X]} (hp : Family p) (hq : Family q) :
    Family (fun x => p x - q x) := by
  intro i
  simp only [coeff_sub]
  exact scalar_sub (hp i) (hq i)

private theorem family_mul {p q : (κ → ℂ) → ℂ[X]} (hp : Family p) (hq : Family q) :
    Family (fun x => p x * q x) := by
  intro i
  simp only [coeff_mul]
  exact scalar_sum _ (fun k : ℕ × ℕ => fun x => (p x).coeff k.1 * (q x).coeff k.2)
    (fun k => scalar_mul (hp k.1) (hq k.2))


private theorem family_sum (i : κ) : Family (fun x => argSum (x i)) :=
  family_add
    (family_mul (family_C (scalar_mul (scalar_const 2) (scalar_var i))) (family_const X))
    (family_C (scalar_sub (scalar_var i) (scalar_const 1)))

private theorem family_prod (i : κ) : Family (fun x => argProd (x i)) := by
  have h := family_sub (family_const X)
    (family_C (scalar_mul (scalar_sub (scalar_var i) (scalar_const 1)) (scalar_const 2⁻¹)))
  simpa only [argProd,pow_two,div_eq_mul_inv] using family_mul h h

private theorem family_reduce (i : κ) (n : ℕ) (a : ℂ) (v : Fin n → κ) :
    Family (fun x => (reduce (x i) n a (x ∘ v)).1) ∧
    Family (fun x => (reduce (x i) n a (x ∘ v)).2) := by
  induction n with
  | zero => exact ⟨family_const _,family_const _⟩
  | succ n ih =>
    obtain ⟨h,k⟩ := ih (fun j => v j.succ)
    exact ⟨family_add (family_mul (family_sum i) h) k,
      family_sub (family_C (scalar_var (v 0))) (family_mul (family_prod i) h)⟩

private theorem family_site (n : ℕ) :
    Family (fun x : Option (Var n 0) → ℂ => FcWronskian.site n (x none) (x ∘ some)) := by
  obtain ⟨a,b⟩ := family_reduce (κ:=Option (Var n 0)) none n 1 (some ∘ Sum.inl)
  obtain ⟨c,d⟩ := family_reduce (κ:=Option (Var n 0)) none n 0 (some ∘ Sum.inr)
  unfold FcWronskian.site product divided
  simp only [pow_two]
  exact family_add
    (family_add (family_add
      (family_mul (family_prod none) (family_mul a a))
      (family_mul (family_mul (family_sum none) a) b)) (family_mul b b))
    (family_mul (family_const (1+X)) (family_sub (family_mul c b) (family_mul d a)))

def P (n : ℕ) (j : Var n 0) : FcExpr (Option (Var n 0)) :=
  Classical.choose (family_site n (finSumFinEquiv j).val)

def fixed (n : ℕ) (z : ℂ) (j : Var n 0) :=
  (P n j).subst (fun i => i.elim (.const z) FcExpr.var)

theorem fixed_eval (n : ℕ) (z : ℂ) : mapCoeff n z = fcValues (fixed n z) := by
  funext x j
  unfold fcValues fixed
  rw [FcExpr.eval_subst]
  exact Classical.choose_spec (family_site n (finSumFinEquiv j).val)
    (fun i => (i.elim (FcExpr.const z) FcExpr.var).eval x)

end XXZ.Step61.Site.Universal

end

/-! Finite order poles only in the η variable. The clearing
exponent can increase in a polynomial calculation. -/
noncomputable section
open Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison

variable {n m d : ℕ} {α : ℂ}
  {A B : ℂ × Shifts (2*n) → Sq n ℂ}

def FinitePole (α : ℂ) (A : ℂ × Shifts (2*n) → Sq n ℂ) :=
  ∃ (k : ℕ) (F : ℂ × Shifts (2*n) → Sq n ℂ), AnalyticAt ℂ F (α,0) ∧
    ∀ᶠ x in 𝓝 (α,(0 : Shifts (2*n))), x.1 ≠ α → F x = (x.1-α)^k • A x

theorem FinitePole.of_analytic (h : AnalyticAt ℂ A (α,0)) : FinitePole α A :=
  ⟨0,A,h,Eventually.of_forall fun x _ => by simp⟩

theorem FinitePole.mul (ha : FinitePole α A) (hb : FinitePole α B) :
    FinitePole α (fun x => A x * B x) := by
  obtain ⟨k,F,hF,he⟩ := ha
  obtain ⟨l,G,hG,hg⟩ := hb
  refine ⟨k+l,fun x => F x * G x,hF.mul hG,?_⟩
  filter_upwards [he,hg] with x hx hy hn
  rw [hx hn,hy hn,smul_mul_assoc,mul_smul_comm,smul_smul,pow_add]

theorem FinitePole.add (ha : FinitePole α A) (hb : FinitePole α B) :
    FinitePole α (fun x => A x + B x) := by
  obtain ⟨k,F,hF,he⟩ := ha
  obtain ⟨l,G,hG,hg⟩ := hb
  have hh : AnalyticAt ℂ (fun x : ℂ × Shifts (2*n) => x.1-α) (α,0) :=
    analyticAt_fst.sub analyticAt_const
  refine ⟨k+l,fun x => (x.1-α)^l • F x + (x.1-α)^k • G x,
    ((hh.pow l).smul hF).add ((hh.pow k).smul hG),?_⟩
  filter_upwards [he,hg] with x hx hy hn
  rw [hx hn,hy hn,smul_smul,smul_smul,mul_comm ((x.1-α)^l),pow_add,smul_add]

theorem FinitePole.scale (ha : FinitePole α A) {f : ℂ → ℂ} (hf : MeromorphicAt f α) :
    FinitePole α (fun x => f x.1 • A x) := by
  obtain ⟨k,F,hF,he⟩ := ha
  obtain ⟨l,hl⟩ := hf
  refine ⟨l+k,fun x => ((x.1-α)^l • f x.1) • F x,
    (hl.comp (f:=Prod.fst) (x:=(α,(0:Shifts (2*n)))) analyticAt_fst).smul hF,?_⟩
  filter_upwards [he] with x hx hn
  rw [hx hn,smul_eq_mul,smul_smul,pow_add,smul_smul,mul_right_comm]

theorem FinitePole.sub (ha : FinitePole α A) (hb : FinitePole α B) :
    FinitePole α (fun x => A x - B x) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using
    ha.add (hb.scale (f:=fun _ => -1) (MeromorphicAt.const _ _))

theorem FinitePole.expression {κ : Type} (P : FcExpr κ)
    {M : ℂ × Shifts (2*n) → κ → Sq n ℂ}
    (h : ∀ j, FinitePole α (fun x => M x j)) :
    FinitePole α (fun x => P.matrix (M x)) := by
  induction P with
  | const a => exact FinitePole.of_analytic (analyticAt_const (v:=a • (1 : Sq n ℂ)))
  | var i => exact h i
  | add _ _ hp hq => exact hp.add hq
  | mul _ _ hp hq => exact hp.mul hq

theorem FinitePole.unique (ha : FinitePole α A) {p : Shifts (2*n) → ℂ}
    (hp : AnalyticAt ℂ p 0) (hn : ∃ᶠ θ in 𝓝 0, p θ ≠ 0)
    (hs : ∀ᶠ θ in 𝓝 0, Imaginary θ → p θ ≠ 0 →
      ∃ᶠ z in 𝓝[≠] α, A (z,θ) = 0) :
    ∀ᶠ z in 𝓝[≠] α, ∀ᶠ θ in 𝓝 0, A (z,θ) = 0 := by
  obtain ⟨k,F,hF,he⟩ := ha
  have hg := hF.eventually_analyticAt.and he
  rw [nhds_prod_eq] at hg
  obtain ⟨U,hU,W,hW,huw⟩ := mem_prod_iff.mp hg
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds α hr),
    self_mem_nhdsWithin] with z hz hz'
  have hu : ∀ θ ∈ W, AnalyticAt ℂ F (z,θ) :=
    fun θ hθ => (huw (show (z,θ) ∈ U ×ˢ W from ⟨hr' hz,hθ⟩)).1
  have h0 : ∀ᶠ θ in 𝓝 0, F (z,θ) = 0 := by
    have hf : AnalyticAt ℂ (fun θ => F (z,θ)) 0 :=
      (hu 0 (mem_of_mem_nhds hW)).comp (f:=fun θ => (z,θ)) (analyticAt_const.prod analyticAt_id)
    apply outside_zero hf hp hn
    filter_upwards [hs,hW] with θ hθ hw hi hn'
    have hg : AnalyticOnNhd ℂ (fun w => F (w,θ)) (Metric.ball α r) :=
      fun w h => (huw (show (w,θ) ∈ U ×ˢ W from ⟨hr' h,hw⟩)).1.comp
        (f:=fun t => (t,θ)) (analyticAt_id.prod analyticAt_const)
    have he' : ∃ᶠ w in 𝓝[≠] α, F (w,θ) = 0 := by
      refine ((hθ hi hn').and_eventually
        ((eventually_mem_set.mpr (show U ∈ 𝓝[≠] α from mem_nhdsWithin_of_mem_nhds hU)).and
          (eventually_mem_set.mpr self_mem_nhdsWithin))).mono ?_
      rintro w ⟨he'',hw',hne⟩
      have hi' := (huw (show (w,θ) ∈ U ×ˢ W from ⟨hw',hw⟩)).2 hne
      exact hi'.trans (by rw [he'',smul_zero])
    exact hg.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_ball α r).isPreconnected (Metric.mem_ball_self hr) he' hz
  filter_upwards [h0,hW] with θ hθ hw
  have h' : F (z,θ) = (z-α)^k • A (z,θ) :=
    (huw (show (z,θ) ∈ U ×ˢ W from ⟨hr' hz,hw⟩)).2 hz'
  rw [h'] at hθ
  exact (smul_eq_zero.mp hθ).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (show z ≠ α from hz')))

end XXZ.Step61.Site

end

