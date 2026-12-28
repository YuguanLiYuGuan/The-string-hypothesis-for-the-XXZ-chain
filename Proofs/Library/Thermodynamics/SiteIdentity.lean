import XXZ.PhaseFourSiteCharacters

/-! Extend actual positive-real samples from FcReadEigen in the
spectral variable. All site identities will be evaluated first
on this common basis. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe

variable {n : ℕ} {θ : Shifts (2*n)} {z : ℂ} {v : Word n → ℂ}
    {t : FcParameter → ℂ} {x : Values n 0} {r : ℝ}

theorem equal_positive {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    (hg : AnalyticOnNhd ℂ g Set.univ) (he : ∀ u : FcParameter, f u.val = g u.val) :
    f = g := by
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := ({1} : Set ℝ)ᶜ))
    exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx =>
      fun e => hx (ofReal_eq_one.mp e))
  apply hf.eq_of_frequently_eq hg (z₀:=1)
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))]
    with x hx using he ⟨x,hx⟩

theorem entire_character (hs : sinh z ≠ 0) (hv : v ≠ 0)
    (he : ∀ u : FcParameter,
      inhomogeneousSectorTransfer (2*n) n z θ u.val *ᵥ v = t u • v) :
    ∃ τ : ℂ → ℂ, AnalyticOnNhd ℂ τ Set.univ ∧ (∀ u : FcParameter, τ u.val = t u) ∧
      ∀ u, inhomogeneousSectorTransfer (2*n) n z θ u *ᵥ v = τ u • v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let b := fun (k : Word n) (u : ℂ) => (inhomogeneousSectorTransfer (2*n) n z θ u *ᵥ v) k
  have hb (k) : AnalyticOnNhd ℂ (b k) Set.univ := by
    intro u _
    simp only [b,Matrix.mulVec,dotProduct]
    exact Finset.univ.analyticAt_fun_sum fun j _ =>
      (Step60.Free.Physical.entry n (η:=fun _ => z) analyticAt_const hs
        (δ:=fun _ => θ) analyticAt_const analyticAt_id k j).mul analyticAt_const
  let τ := fun u => b i u / v i
  have ht : AnalyticOnNhd ℂ τ Set.univ := fun u _ => (hb i u trivial).div analyticAt_const hi
  have hτ (u : FcParameter) : τ u.val = t u := (div_eq_iff hi).mpr (congrFun (he u) i)
  refine ⟨τ,ht,hτ,?_⟩
  intro u
  funext k
  have hw : b k = fun u => τ u * v k := by
    apply equal_positive (hb k) (fun u _ => (ht u trivial).mul analyticAt_const)
    intro w
    rw [Pi.mul_apply,hτ]
    exact congrFun (he w) k
  exact congrFun hw u

theorem physical_equation (hr : 0 < r) (hv : v ≠ 0)
    (hx : mapCoeff n (cosh r) x = fcSiteCoordinates n θ)
    (hp : ∀ u : FcParameter, t u * betheDenominator n x r u.val = betheNumerator n x r u.val)
    (he : ∀ u : FcParameter,
      inhomogeneousSectorTransfer (2*n) n r θ u.val *ᵥ v = t u • v) :
    ∃ τ : ℂ → ℂ, ScalarEquation n r θ x τ ∧
      ∀ u, inhomogeneousSectorTransfer (2*n) n r θ u *ᵥ v = τ u • v := by
  have hs : sinh (r:ℂ) ≠ 0 := by
    rw [← ofReal_sinh,ofReal_ne_zero]
    exact (Real.sinh_pos_iff.mpr hr).ne'
  obtain ⟨τ,ht,hτ,he'⟩ := entire_character hs hv he
  refine ⟨τ,⟨hx,?_⟩,he'⟩
  let f := fun u : ℂ => τ u * normDen n r u * (Q n x).eval (s (u+r/2))
  let g := fun u : ℂ => numeratorA θ r u * (Q n x).eval (s (u-r/2)) +
    numeratorD θ r u * (Q n x).eval (s (u+3*r/2))
  have e (y : ℂ) : (site n (cosh r) x).eval (s y) = sitePower θ y := by
    simp only [(fcSiteCoordinates_iff n θ _ _).mp hx,eval_prod,eval_sub,eval_X,eval_C,
      sitePower,s]
  have ha (u) (y : ℂ → ℂ) (hy : AnalyticAt ℂ y u) (p : ℂ[X]) :
      AnalyticAt ℂ (fun q => p.eval (s (y q))) u := by
    simpa only [coe_aeval_eq_eval,s,Pi.pow_apply,Function.comp_apply] using!
      ((analyticAt_sinh.comp hy).pow 2).aeval_polynomial p
  have hf : AnalyticOnNhd ℂ f Set.univ := by
    intro u _
    have hh : AnalyticAt ℂ (normDen n r) u := by unfold normDen;fun_prop
    exact ((ht u trivial).mul hh).mul (ha u (fun q => q+r/2) (by fun_prop) _)
  have hg : AnalyticOnNhd ℂ g Set.univ := by
    intro u _
    have hm : AnalyticAt ℂ (fun q => 2*sinh (q+r)*cosh q) u := by fun_prop
    have hn : AnalyticAt ℂ (fun q => 2*sinh q*cosh (q+r)) u := by fun_prop
    simp only [g,numeratorA,numeratorD,←e]
    exact ((hm.mul (ha u (fun q => q+r) (by fun_prop) _)).mul
      (ha u (fun q => q-r/2) (by fun_prop) _)).add
      ((hn.mul (ha u id analyticAt_id _)).mul (ha u (fun q => q+3*r/2) (by fun_prop) _))
  refine fun u => congrFun (equal_positive hf hg ?_) u
  intro u
  have h := hp u
  rw [betheDenominator,betheNumerator,betheD_eq,betheA,e,e] at h
  change t u * _ = numeratorA θ r u.val / normDen n r u.val * _ +
    numeratorD θ r u.val / normDen n r u.val * _ at h
  have hd := Step60.Fusion.den_ne n hr u
  unfold f g
  rw [hτ,mul_comm (t u),mul_assoc,h,mul_add,←mul_assoc,←mul_assoc (normDen _ _ _),
    mul_div_cancel₀ _ hd,mul_div_cancel₀ _ hd]

end XXZ.Step61.Site

end

/-! Continue scalar identities on positive real samples via
ordered matrix expressions. The possible poles come only from η. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe

variable {n : ℕ}

private theorem entry_formula {I : Type*} [DecidableEq I] (i j : I) (u : ℂ)
    (w : ℂ → SpinAmplitudes I) (hw : ∀ x, Meromorphic (fun z => w z x)) (x : I → Bool) :
    Meromorphic (fun z => localR i j z u (w z) x) := by
  have hs : Meromorphic sinh := fun _ => analyticAt_sinh.meromorphicAt
  by_cases h : x i = x j
  · simp only [localR,ite_eq_left h]
    have ha : Meromorphic (fun z => sinh (u+z)) :=
      fun _ => (analyticAt_sinh.comp (analyticAt_const.add analyticAt_id)).meromorphicAt
    exact (ha.div hs).mul (hw x)
  simp only [localR,ite_eq_right h,swapSpin]
  exact (((Meromorphic.const _).div hs).mul (hw x)).add (hw _)

private theorem row_formula {I : Type*} [DecidableEq I] (i : I) (δ : I → ℂ) (bs : List I)
    (u : ℂ) (w : ℂ → SpinAmplitudes I) (hw : ∀ x, Meromorphic (fun z => w z x)) (x : I → Bool) :
    Meromorphic (fun z => inhomogeneousSpinRow i z δ bs u (w z) x) := by
  induction bs generalizing w x with
  | nil => exact hw x
  | cons j bs ih =>
    let v := fun z => localR i j z (u+δ j) (w z)
    have hv : ∀ x, Meromorphic (fun z => v z x) := entry_formula i j _ w hw
    exact entry_formula i j (u-δ j) (fun z => inhomogeneousSpinRow i z δ bs u (v z))
      (ih v hv) x

theorem transfer_entries (n : ℕ) (θ : Shifts (2*n)) (u : ℂ) :
    Entries (fun z => inhomogeneousSectorTransfer (2*n) n z θ u) := by
  intro s t
  have h (b : Bool) := row_formula none (Option.elim' 0 θ)
    ((List.ofFn (id : Fin (2*n) → Fin (2*n))).map some) u
    (fun _ => auxKet b (basisAmplitude t)) (fun _ => Meromorphic.const _) (addAux b (sectorBits s))
  exact (h false).add (h true)

def applied (q : FcExpr (Symbol n)) (z : ℂ) (θ : Shifts (2*n)) :=
  q.matrix (operators n (z,θ))

theorem applied_action (q : FcExpr (Symbol n))
    {z : ℂ} {θ : Shifts (2*n)} {v : Word n → ℂ} {τ : ℂ → ℂ}
    (he : ∀ u, inhomogeneousSectorTransfer (2*n) n z θ u *ᵥ v = τ u • v) :
    applied q z θ *ᵥ v = q.eval (observed n z θ τ) • v := by
  apply (q.eigen (l:=0) (by intro; simp) ?_).2
  rintro (f|k|u)
  · change (f.val z • (1:Sq n ℂ)) *ᵥ v = _
    rw [smul_mulVec,one_mulVec];rfl
  · change (fcSiteCoordinates n θ k • (1:Sq n ℂ)) *ᵥ v = _
    rw [smul_mulVec,one_mulVec];rfl
  exact he u

theorem applied_entries (q : FcExpr (Symbol n)) (θ : Shifts (2*n)) :
    Entries (fun z => applied q z θ) := by
  induction q with
  | const c => exact fun i j => Meromorphic.const _
  | var k =>
    rcases k with f|i|u
    · exact fun i j => f.property.mul (Meromorphic.const ((1:Sq n ℂ) i j))
    · exact fun a b => Meromorphic.const ((fcSiteCoordinates n θ i • (1:Sq n ℂ)) a b)
    exact transfer_entries n θ u
  | add p q hp hq => exact fun i j => (hp i j).add (hq i j)
  | mul p q hp hq =>
    intro i j z
    change MeromorphicAt (fun z => (applied p z θ * applied q z θ) i j) _
    simp only [Matrix.mul_apply]
    exact MeromorphicAt.fun_sum (fun k _ => ((hp i k).mul (hq k j)) z)

private theorem analytic_entries {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {F : E → Sq n ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun q => F q i j) x) : AnalyticAt ℂ F x := by
  have hf : F = ∑ i, ∑ j, fun q => F q i j • Matrix.single i j (1 : ℂ) := by
    funext q
    simp only [Finset.sum_apply,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [hf]
  exact Finset.univ.analyticAt_sum fun i _ => Finset.univ.analyticAt_sum fun j _ =>
    (h i j).smul analyticAt_const

theorem applied_sites (q : FcExpr (Symbol n)) (z : ℂ) :
    AnalyticOnNhd ℂ (applied q z) Set.univ := by
  intro θ _
  induction q with
  | const c => exact analyticAt_const
  | var k =>
    rcases k with f|i|u
    · exact analyticAt_const (v:=f.val z • (1:Sq n ℂ))
    · exact (analyticAt_pi_iff.mp (fcSiteCoordinates_analyticAt n θ) i).smul
        (analyticAt_const (v:=(1:Sq n ℂ)))
    apply analytic_entries
    exact fcTransfer_entry_analyticAt n z (δ:=id) analyticAt_id (u:=fun _ => u) analyticAt_const
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

def Vanishes (n : ℕ) (f : ℂ → Shifts (2*n) → (ℂ → ℂ) → ℂ) :=
  ∀ r : ℝ, 0 < r → ∀ θ τ x, JointCharacter n r θ τ → ScalarEquation n r θ x τ → f r θ τ = 0

theorem zero_applied (q : FcExpr (Symbol n))
    (h : Vanishes n (fun z θ τ => q.eval (observed n z θ τ))) {r : ℝ} (hr : 0 < r)
    (θ : Shifts (2*n)) : applied q r θ = 0 := by
  obtain ⟨p,hp⟩ := fc_read_eigen_at_sites hr (paired_physical n hr)
  have hq := applied_sites q r
  have hc : IsClosed {φ | applied q r φ = 0} :=
    isClosed_eq (continuous_iff_continuousAt.mpr fun φ => (hq φ trivial).continuousAt) continuous_const
  have h0 : applied q r =ᶠ[𝓝 0] 0 := by
    refine mem_of_superset hp (closure_minimal ?_ hc)
    rintro φ ⟨v,w,t,hv,hw,hs,ht,he,he'⟩
    apply zero_of_span _ v (fc_joint_basis _ v w hv hw he')
    intro i
    obtain ⟨τ,ha,hb⟩ := physical_equation hr (hv i) (hs i) (ht i) (he i)
    have hz : q.eval (observed n r φ τ) = 0 := h r hr _ _ _ ⟨_,hv i,hb⟩ ha
    rw [applied_action q hb,hz,zero_smul]
  exact congrFun (hq.eq_of_eventuallyEq analyticOnNhd_const h0) θ

theorem zero_at (q : FcExpr (Symbol n))
    (h : Vanishes n (fun z θ τ => q.eval (observed n z θ τ)))
    {z : ℂ} {θ : Shifts (2*n)} {τ : ℂ → ℂ}
    (ha : AnalyticAt ℂ (fun u => applied q u θ) z) (hj : JointCharacter n z θ τ) :
    q.eval (observed n z θ τ) = 0 := by
  obtain ⟨v,hv,he⟩ := hj
  have hr (i j) : ∀ᶠ y in 𝓝[≠] z, applied q y θ i j = 0 :=
    ray (applied_entries q θ i j) (fun r hr => by change applied q r θ i j = 0; rw [zero_applied q h hr];rfl) z
  have hz : ∀ᶠ y in 𝓝[≠] z, applied q y θ = 0 := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hr i)] with y hy
    exact Matrix.ext hy
  have e : applied q z θ = 0 :=
    tendsto_nhds_unique (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hz.mono fun _ e => e.symm))
  have ha' := applied_action q he
  rw [e,zero_mulVec] at ha'
  exact (smul_eq_zero.mp ha'.symm).resolve_right hv

end XXZ.Step61.Site

end

/-! Polynomial expressions with simultaneous regularity in η.
The same punctured neighbourhood works for every spectral
parameter u in the Baxter equation. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe

variable {n m d : ℕ} {P : Formula n} {z : ℂ} {θ : Shifts (2*n)} {τ : ℂ → ℂ}

def scalarOutput (P : Formula n) (z : ℂ) (θ : Shifts (2*n)) (τ : ℂ → ℂ) : Values n 0 :=
  fun j => (P j).eval (observed n z θ τ)

def UnscaledRead (P : Formula n) : Prop :=
  ∀ z, sinh z ≠ 0 → (∀ j : Fin n, pivot j z ≠ 0) →
    ∀ θ x τ, JointCharacter n z θ τ → ScalarEquation n z θ x τ → scalarOutput P z θ τ = x

def Eligible (P : Formula n) (z : ℂ) (θ : Shifts (2*n)) :=
  sinh z ≠ 0 ∧ ∀ j, AnalyticAt ℂ (fun u => applied (P j) u θ) z

theorem asExpr_analytic (q : FcExpr (RegularSymbol n)) (hs : sinh z ≠ 0)
    (hp : ∀ j : Fin n, pivot j z ≠ 0) (θ : Shifts (2*n)) :
    AnalyticAt ℂ (fun y => applied (asExpr q) y θ) z := by
  induction q with
  | const c => exact analyticAt_const
  | var k =>
    rcases k with f|i|u
    · exact (f.property.2 z hs hp).smul (analyticAt_const (v:=(1:Sq n ℂ)))
    · exact analyticAt_const (v:=fcSiteCoordinates n θ i • (1:Sq n ℂ))
    apply Bethe.matrix_analyticAt_of_entries
    exact Step60.Free.Physical.entry n (z:=z) (η:=id) analyticAt_id hs
      (δ:=fun _ => θ) analyticAt_const (u:=fun _ => u) analyticAt_const
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

theorem regular_read (n : ℕ) : ∃ P : Formula n, UnscaledRead P ∧
    ∀ z, sinh z ≠ 0 → (∀ j : Fin n, pivot j z ≠ 0) → ∀ θ, Eligible P z θ := by
  have h (j : Var n 0) : KnownJoint n (fun x => x j) := by
    rcases j with j|j
    · exact Ray.q_known j
    exact KnownJoint.companion Ray.q_known j
  choose g hg using h
  refine ⟨fun j => asExpr (g j),?_,fun _ hs hp θ => ⟨hs,fun j => asExpr_analytic (g j) hs hp θ⟩⟩
  intro z hs hp θ x τ ht hx
  funext j
  exact (asExpr_eval (g j) z θ τ).trans (hg j z hs hp θ x τ ht hx)

theorem unscaled_read (n : ℕ) : ∃ P : Formula n, UnscaledRead P := by
  obtain ⟨P,hp,_⟩ := regular_read n
  exact ⟨P,hp⟩

theorem eligible_event (P : Formula n) (θ : Shifts (2*n)) (α : ℂ) :
    ∀ᶠ z in 𝓝[≠] α, Eligible P z θ := by
  have hs : ∀ᶠ z in 𝓝[≠] α, sinh z ≠ 0 := by
    simpa using sinh_add_eventually_ne α 0
  refine hs.and (eventually_all.mpr fun j => ?_)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun k =>
    (applied_entries (P j) θ i k α).eventually_analyticAt] with z hz
  exact Bethe.matrix_analyticAt_of_entries hz

def Expressed (P : Formula n) (f : ℂ → Shifts (2*n) → (ℂ → ℂ) → ℂ) : Prop :=
  ∃ q : FcExpr (Symbol n), (∀ z θ τ, q.eval (observed n z θ τ) = f z θ τ) ∧
    ∀ z θ, Eligible P z θ → AnalyticAt ℂ (fun u => applied q u θ) z

namespace Expressed

variable {f g : ℂ → Shifts (2*n) → (ℂ → ℂ) → ℂ}

theorem zero (h : Expressed P f) (hv : Vanishes n f)
    (he : Eligible P z θ) (hj : JointCharacter n z θ τ) : f z θ τ = 0 := by
  obtain ⟨q,hq,ha⟩ := h
  rw [←hq]
  refine zero_at q ?_ (ha z θ he) hj
  intro r hr θ τ x ht hx
  exact (hq r θ τ).trans (hv r hr θ τ x ht hx)


theorem add (hf : Expressed P f) (hg : Expressed P g) :
    Expressed P (fun z θ τ => f z θ τ + g z θ τ) := by
  obtain ⟨q,hq,ha⟩ := hf
  obtain ⟨r,hr,hb⟩ := hg
  exact ⟨.add q r,fun z θ τ => congrArg₂ (·+·) (hq z θ τ) (hr z θ τ),
    fun z θ h => (ha z θ h).add (hb z θ h)⟩

theorem mul (hf : Expressed P f) (hg : Expressed P g) :
    Expressed P (fun z θ τ => f z θ τ * g z θ τ) := by
  obtain ⟨q,hq,ha⟩ := hf
  obtain ⟨r,hr,hb⟩ := hg
  exact ⟨.mul q r,fun z θ τ => congrArg₂ (·*·) (hq z θ τ) (hr z θ τ),
    fun z θ h => (ha z θ h).mul (hb z θ h)⟩

theorem const (P : Formula n) (c : ℂ) : Expressed P (fun _ _ _ => c) :=
  ⟨.const c,fun _ _ _ => rfl,fun _ _ _ => analyticAt_const⟩

theorem sub (hf : Expressed P f) (hg : Expressed P g) :
    Expressed P (fun z θ τ => f z θ τ - g z θ τ) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const P (-1)).mul hg)

theorem scalar (P : Formula n) (b : ℂ → ℂ) (ha : ∀ z, AnalyticAt ℂ b z) :
    Expressed P (fun z _ _ => b z) :=
  ⟨.var (.inl ⟨b,fun z => (ha z).meromorphicAt⟩),fun _ _ _ => rfl,
    fun z _ _ => (ha z).smul (analyticAt_const (v:=(1:Sq n ℂ)))⟩

theorem coord (P : Formula n) (j : Var n 0) :
    Expressed P (fun z θ τ => scalarOutput P z θ τ j) :=
  ⟨P j,fun _ _ _ => rfl,fun _ _ h => h.2 j⟩

theorem site (P : Formula n) (j : Var n 0) :
    Expressed P (fun _ θ _ => fcSiteCoordinates n θ j) :=
  ⟨.var (.inr (.inl j)),fun _ _ _ => rfl,fun _ θ _ =>
    analyticAt_const (v:=fcSiteCoordinates n θ j • (1:Sq n ℂ))⟩

theorem spectrum (P : Formula n) (u : ℂ) :
    Expressed P (fun _ _ τ => τ u) := by
  refine ⟨.var (.inr (.inr u)),fun _ _ _ => rfl,?_⟩
  intro z θ h
  apply Bethe.matrix_analyticAt_of_entries
  exact Step60.Free.Physical.entry n (z:=z) (η:=id) analyticAt_id h.1
    (δ:=fun _ => θ) analyticAt_const (u:=fun _ => u) analyticAt_const

theorem expression {κ : Type} (q : FcExpr κ)
    {x : ℂ → Shifts (2*n) → (ℂ → ℂ) → κ → ℂ}
    (h : ∀ j, Expressed P (fun z θ τ => x z θ τ j)) :
    Expressed P (fun z θ τ => q.eval (x z θ τ)) := by
  induction q with
  | const c => exact const _ _
  | var j => exact h j
  | add _ _ hp hq => exact hp.add hq
  | mul _ _ hp hq => exact hp.mul hq

theorem eval_input (k : ℕ) (b : ℂ) {x : ℂ → Shifts (2*n) → (ℂ → ℂ) → Fin k → ℂ}
    (h : ∀ j, Expressed P (fun z θ τ => x z θ τ j)) (hf : Expressed P f) :
    Expressed P (fun z θ τ => (input k b (x z θ τ)).eval (f z θ τ)) := by
  induction k with
  | zero =>
    simp only [input,eval_C]
    exact const _ _
  | succ k ih =>
    simp only [input,eval_add,eval_mul,eval_X,eval_C]
    exact (hf.mul (ih (x:=fun z θ τ j => x z θ τ j.succ) (fun i => h i.succ))).add (h 0)

theorem site_map (P : Formula n) (j : Var n 0) :
    Expressed P (fun z θ τ => mapCoeff n (cosh z) (scalarOutput P z θ τ) j) := by
  simp only [Universal.fixed_eval,fcValues,Universal.fixed,FcExpr.eval_subst]
  apply expression
  rintro (_|k)
  · exact scalar P cosh (fun _ => analyticAt_cosh)
  exact coord P k

theorem site_power (P : Formula n) (v : ℂ → ℂ) (hv : ∀ z, AnalyticAt ℂ v z) :
    Expressed P (fun z θ _ => sitePower θ (v z)) := by
  have e (θ : Shifts (2*n)) (y : ℂ) :
      sitePower θ y = (input (n+n) 1 (fcSiteCoordinates n θ ∘ finSumFinEquiv.symm)).eval (s y) := by
    let q : ℂ[X] := ∏ j, (X - C (Complex.sinh (θ j) ^ 2))
    have hm : q.Monic := monic_prod_X_sub_C _ _
    have hd : q.natDegree = n+n := by
      unfold q
      rw [natDegree_prod_of_monic]
      · simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          smul_eq_mul,mul_one,two_mul]
      exact fun i _ => monic_X_sub_C _
    have he : input (n+n) 1 (fcSiteCoordinates n θ ∘ finSumFinEquiv.symm) = q := by
      ext i
      rcases lt_trichotomy i (n+n) with h | rfl | h
      · let j : Fin (n+n) := ⟨i,h⟩
        change (input (n+n) 1 (fcSiteCoordinates n θ ∘ finSumFinEquiv.symm)).coeff j.val =
          q.coeff j.val
        rw [input_low,Function.comp_apply,fcSiteCoordinates,Equiv.apply_symm_apply]
      · rw [input_top]
        exact (hd ▸ hm.coeff_natDegree).symm
      rw [input_high _ _ _ i h,coeff_eq_zero_of_natDegree_lt (hd.trans_lt h)]
    simp only [he,q,eval_prod,eval_sub,eval_X,eval_C,sitePower,s]
  simp_rw [e]
  exact eval_input _ _ (fun j => site P (finSumFinEquiv.symm j))
    (scalar P _ (fun z => (analyticAt_sinh.comp (hv z)).pow 2))

theorem Q_eval (P : Formula n) (v : ℂ → ℂ) (hv : ∀ z, AnalyticAt ℂ v z) :
    Expressed P (fun z θ τ => (Q n (scalarOutput P z θ τ)).eval (s (v z))) :=
  eval_input _ _ (fun j => coord P (.inl j))
    (scalar P _ (fun z => (analyticAt_sinh.comp (hv z)).pow 2))

end Expressed

end XXZ.Step61.Site

end

/-! On a joint eigenvector of any nearby regular ordered chain,
the scalar values of the unscaled expressions solve both equations. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe

variable {n : ℕ} {P : Formula n} {z : ℂ} {θ : Shifts (2*n)} {τ : ℂ → ℂ}

def baxterResidual (P : Formula n) (u z : ℂ) (θ : Shifts (2*n)) (τ : ℂ → ℂ) :=
  τ u * normDen n z u * (Q n (scalarOutput P z θ τ)).eval (s (u+z/2)) -
    (numeratorA θ z u * (Q n (scalarOutput P z θ τ)).eval (s (u-z/2)) +
    numeratorD θ z u * (Q n (scalarOutput P z θ τ)).eval (s (u+3*z/2)))

theorem expressed_residual (P : Formula n) (u : ℂ) :
    Expressed P (baxterResidual P u) := by
  have hd := Expressed.scalar P (fun z => normDen n z u) (fun _ => by unfold normDen;fun_prop)
  have ha : Expressed P (fun z θ _ => numeratorA θ z u) :=
    (Expressed.scalar P (fun z => 2*sinh (u+z)*cosh u) (fun _ => by fun_prop)).mul
      (Expressed.site_power P (fun z => u+z) (fun _ => by fun_prop))
  have hb : Expressed P (fun z θ _ => numeratorD θ z u) :=
    (Expressed.scalar P (fun z => 2*sinh u*cosh (u+z)) (fun _ => by fun_prop)).mul
      (Expressed.site_power P (fun _ => u) (fun _ => analyticAt_const))
  have hp := Expressed.Q_eval P (fun z => u+z/2) (fun _ => by fun_prop)
  have hm := Expressed.Q_eval P (fun z => u-z/2) (fun _ => by fun_prop)
  have hq := Expressed.Q_eval P (fun z => u+3*z/2) (fun _ => by fun_prop)
  exact (((Expressed.spectrum P u).mul hd).mul hp).sub ((ha.mul hm).add (hb.mul hq))

theorem UnscaledRead.positive (hr : UnscaledRead P) {r : ℝ} (h : 0 < r)
    {x : Values n 0} (he : JointCharacter n r θ τ) (hx : ScalarEquation n r θ x τ) :
    scalarOutput P r θ τ = x := by
  have hs : sinh (r:ℂ) ≠ 0 := by
    rw [← ofReal_sinh,ofReal_ne_zero]
    exact (Real.sinh_pos_iff.mpr h).ne'
  refine hr _ hs ?_ _ x τ he hx
  intro j
  have hp : pivot j r = (fcTPivot (Real.exp r) j : ℂ) := by simp [pivot,fcTPivot]
  rw [hp]
  exact ofReal_ne_zero.mpr (fcTPivot_ne (Real.one_lt_exp_iff.mpr h) j)

theorem UnscaledRead.solution (hr : UnscaledRead P) (he : Eligible P z θ)
    (hj : JointCharacter n z θ τ) : ScalarEquation n z θ (scalarOutput P z θ τ) τ := by
  constructor
  · funext j
    refine sub_eq_zero.mp (((Expressed.site_map P j).sub (Expressed.site P j)).zero ?_ he hj)
    intro r h φ σ x hσ hx
    change mapCoeff n (cosh r) (scalarOutput P r φ σ) j - fcSiteCoordinates n φ j = 0
    rw [hr.positive h hσ hx,hx.1,sub_self]
  intro u
  refine sub_eq_zero.mp ((expressed_residual P u).zero ?_ he hj)
  intro r h φ σ x hσ hx
  rw [baxterResidual,hr.positive h hσ hx,hx.2,sub_self]

theorem UnscaledRead.near (hr : UnscaledRead P) (θ : Shifts (2*n)) (α : ℂ) :
    ∀ᶠ z in 𝓝[≠] α, ∀ τ, JointCharacter n z θ τ → ScalarEquation n z θ (scalarOutput P z θ τ) τ := by
  filter_upwards [eligible_event P θ α] with z hz _ hj
  exact hr.solution hz hj

end XXZ.Step61.Site

end
