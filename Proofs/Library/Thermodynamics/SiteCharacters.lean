import XXZ.PhaseFourSiteCompanion
import XXZ.FcFiniteFamily
import XXZ.FcCompareQ

/-! The scope of the scalar recovery theorem here is restricted
to actual joint characters of a transfer family. An arbitrary
entire scalar solution is not assumed to be a joint character. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe

variable {n m d : ℕ} {z : ℂ} {P : Formula n}
    {θ : Shifts (2*n)} {v : Word n → ℂ} {τ : ℂ → ℂ}

def JointCharacter (n : ℕ) (z : ℂ) (θ : Shifts (2*n)) (τ : ℂ → ℂ) : Prop :=
  ∃ v : Word n → ℂ, v ≠ 0 ∧ ∀ u,
    inhomogeneousSectorTransfer (2*n) n z θ u *ᵥ v = τ u • v

def RecoversJoint (m d : ℕ) (P : Formula n) : Prop :=
  ∀ᶠ z in 𝓝[≠] angle d m, ∀ θ x τ, JointCharacter n z θ τ →
    ScalarEquation n z θ x τ → ∀ j, (P j).eval (observed n z θ τ) = unscaled n (δ m z) x j

theorem RecoversJoint.test (hr : RecoversJoint m d P) (hm : 2 ≤ m) (hd : d.Coprime m)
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
    rw [recovered_action P (he i j),(h i).2.1 _ _ _ ⟨_,(D i).ne j,(D i).eigen j⟩ ((D i).solution j)]
  intro i j k hjk
  obtain ⟨u,hu,hn⟩ := pure_separate (ht i j) (ht i k) ((D i).distinct.ne hjk)
  exact ⟨u,_,_,hu,hn,he i j u,he i k u⟩



variable {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {t : Word n → ℂ → ℂ → ℂ}

theorem RecoversJoint.homogeneous (hr : RecoversJoint m d P)
    (h : Homogeneous n m d U H A B t) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∀ᶠ z in 𝓝[≠] angle d m, recovered P (z,0) = siteMatrix H A B z := by
  have he (i) : ∀ᶠ z in 𝓝[≠] angle d m, ∀ j,
      recovered P (z,0) j *ᵥ column H i z = data n (A i) (B i) z j • column H i z := by
    obtain ⟨w,hw,he⟩ := h.coordinates hm hd i
    filter_upwards [he,hw.site_eq (h.frame.line i),h.eigen.filter_mono nhdsWithin_le_nhds,
      (h.branch i).baxter.filter_mono nhdsWithin_le_nhds,
      (h.frame.line i).nonzero.filter_mono nhdsWithin_le_nhds,hr]
      with z hx hs hz hb hv hr' j
    have hs' : ScalarEquation n z 0 (w z) (t i z) := by
      refine ⟨(fcSiteCoordinates_iff n 0 _ _).mpr (by simpa using hs),?_⟩
      rw [hx.1] at hb
      exact hb
    have ht : ∀ u, inhomogeneousSectorTransfer (2*n) n z 0 u *ᵥ column H i z =
        t i z u • column H i z := hz i
    rw [recovered_action P ht,hr' _ _ _ ⟨_,hv,ht⟩ hs' j,unscaled_apply]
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

theorem Homogeneous.variation_of_joint (h : Homogeneous n m d U H A B t)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hr : RecoversJoint m d P) (hs : PhysicalPoints n m d) :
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

/-! Keep track of all exceptional parameters while interpolating.
Only zeros of sinh or of a comparison pivot may be singular. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe

variable {n : ℕ}

def RegularScalar (n : ℕ) (f : ℂ → ℂ) :=
  Meromorphic f ∧ ∀ z, sinh z ≠ 0 → (∀ j : Fin n, pivot j z ≠ 0) → AnalyticAt ℂ f z

abbrev RegularSymbol (n : ℕ) := {f : ℂ → ℂ // RegularScalar n f} ⊕ (Var n 0 ⊕ ℂ)

def asSymbol (n : ℕ) : RegularSymbol n → Symbol n :=
  Sum.elim (fun f => .inl ⟨f.val,f.property.1⟩) Sum.inr

def asExpr (q : FcExpr (RegularSymbol n)) : FcExpr (Symbol n) :=
  q.subst (fun i => .var (asSymbol n i))

def regularObserved (n : ℕ) (z : ℂ) (θ : Shifts (2*n)) (τ : ℂ → ℂ) : RegularSymbol n → ℂ :=
  observed n z θ τ ∘ asSymbol n

theorem asExpr_eval (q : FcExpr (RegularSymbol n))
    (z : ℂ) (θ : Shifts (2*n)) (τ : ℂ → ℂ) :
    (asExpr q).eval (observed n z θ τ) = q.eval (regularObserved n z θ τ) := by
  rw [asExpr,FcExpr.eval_subst]
  rfl

theorem scalar_pivot (j : Fin n) : RegularScalar n (fun z => (pivot j z)⁻¹) := by
  refine ⟨pivot_inv j,?_⟩
  intro z hs hp
  have ha : AnalyticAt ℂ exp z := by fun_prop
  have he := (ha.pow (n-j.val)).inv (pow_ne_zero _ (exp_ne_zero z))
  have hn : exp z - (exp z)⁻¹ ≠ 0 := by
    rw [←exp_neg,←two_sinh]
    exact mul_ne_zero two_ne_zero hs
  exact (((he.sub (ha.pow (n-j.val))).div (ha.sub (ha.inv (exp_ne_zero z))) hn).inv (hp j))

end XXZ.Step61.Site

end

noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe

variable {n m d : ℕ}

def KnownJoint (n : ℕ) (f : Values n 0 → ℂ) : Prop :=
  ∃ p : FcExpr (RegularSymbol n), ∀ z, sinh z ≠ 0 → (∀ j : Fin n, pivot j z ≠ 0) →
    ∀ θ x τ, JointCharacter n z θ τ → ScalarEquation n z θ x τ →
      p.eval (regularObserved n z θ τ) = f x

theorem KnownJoint.companion (h : ∀ j : Fin n, KnownJoint n (fun x => x (.inl j))) (j : Fin n) :
    KnownJoint n (fun x => x (.inr j)) := by
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    have ha (k : Var n 0) : KnownJoint n (fun x => above j x k) := by
      rcases k with k|k
      · exact h k
      by_cases hk : j < k
      · simpa only [above,Sum.elim_inr,ite_eq_left hk] using ih k hk
      simp only [above,Sum.elim_inr,ite_eq_right hk]
      exact ⟨.const 0,fun _ _ _ _ _ _ _ _ => rfl⟩
    choose g hg using ha
    let c : FcExpr (RegularSymbol n) := .var (.inl ⟨cosh,(fun _ => analyticAt_cosh.meromorphicAt),fun _ _ _ => analyticAt_cosh⟩)
    let r := (Universal.P n (.inr j)).subst (fun i => i.elim c g)
    let y : FcExpr (RegularSymbol n) := .var (.inr (.inl (.inr j)))
    refine ⟨.mul (.var (.inl ⟨_,scalar_pivot j⟩)) (.add y (.mul (.const (-1)) r)),?_⟩
    intro z hs hp θ x τ ht hx
    have hr : r.eval (regularObserved n z θ τ) = mapCoeff n (cosh z) (above j x) (.inr j) := by
      unfold r
      rw [Universal.fixed_eval]
      unfold fcValues Universal.fixed
      rw [FcExpr.eval_subst,FcExpr.eval_subst]
      apply congrArg (Universal.P n (.inr j)).eval
      funext i
      cases i with
      | none => rfl
      | some k => exact hg k z hs hp θ x τ ht hx
    change (pivot j z)⁻¹ * (fcSiteCoordinates n θ (.inr j) +
      (-1) * r.eval (regularObserved n z θ τ)) = _
    rw [hr,neg_one_mul,←sub_eq_add_neg]
    exact t_comparison j hs (hp j) hx.1

theorem KnownJoint.recovers (h : ∀ j : Fin n, KnownJoint n (fun x => x (.inl j)))
    (hm : 2 ≤ m) (hd : d.Coprime m) : ∃ P : Formula n, RecoversJoint m d P := by
  have ha (j : Var n 0) : KnownJoint n (fun x => x j) := by
    rcases j with j|j
    · exact h j
    exact KnownJoint.companion h j
  choose g hg using ha
  have hδ : Meromorphic (δ m) := by
    intro z
    exact (show AnalyticAt ℂ (fun t => sinh (m*t)) z by fun_prop).meromorphicAt.div
      (analyticAt_sinh.meromorphicAt)
  let c : FcExpr (Symbol n) := .var (.inl ⟨_,hδ⟩)
  refine ⟨Sum.elim (fun j => asExpr (g (.inl j))) (fun j => .mul c (asExpr (g (.inr j)))),?_⟩
  filter_upwards [Jac.delta_event hm hd,eventually_all.mpr
    (fun j : Fin n => pivot_event j (angle d m))] with z hs hp θ x τ ht hx j
  have he (k) := hg k z hs.1 (fun j => (hp j).2) θ x τ ht hx
  rw [unscaled_apply]
  rcases j with j|j
  · rw [Sum.elim_inl,Sum.elim_inl,one_mul,asExpr_eval,he]
  rw [Sum.elim_inr,Sum.elim_inr,FcExpr.eval,asExpr_eval,he]
  rfl

end XXZ.Step61.Site

end

/-! Finite span of the transfer evaluations while η and the
ordered sites both vary, following FcFiniteFamily. -/
noncomputable section
open Matrix Complex Polynomial Filter
open scoped Topology
namespace XXZ.Step61.Site.Ray
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe HasFiniteSpan

variable {α : Type*}

private theorem weight (η : α → ℂ) (d : α → ℂ) :
    HasFiniteSpan (fun (u : FcParameter) a => Complex.sinh (u.val + d a) / Complex.sinh (η a)) := by
  simp only [Complex.sinh_add, div_eq_mul_inv]
  exact ((separated (fun u : FcParameter => Complex.sinh u.val) (fun a => Complex.cosh (d a))).add
    (separated (fun u : FcParameter => Complex.cosh u.val) (fun a => Complex.sinh (d a)))).mul
      (fixed (fun a => (Complex.sinh (η a))⁻¹))

variable {I : Type*} [DecidableEq I]

private theorem localEntry (i j : I) (η : α → ℂ) (d : α → ℂ)
    (w : FcParameter → α → SpinAmplitudes I)
    (hw : ∀ x, HasFiniteSpan (fun u a => w u a x)) (x : I → Bool) :
    HasFiniteSpan (fun u a => localR i j (η a) (u.val + d a) (w u a) x) := by
  by_cases h : x i = x j
  · simp only [localR, ite_eq_left h, add_assoc]
    exact (weight η (fun a => d a + η a)).mul (hw x)
  · simp only [localR, ite_eq_right h, swapSpin]
    exact ((weight η d).mul (hw x)).add (hw (x ∘ Equiv.swap i j))

private theorem row (i : I) (η : α → ℂ) (δ : α → I → ℂ) (bs : List I)
    (w : FcParameter → α → SpinAmplitudes I)
    (hw : ∀ x, HasFiniteSpan (fun u a => w u a x)) (x : I → Bool) :
    HasFiniteSpan (fun u a => inhomogeneousSpinRow i (η a) (δ a) bs u.val (w u a) x) := by
  induction bs generalizing w x with
  | nil => exact hw x
  | cons j bs ih =>
    let z := fun (u : FcParameter) (a : α) => localR i j (η a) (u.val + δ a j) (w u a)
    have hz : ∀ x, HasFiniteSpan (fun u a => z u a x) :=
      localEntry i j η (fun a => δ a j) w hw
    simp only [inhomogeneousSpinRow, sub_eq_add_neg]
    exact localEntry i j η (fun a => -δ a j)
      (fun u a => inhomogeneousSpinRow i (η a) (δ a) bs u.val (z u a)) (ih z hz) x

theorem moving_entry {L M : ℕ} (η : α → ℂ) (δ : α → Fin L → ℂ) (s t : Sector L M) :
    HasFiniteSpan (fun (u : FcParameter) a =>
      inhomogeneousSectorTransfer L M (η a) (δ a) u.val s t) := by
  have h (b : Bool) := row none η (fun a => Option.elim' 0 (δ a))
    ((List.ofFn (id : Fin L → Fin L)).map some) (fun _ _ => auxKet b (basisAmplitude t))
    (fun _ => fixed _) (addAux b (sectorBits s))
  exact (h false).add (h true)


structure Point (n : ℕ) where
  z : ℂ
  θ : Shifts (2*n)
  x : Values n 0
  τ : ℂ → ℂ
  hs : sinh z ≠ 0
  hp : ∀ j : Fin n, pivot j z ≠ 0
  joint : JointCharacter n z θ τ
  eqn : ScalarEquation n z θ x τ

variable {n : ℕ}

def read (a : Point n) := regularObserved n a.z a.θ a.τ
abbrev Seen (n : ℕ) (f : FcParameter → Point n → ℂ) := Observed read f

theorem transfer (n : ℕ) : Seen n (fun u a => a.τ u.val) := by
  refine ⟨?_,fun u => ⟨.var (.inr (.inr u.val)),fun _ => rfl⟩⟩
  refine HasFiniteSpan.eigenvalue (α:=Point n)
    (fun u a => inhomogeneousSectorTransfer (2*n) n a.z a.θ u.val)
    (fun u a => a.τ u.val) (moving_entry Point.z Point.θ) ?_
  intro a
  obtain ⟨v,hv,he⟩ := a.joint
  exact ⟨v,hv,fun u => he u.val⟩

theorem scalar (n : ℕ) (f : FcParameter → ℂ) : Seen n (fun u _ => f u) :=
  Observed.scalar read _

theorem parameter (n : ℕ) (f : ℂ → ℂ) (ha : ∀ z, AnalyticAt ℂ f z) :
    Seen n (fun _ a => f a.z) :=
  Observed.coord read (.inl ⟨f,(fun z => (ha z).meromorphicAt),fun z _ _ => ha z⟩)

theorem power {f : FcParameter → Point n → ℂ} (hf : Seen n f) (k : ℕ) :
    Seen n (fun u a => f u a ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using scalar n (fun _ => 1)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem hyperbolic (n : ℕ) (f : FcParameter → ℂ) (g : ℂ → ℂ)
    (hg : ∀ z, AnalyticAt ℂ g z) :
    Seen n (fun u a => sinh (f u + g a.z)) ∧ Seen n (fun u a => cosh (f u + g a.z)) := by
  have ha := parameter n (fun z => sinh (g z)) (fun z => analyticAt_sinh.comp (hg z))
  have hb := parameter n (fun z => cosh (g z)) (fun z => analyticAt_cosh.comp (hg z))
  have hs := scalar n (fun u => sinh (f u))
  have hc := scalar n (fun u => cosh (f u))
  simp only [sinh_add,cosh_add]
  exact ⟨(hs.mul hb).add (hc.mul ha),(hc.mul hb).add (hs.mul ha)⟩

theorem shifted (n : ℕ) (g : ℂ → ℂ) (hg : ∀ z, AnalyticAt ℂ g z) :
    Seen n (fun u a => s (u.val + g a.z)) := by
  exact power (hyperbolic n (fun u => u.val) g hg).1 2

theorem input_eval {z : FcParameter → Point n → ℂ} (hz : Seen n z)
    (k : ℕ) (v : Point n → Fin k → ℂ) (b : ℂ)
    (h : ∀ i, Seen n (fun _ a => v a i)) :
    Seen n (fun u a => (input k b (v a)).eval (z u a)) := by
  induction k with
  | zero =>
    simp only [input,eval_C]
    exact scalar n _
  | succ k ih =>
    simp only [input,eval_add,eval_mul,eval_X,eval_C]
    exact (hz.mul (ih (fun a i => v a i.succ) (fun i => h i.succ))).add (h 0)

theorem site_eval {z : FcParameter → Point n → ℂ} (hz : Seen n z) :
    Seen n (fun u a => (site n (cosh a.z) a.x).eval (z u a)) := by
  simp only [site_reconstruct,show ∀ a : Point n,
    mapCoeff n (cosh a.z) a.x = fcSiteCoordinates n a.θ from fun a => a.eqn.1]
  apply input_eval hz
  intro i
  exact Observed.coord read (.inr (.inl (finSumFinEquiv.symm i)))

theorem high_eval (j : Fin n) (h : ∀ k : Fin n, j < k → KnownJoint n (fun x => x (.inl k)))
    {z : FcParameter → Point n → ℂ} (hz : Seen n z) :
    Seen n (fun u a => (high j a.x).eval (z u a)) := by
  apply input_eval hz
  intro k
  by_cases hk : j < k
  · simp only [ite_eq_left hk]
    obtain ⟨p,hp⟩ := h k hk
    exact ⟨HasFiniteSpan.fixed _,fun _ => ⟨p,fun a => hp _ a.hs a.hp _ _ _ a.joint a.eqn⟩⟩
  simp only [ite_eq_right hk]
  exact scalar n _

end XXZ.Step61.Site.Ray

end

/-! FcTransferLimit on the full complex domain. For use in
finite interpolation multiply the normalized remainder by
2 exp(-(2u+η)) sinh(2u+η), which tends to 1 on the real ray. -/
noncomputable section
open Matrix Complex Polynomial Filter
open scoped Topology
namespace XXZ.Step61.Site.Ray
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe

variable {n : ℕ}

def qPivot (j : Fin n) (z : ℂ) :=
  2 - exp z ^ (2*n-2*j.val) - (exp z ^ (2*n-2*j.val))⁻¹

theorem qPivot_ne (j : Fin n) {z : ℂ} (h : pivot j z ≠ 0) : qPivot j z ≠ 0 := by
  let k := exp z ^ (n-j.val)
  have hk : k ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  have hn : k⁻¹-k ≠ 0 := by
    intro he
    apply h
    change (k⁻¹-k) / _ = _
    rw [he,zero_div]
  have eq : qPivot j z = -(k⁻¹-k)^2 := by
    rw [qPivot,←Nat.mul_sub_left_distrib,Nat.mul_comm 2,pow_mul]
    change 2-k^2-(k^2)⁻¹ = _
    field_simp
    ring
  rw [eq]
  exact neg_ne_zero.mpr (pow_ne_zero _ hn)

theorem qPivot_inv (j : Fin n) : Meromorphic (fun z => (qPivot j z)⁻¹) := by
  have h : Meromorphic exp := fun z => (show AnalyticAt ℂ exp z by fun_prop).meromorphicAt
  have hp : Meromorphic (fun z => exp z ^ (2*n-2*j.val)) := h.pow
  exact (((Meromorphic.const 2).sub hp).sub hp.inv).inv

theorem scalar_qPivot (j : Fin n) : RegularScalar n (fun z => (qPivot j z)⁻¹) := by
  refine ⟨qPivot_inv j,?_⟩
  intro z _ hp
  have he : AnalyticAt ℂ (fun z => exp z ^ (2*n - 2*j.val)) z := by fun_prop
  exact ((analyticAt_const.sub he).sub (he.inv (pow_ne_zero _ (exp_ne_zero z)))).inv
    (qPivot_ne j (hp j))

private theorem pivot_eval {n : ℕ} {z : ℂ} (hz : z ≠ 0) (j : ℕ) (hj : j ≤ n) :
    z ^ (n+n) * (z⁻¹ ^ 2)^j = z ^ (2*n-2*j) ∧
    z⁻¹ ^ (n+n) * (z ^ 2)^j = (z ^ (2*n-2*j))⁻¹ := by
  rw [← pow_mul, ← pow_mul, ← two_mul, inv_pow, inv_pow,
    pow_sub₀ _ hz (Nat.mul_le_mul_left 2 hj), mul_inv, inv_inv]
  exact ⟨rfl,rfl⟩
theorem low_limit (n : ℕ) (x : Index n → ℂ) {η : ℂ} (hh : sinh η ≠ 0)
    (τ : ℝ → ℂ) (ht : ∀ᶠ u in atTop,
      τ u * betheDenominator n x η u = betheNumerator n x η u) (j : Fin n) :
    Tendsto (fun u => common n η u * rayScale η u ^ j.val *
      remainderValue n η x (τ u) (low n x j) u) atTop
      (𝓝 (qPivot j η * x (.inl j))) := by
  let v : Fin j.val → ℂ := fun i => x (.inl (i.castLT (i.isLt.trans j.isLt)))
  let a := x (.inl j)
  have hm := (a_scaled n x hh).mul (input_scaled η (shiftM η) j.val a v)
  have hp := (d_scaled n x hh).mul (input_scaled η (shiftP η) j.val a v)
  have h0 := (tau_scaled n x hh τ ht).mul (input_scaled η (shift0 η) j.val a v)
  obtain ⟨hm',hp'⟩ := pivot_eval (exp_ne_zero η) j.val j.isLt.le
  rw [← mul_assoc, hm'] at hm
  rw [← mul_assoc, hp'] at hp
  rw [one_pow, one_mul] at h0
  simp only [qPivot, sub_mul]
  apply ((h0.sub hm).sub hp).congr'
  filter_upwards with u
  unfold remainderValue FcWronskian.low
  dsimp [v,a]
  ring



theorem den_event (a : Point n) : ∀ᶠ u : ℝ in atTop, normDen n a.z u ≠ 0 := by
  filter_upwards [eventually_gt_atTop (|a.z.re|+1)] with u hu
  apply mul_ne_zero _ (pow_ne_zero _ a.hs)
  apply sinh_right
  simp only [two_mul,add_re,ofReal_re]
  linarith [neg_le_abs a.z.re,abs_nonneg a.z.re]

theorem recurrence (a : Point n) {u : ℝ} (hn : normDen n a.z u ≠ 0) :
    a.τ u * betheDenominator n a.x a.z u = betheNumerator n a.x a.z u := by
  have e (y : ℂ) : (site n (cosh a.z) a.x).eval (s y) = sitePower a.θ y := by
    simp only [(fcSiteCoordinates_iff n a.θ _ _).mp a.eqn.1,eval_prod,eval_sub,eval_X,eval_C,
      sitePower,s]
  rw [betheDenominator,betheNumerator,betheD_eq,betheA,e,e]
  change a.τ u * _ = numeratorA a.θ a.z u / normDen n a.z u * _ +
    numeratorD a.θ a.z u / normDen n a.z u * _
  apply mul_left_cancel₀ hn
  rw [mul_add,←mul_assoc,←mul_assoc (normDen _ _ _) (numeratorA _ _ _ / _),
    ←mul_assoc (normDen _ _ _) (numeratorD _ _ _ / _),
    mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hn,mul_comm (normDen _ _ _)]
  exact a.eqn.2 u

def raw (j : Fin n) (u : ℝ) (a : Point n) : ℂ :=
  a.τ u * normDen n a.z u * (high j a.x).eval (s (u+a.z/2)) -
    numeratorA a.θ a.z u * (high j a.x).eval (s (u-a.z/2)) -
    numeratorD a.θ a.z u * (high j a.x).eval (s (u+3*a.z/2))

theorem opposite (j : Fin n) (a : Point n) {u : ℝ} (hn : normDen n a.z u ≠ 0) :
    raw j u a =
      -(normDen n a.z u * remainderValue n a.z a.x (a.τ u) (low n a.x j) u) := by
  have e (y : ℂ) : (site n (cosh a.z) a.x).eval (s y) = sitePower a.θ y := by
    simp only [(fcSiteCoordinates_iff n a.θ _ _).mp a.eqn.1,eval_prod,eval_sub,eval_X,eval_C,
      sitePower,s]
  have he := a.eqn.2 u
  rw [split_Q j a.x,eval_add,eval_add,eval_add] at he
  rw [raw,remainderValue,betheD_eq,betheA,e,e]
  change _ = -(normDen n a.z u * (a.τ u * _ -
    numeratorA a.θ a.z u / normDen n a.z u * _ -
    numeratorD a.θ a.z u / normDen n a.z u * _))
  rw [mul_sub,mul_sub,←mul_assoc (normDen _ _ _) (numeratorA _ _ _ / _),
    ←mul_assoc (normDen _ _ _) (numeratorD _ _ _ / _),
    mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hn]
  linear_combination he

def normalize (z : ℂ) (u : ℝ) : ℂ := 2 * exp (-(2*(u:ℂ)+z))

theorem normalize_limit (z : ℂ) :
    Tendsto (fun u : ℝ => normalize z u * sinh (2*(u:ℂ)+z)) atTop (𝓝 1) := by
  have h := ((rayScale_zero z).div_const 4).pow 2
  rw [zero_div,zero_pow (by decide : 2 ≠ 0)] at h
  have h' := h.const_sub 1
  rw [sub_zero] at h'
  apply h'.congr'
  filter_upwards with u
  have he : rayScale z u / 4 = exp (-(2*(u:ℂ)+z)) := by
    rw [rayScale,two_mul,neg_add,neg_add,exp_add,exp_add]
    ring
  rw [he,normalize,mul_comm 2 (exp _),mul_assoc,two_sinh,exp_neg]
  have := exp_ne_zero (2*(u:ℂ)+z)
  field_simp

def test (j : Fin n) (u : ℝ) (a : Point n) : ℂ :=
  (-1) * normalize a.z u * rayScale a.z u ^ (n+n+j.val) * raw j u a

theorem test_limit (j : Fin n) (a : Point n) :
    Tendsto (fun u => test j u a) atTop (𝓝 (qPivot j a.z * a.x (.inl j))) := by
  have hh := low_limit n a.x a.hs (fun u => a.τ u)
    ((den_event a).mono fun _ hu => recurrence a hu) j
  have h := (normalize_limit a.z).mul hh
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [den_event a] with u hu
  rw [test,opposite j a hu,common,normDen,pow_add]
  ring

end XXZ.Step61.Site.Ray

end

/-! Uniform recovery of Q and T from physical scalar data.
The finite-span interpolation is FcCompareQ applied to the
entire numerators of the recurrence, with η varying too. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe

variable {n m d : ℕ}
namespace Ray

theorem sites (n : ℕ) (g : ℂ → ℂ) (hg : ∀ z, AnalyticAt ℂ g z) :
    Seen n (fun u a => sitePower a.θ (u.val + g a.z)) := by
  have h (a : Point n) (y : ℂ) : sitePower a.θ y = (site n (cosh a.z) a.x).eval (s y) := by
    simp only [(fcSiteCoordinates_iff n a.θ _ _).mp a.eqn.1,eval_prod,eval_sub,eval_X,eval_C,
      sitePower,s]
  simp_rw [h]
  exact site_eval (shifted n g hg)

theorem numerator (j : Fin n) (h : ∀ k : Fin n, j < k → KnownJoint n (fun x => x (.inl k))) :
    Seen n (fun u a => raw j u.val a) := by
  have hc := hyperbolic n (fun u => u.val) id (fun _ => analyticAt_id)
  have hd := (hyperbolic n (fun u => 2*(u.val:ℂ)) id (fun _ => analyticAt_id)).1
  have ha : Seen n (fun u a => numeratorA a.θ a.z u.val) :=
    (((scalar n (fun _ => 2)).mul hc.1).mul (scalar n (fun u => cosh u.val))).mul
      (sites n id (fun _ => analyticAt_id))
  have hx : Seen n (fun u a => sitePower a.θ u.val) := by
    simpa only [add_zero] using sites n (fun _ => 0) (fun _ => analyticAt_const)
  have hb : Seen n (fun u a => numeratorD a.θ a.z u.val) :=
    (((scalar n (fun _ => 2)).mul (scalar n (fun u => sinh u.val))).mul hc.2).mul hx
  have hh : Seen n (fun u a => normDen n a.z u.val) :=
    hd.mul (power (parameter n sinh (fun _ => analyticAt_sinh)) _)
  have hp := high_eval j h (shifted n (fun z => z/2) (fun _ => by fun_prop))
  have hm := high_eval j h (shifted n (fun z => -(z/2)) (fun _ => by fun_prop))
  have hq := high_eval j h (shifted n (fun z => 3*z/2) (fun _ => by fun_prop))
  unfold raw
  simpa only [sub_eq_add_neg] using ((((transfer n).mul hh).mul hp).sub (ha.mul hm)).sub (hb.mul hq)

theorem test_seen (j : Fin n) (h : ∀ k : Fin n, j < k → KnownJoint n (fun x => x (.inl k))) :
    Seen n (fun u a => test j u.val a) := by
  have hz := parameter n (fun z => exp (-z)) (fun _ => by fun_prop)
  have hs : Seen n (fun u a => rayScale a.z u.val) :=
    ((scalar n (fun _ => 4)).mul hz).mul (scalar n (fun u => exp (-(u.val:ℂ)) ^ 2))
  have hw : Seen n (fun u a => normalize a.z u.val) := by
    simp only [normalize,neg_add,exp_add]
    exact (scalar n (fun _ => 2)).mul
      ((scalar n (fun u => exp (-(2*(u.val:ℂ))))).mul hz)
  exact (((scalar n (fun _ => -1)).mul hw).mul (power hs _)).mul (numerator j h)

theorem q_known (j : Fin n) : KnownJoint n (fun x => x (.inl j)) := by
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    let u : ℝ → FcParameter := fun t => ⟨max t 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩
    have hu : ∀ᶠ t in atTop, (u t).val = t :=
      (eventually_ge_atTop (1:ℝ)).mono (fun _ he => max_eq_left he)
    have hs := test_seen j ih
    obtain ⟨p,hp⟩ := hs.extract u (fun a => qPivot j a.z * a.x (.inl j)) (fun a => by
      apply (test_limit j a).congr'
      filter_upwards [hu] with t ht
      rw [ht])
    refine ⟨.mul (.var (.inl ⟨_,scalar_qPivot j⟩)) p,?_⟩
    intro z hn hq θ x τ ht hx
    let a : Point n := ⟨z,θ,x,τ,hn,hq,ht,hx⟩
    change (qPivot j a.z)⁻¹ * p.eval (read a) = a.x (.inl j)
    rw [hp,inv_mul_cancel_left₀ (qPivot_ne j (hq j))]

end Ray

theorem recovers_joint (n : ℕ) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ P : Formula n, RecoversJoint m d P :=
  KnownJoint.recovers Ray.q_known hm hd

theorem Homogeneous.variation_of_points
    {U : Mat n} {H : ℂ → Sq n ℂ} {A B : Word n → ℂ → ℂ[X]} {t : Word n → ℂ → ℂ → ℂ}
    (h : Homogeneous n m d U H A B t) (hm : 2 ≤ m) (hd : d.Coprime m)
    (hs : PhysicalPoints n m d) : ∀ i, SiteVariation n m d (A i) (B i) := by
  obtain ⟨P,hP⟩ := recovers_joint n hm hd
  exact h.variation_of_joint hm hd hP hs

end XXZ.Step61.Site

end

