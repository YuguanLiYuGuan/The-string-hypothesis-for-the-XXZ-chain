import XXZ.PhaseFourSiteXXXDense
import XXZ.PhaseThreeNearby
import XXZ.PhaseThreeFreeSeparation

/-! Normalize the spare coordinate in the system of (5). Every
actual coefficient is recovered by the same polynomial expression
for all solutions with fixed n and m. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Site.XXX
open Step37 Auxiliary Step65.Det.Isotropic.Rational

variable {n m l : ℕ}

structure Sample (n m : ℕ) where
  c : ℂ[X]
  τ : ℂ[X]
  x : Point n m
  range : m ≤ n
  monic : c.IsMonicOfDegree (2*n)
  site : full 0 K x = X*c
  equation : Baxter n c (first x) τ

theorem first_monic (x : Point n m) : (first x).IsMonicOfDegree m :=
  ⟨(Nearby.first_monic x).2,(Nearby.first_monic x).1⟩

def normalized (x : Point n m) : Point n m := Sum.elim
  (fun j => (first x).coeff j.val) (fun j => (second (diag K) x).coeff j.val)

theorem normalized_apply (x : Point n m) (j : Fin (2*n-m+1)) :
    normalized x (.inr j) = if j.val = m then 0 else x (.inr j) := by
  by_cases he : j.val = m <;> simp [normalized,second_coeff,Auxiliary.S,he,show j.val ≤ 2*n-m by omega]

theorem normalized_scalar (hm : m ≤ n) (x : Point n m) : scalar (normalized x) = 0 := by
  simp [scalar,Auxiliary.A,show m < 2*n-m+1 by omega,normalized_apply]

theorem normalized_first (x : Point n m) : first (normalized x) = first x := by
  ext i
  simp only [first_coeff,Auxiliary.P]
  split
  · simp [normalized,first_coeff,Auxiliary.P]
  split <;> simp

theorem normalized_second (x : Point n m) :
    second (diag K) (normalized x) = second (diag K) x := by
  ext i
  simp only [second_coeff,Auxiliary.S]
  split_ifs <;> simp_all [normalized_apply]

theorem normalized_full (x : Point n m) : full 0 K (normalized x) = full 0 K x := by
  ext i
  rw [coeff_full,coeff_full,normalized_first,normalized_second]

theorem Sample.reader (hn : 0 < n) (hm : m ≤ n) :
    ∃ P : Vars n m → FcExpr Symbol, ∀ a : Sample n m, ∀ j,
      (P j).eval (read a.c a.τ) = normalized a.x j := by
  have hf := Seen.small hn hm (fun a : Sample n m => a.monic)
    (fun a => first_monic a.x) (fun a => a.equation)
  have hs := Seen.companion (x:=fun a : Sample n m => a.x) (fun a => a.site) hf
  have h (j : Vars n m) : Seen (fun a : Sample n m => read a.c a.τ)
      (fun a => normalized a.x j) := by
    cases j with
    | inl i => exact hf i.val i.isLt.le
    | inr i => exact hs i.val i.isLt.le
  choose P hP using h
  exact ⟨P,fun a i => hP i a⟩

theorem Sample.weight (a : Sample n m) (hn : 0 < n) :
    a.τ.coeff (4*n-2) - 2*a.c.coeff (2*n-1) = XXX.weight (2*n) m := by
  rw [a.equation.second hn a.monic (first_monic a.x),β,add_sub_cancel_right]

theorem Sample.level {a : Sample n m} {b : Sample n l} (hn : 0 < n)
    (hc : a.c = b.c) (ht : a.τ = b.τ) : m = l := by
  by_contra hm
  apply weight_ne a.range b.range hm
  rw [←a.weight hn,←b.weight hn,hc,ht,sub_self]

theorem Sample.unique {a b : Sample n m} (hn : 0 < n)
    (hc : a.c = b.c) (ht : a.τ = b.τ) (hs : scalar a.x = scalar b.x) : a.x = b.x := by
  obtain ⟨P,hP⟩ := Sample.reader hn a.range
  have hu : normalized a.x = normalized b.x := by
    funext j
    rw [←hP a,←hP b,hc,ht]
  exact first_unique _ _ hs (by rw [a.site,b.site,hc])
    (by rw [←normalized_first a.x,hu,normalized_first])

end XXZ.Step61.Site.XXX

end

/-! All rational solutions at the general sites give different
joint characters. Their vectors therefore span the sector by
the interpolation argument used in FcHomogeneous. -/
noncomputable section
open Matrix Polynomial Finset
namespace XXZ.Step61.Site.XXX
open Step33 Step37 Step65 Auxiliary Step65.Det.Isotropic.Rational

variable {n m : ℕ} {θ : Fin (2*n) → ℂ}

abbrev Labels (n : ℕ) := Σ k : Fin (n+1), Fin (Angle.dimension n k.val)

theorem label_count (n : ℕ) : Fintype.card (Labels n) = Fintype.card (Word n) := by
  rw [sector_card,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (Angle.dimension n),Angle.prefix_dim le_rfl]

def labels (n : ℕ) := Fintype.equivOfCardEq (label_count n).symm

theorem Typical.samples (h : Typical n θ) (hl : Lifts n) (hm : m ≤ n) (hn : 0 < n) :
    ∃ A : Fin (Angle.dimension n m) → Sample n m,
      Function.Injective (fun i => (A i).τ) ∧
      ∀ i, (A i).c = sites θ ∧ Joint n θ (A i).τ := by
  obtain ⟨x,hx,he,hs⟩ := (h.1 m hm).enumerate (sites_monic θ) hm hl
  choose τ hτ hj using fun i => h.realize (he i).2.2
  let A := fun i => (⟨sites θ,τ i,x i,hm,sites_monic θ,(he i).1,hτ i⟩ : Sample n m)
  refine ⟨A,?_,fun i => ⟨rfl,hj i⟩⟩
  intro i j he'
  exact hx (Sample.unique (a:=A i) (b:=A j) hn rfl he' (hs i j))

theorem Typical.basis (h : Typical n θ) (hl : Lifts n) (hn : 0 < n) :
    ∃ (A : ∀ i : Labels n, Sample n i.1.val) (v : Word n → Word n → ℂ),
      (∀ i, (A i).c = sites θ) ∧ Submodule.span ℂ (Set.range v) = ⊤ ∧
      ∀ i b, transfer n θ (b-1/2) *ᵥ v i = (A (labels n i)).τ.eval b • v i := by
  choose B hB he using fun k : Fin (n+1) => h.samples hl (Nat.le_of_lt_succ k.isLt) hn
  let A := fun i : Labels n => B i.1 i.2
  have hc (i : Labels n) : (A i).c = sites θ := (he i.1 i.2).1
  have hi : Function.Injective (fun i : Labels n => (A i).τ) := by
    rintro ⟨j,i⟩ ⟨k,l⟩ e
    have eq : j = k := Fin.ext (Sample.level (a:=B j i) (b:=B k l) hn
      ((he j i).1.trans (he k l).1.symm) e)
    subst k
    exact congrArg (Sigma.mk j) (hB j e)
  choose v hv hτ using fun i => (he (labels n i).1 (labels n i).2).2
  refine ⟨A,v,hc,?_,hτ⟩
  apply fc_joint_basis (fun b => transfer n θ (b-1/2)) v
    (fun i b => (A (labels n i)).τ.eval b) hv _ hτ
  exact fun i j e => (labels n).injective (hi (Polynomial.funext (congrFun e)))

end XXZ.Step61.Site.XXX

end

noncomputable section
open Matrix Polynomial Finset Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step33 Step37 Bethe

variable {L M : ℕ} {I E : Type*} [DecidableEq I] [TopologicalSpace E]

theorem R_continuous (i j : I) {w : E → SpinAmplitudes I} {f : E → ℂ}
    (hf : Continuous f) (hw : ∀ x, Continuous (fun z => w z x)) (x : I → Bool) :
    Continuous (fun z => R i j (f z) (w z) x) := by
  by_cases h : x i = x j
  · simp only [R,ite_eq_left h]
    exact (hf.add continuous_const).mul (hw x)
  simp only [R,ite_eq_right h,swapSpin]
  exact (hf.mul (hw x)).add (hw _)

theorem row_continuous (i : I) (bs : List I) {θ : E → I → ℂ} {w : E → SpinAmplitudes I}
    (hθ : ∀ j, Continuous (fun z => θ z j)) (u : ℂ)
    (hw : ∀ x, Continuous (fun z => w z x)) (x : I → Bool) :
    Continuous (fun z => row i (θ z) bs u (w z) x) := by
  induction bs generalizing w x with
  | nil => exact hw x
  | cons j bs ih =>
    exact R_continuous i j (continuous_const.sub (hθ j))
      (fun y => ih (fun v => R_continuous i j (continuous_const.add (hθ j)) hw v) y) x

theorem transfer_continuous (M : ℕ) (u : ℂ) (s t : Sector L M) :
    Continuous (fun θ => transfer M θ u s t) := by
  have h (j : Option (Fin L)) : Continuous (fun θ : Fin L → ℂ => Option.elim' (0:ℂ) θ j) := by
    cases j with
    | none => exact continuous_const
    | some j => exact continuous_apply _
  let bs := (List.ofFn (id : Fin L → Fin L)).map some
  have term (b : Bool) := row_continuous none bs (θ:=fun θ => Option.elim' 0 θ) h u
    (w:=fun _ => auxKet b (basisAmplitude t)) (fun _ => continuous_const) (addAux b (sectorBits s))
  exact (term false).add (term true)

end XXZ.Step61.Site.XXX

end

/-! Extension of identities on rational eigenvalues to the
actual ordered matrix family. This is the identity theorem part
of step60_isotropic §3. -/
noncomputable section
open Matrix Polynomial Finset Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step33 Step37 Step65 Auxiliary Step65.Det.Isotropic.Rational

variable {n m : ℕ} {θ : Fin (2*n) → ℂ}

def inputs (n : ℕ) (θ : Fin (2*n) → ℂ) : Symbol → FcMat n := Sum.elim
  (fun i => (sites θ).coeff i • 1) (fun b => transfer n θ (b-1/2))

def matrix (p : FcExpr Symbol) (θ : Fin (2*n) → ℂ) := p.matrix (inputs n θ)

theorem along {d : ℂ → Fin (2*n) → ℂ} (hd : ∀ j, Poly 1 (fun t => d t j))
    (p : FcExpr Symbol) (t : ℂ) : AnalyticAt ℂ (fun z => matrix p (d z)) t := by
  induction p with
  | const _ => exact analyticAt_const
  | var i =>
    cases i with
    | inl i =>
      have ha : AnalyticAt ℂ d t := AnalyticAt.pi (f:=fun j z => d z j)
        (fun j => (hd j).analytic _)
      have hc : AnalyticAt ℂ (fun θ => (sites θ).coeff i) (d t) := by
        simpa only [one_mul] using analytic_coeff 1 (d t) i
      exact (hc.comp (f:=d) ha).smul (analyticAt_const (v:=(1:FcMat n)))
    | inr b => exact transfer_analytic n hd _ _
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem matrix_continuous (p : FcExpr Symbol) :
    Continuous (fun θ : Fin (2*n) → ℂ => matrix p θ) := by
  induction p with
  | const _ => exact continuous_const
  | var i =>
    cases i with
    | inl i =>
      have hc : Continuous (fun θ : Fin (2*n) → ℂ => (sites θ).coeff i) := by
        apply continuous_iff_continuousAt.mpr
        intro θ
        simpa only [one_mul] using (analytic_coeff 1 θ i).continuousAt
      exact hc.smul continuous_const
    | inr b =>
      apply continuous_matrix
      intro i j
      exact transfer_continuous n (b-1/2) i j
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem right {τ : ℂ[X]} {v : Word n → ℂ}
    (h : ∀ b, transfer n θ (b-1/2) *ᵥ v = τ.eval b • v) (p : FcExpr Symbol) :
    matrix p θ *ᵥ v = p.eval (read (sites θ) τ) • v := by
  apply (p.eigen (l:=0) (by intro;simp) ?_).2
  rintro (i|b)
  · change (_ • (1:FcMat n)) *ᵥ v = _
    rw [smul_mulVec,one_mulVec];rfl
  exact h b

theorem zero_near (hn : 0 < n) (hl : Lifts n) (p : FcExpr Symbol)
    (h : ∀ l, ∀ a : Sample n l, p.eval (read a.c a.τ) = 0) :
    ∀ᶠ θ : Fin (2*n) → ℂ in 𝓝 0, matrix p θ = 0 := by
  apply Filter.mem_of_superset (typical n)
  refine (isClosed_eq (matrix_continuous p) continuous_const).closure_subset_iff.mpr ?_
  intro θ hθ
  obtain ⟨A,v,hc,hs,he⟩ := Typical.basis hθ hl hn
  apply Step60.Fusion.zero_of_span _ v hs
  intro i
  rw [right (he i),←hc (labels n i),h,zero_smul]

end XXZ.Step61.Site.XXX

end

/-! The degree m is distinguished by the next spectral coefficient.
The Lagrange factors provide a projection on the whole group
at once, with no assumption on separation inside that group. -/
noncomputable section
open Matrix Polynomial Finset Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step33 Step37 Step65 Auxiliary Step65.Det.Isotropic.Rational

variable {n m : ℕ}

theorem Seen.prod {α ι : Type} {Y : α → Symbol → ℂ}
    (s : Finset ι) {F : ι → α → ℂ} (h : ∀ i ∈ s, Seen Y (F i)) :
    Seen Y (fun a => ∏ i ∈ s, F i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using Seen.const Y 1
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

def Selector (n m : ℕ) (E : FcExpr Symbol) :=
  ∀ j, ∀ a : Sample n j, E.eval (read a.c a.τ) = if j=m then 1 else 0

theorem selector (hn : 0 < n) (hm : m ≤ n) : ∃ E, Selector n m E := by
  let S := Σ j, Sample n j
  let c := fun a : S => a.2.c
  let e := fun a : S => a.2.τ
  let Y := fun a : S => read (c a) (e a)
  have hw : Seen Y (fun a => weight (2*n) a.1) := by
    have he := Seen.spectral c (τ:=e) (fun a => a.2.equation.bound) (4*n-2)
    have hh := he.sub ((Seen.const _ 2).mul (Seen.site c e (2*n-1)))
    simpa only [c,e,fun a : S => a.2.weight hn] using hh
  let W := fun j => weight (2*n) j
  have h : Seen Y (fun a => ∏ j ∈ (range (n+1)).erase m,
      (W a.1 - W j)/(W m - W j)) :=
    Seen.prod _ fun _ _ => (hw.sub (Seen.const _ _)).div _
  obtain ⟨E,hE⟩ := h
  refine ⟨E,fun j a => ?_⟩
  have he := hE ⟨j,a⟩
  refine he.trans ?_
  by_cases hj : j=m
  · subst j
    rw [ite_eq_left rfl]
    apply prod_eq_one
    intro i hi
    obtain ⟨h1,h2⟩ := mem_erase.mp hi
    exact div_self (weight_ne hm (Nat.le_of_lt_succ (mem_range.mp h2)) h1.symm)
  rw [ite_eq_right hj]
  exact prod_eq_zero (mem_erase.mpr ⟨hj,mem_range.mpr (Nat.lt_succ_of_le a.range)⟩)
    (by simp)

end XXZ.Step61.Site.XXX

end

/-! Matrix identities projected onto a single m. All expressions
are in the same ordered rational double row. -/
noncomputable section
open Matrix Polynomial Finset Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step33 Step37 Step65 Auxiliary Step65.Det.Isotropic.Rational

variable {n m : ℕ} {E : FcExpr Symbol} {P : Vars n m → FcExpr Symbol}

def scalarSystem (n m : ℕ) (x : Point n m) (j : Vars n m) :=
  MvPolynomial.eval x (system K j)

def output (c : ℂ[X]) (j : Vars n m) :=
  if eqIndex j = 0 then 0 else c.coeff (eqIndex j-1)

theorem target {x : Point n m} {c : ℂ[X]} (hm : m ≤ n) (hc : c.IsMonicOfDegree (2*n)) :
    scalarSystem n m x = output c ↔ scalar x = 0 ∧ full 0 K x = X*c := by
  rw [←target_iff hm 0 hc x,funext_iff]
  apply forall_congr'
  intro j
  rw [linear_coeff hm,output]
  by_cases hz : eqIndex j = 0
  · simp [scalarSystem,hz]
  rw [ite_eq_right hz,ite_eq_right hz,show eqIndex j = eqIndex j-1+1 by omega,coeff_X_mul,
    Nat.add_sub_cancel]
  rfl

theorem system_expression (n m : ℕ) :
    ∃ F : Vars n m → FcExpr (Vars n m), scalarSystem n m = fcValues F := by
  choose F hF using fun j : Vars n m => WeightedMap.expression_exists (system K j)
  exact ⟨F,funext fun x => funext fun j => hF j x⟩

def sensor (j : Vars n m) : FcExpr Symbol :=
  if eqIndex j = 0 then .const 0 else .var (.inl (eqIndex j-1))

theorem sensor_eval (j : Vars n m) (c τ : ℂ[X]) :
    (sensor j).eval (read c τ) = output c j := by
  unfold sensor output
  split <;> rfl

theorem sensor_matrix (j : Vars n m) (θ : Fin (2*n) → ℂ) :
    matrix (sensor j) θ = output (sites θ) j • (1:FcMat n) := by
  unfold sensor output
  split <;> rfl

def Reader (P : Vars n m → FcExpr Symbol) :=
  ∀ a : Sample n m, ∀ j, (P j).eval (read a.c a.τ) = normalized a.x j

def values (P : Vars n m → FcExpr Symbol) (θ : Fin (2*n) → ℂ) (j : Vars n m) :=
  matrix (P j) θ

theorem projected (hn : 0 < n) (hl : Lifts n) (hm : m ≤ n) (he : Selector n m E)
    (hp : Reader P) {F : Vars n m → FcExpr (Vars n m)} (hF : scalarSystem n m = fcValues F) :
    ∀ᶠ θ : Fin (2*n) → ℂ in 𝓝 0, ∀ j,
      matrix E θ * (F j).matrix (values P θ) = output (sites θ) j • matrix E θ := by
  rw [eventually_all]
  intro j
  let q := FcExpr.mul E (.add ((F j).subst P) (.mul (.const (-1)) (sensor j)))
  have hq (l : ℕ) (a : Sample n l) : q.eval (read a.c a.τ) = 0 := by
    simp only [q,FcExpr.eval,he l a,sensor_eval,neg_one_mul,←sub_eq_add_neg]
    by_cases h : l=m
    · subst l
      rw [ite_eq_left rfl,one_mul,sub_eq_zero,FcExpr.eval_subst,funext (hp a)]
      have hx := (target (x:=normalized a.x) hm a.monic).mpr
        ⟨normalized_scalar hm _,(normalized_full a.x).trans a.site⟩
      rw [hF] at hx
      exact congrFun hx _
    rw [ite_eq_right h,zero_mul]
  filter_upwards [zero_near hn hl q hq] with θ hθ
  change matrix E θ * (((F j).subst P).matrix (inputs n θ) +
    ((-1:ℂ) • (1:FcMat n)) * matrix (sensor j) θ) = 0 at hθ
  rw [matrix_subst,sensor_matrix,Matrix.smul_mul,one_mul,neg_smul,one_smul,
    ←sub_eq_add_neg,mul_sub,Matrix.mul_smul,mul_one,sub_eq_zero] at hθ
  exact hθ

end XXZ.Step61.Site.XXX

end

/-! Matrix differentiation after projection. Only the chosen
right and left vector at the centre enter the formula. The
derivative of E cancels because the unperturbed residual kills r. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step37

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {l r : ι → ℂ} {E G A B : ℂ → Matrix ι ι ℂ} {d : ℕ} {c : ℂ}

theorem derivative_entry (hd : 0 < d) (hE : ContinuousAt E 0)
    (hG : ContinuousAt G 0) (hg : G 0 = 1) (hB : ContinuousAt B 0)
    (hb : ∀ t, A t * G t - G t * A 0 = t^d • B t)
    (he : ∀ᶠ t in 𝓝 (0:ℂ), E t * A t = (t^d*c) • E t)
    (hlr : l ⬝ᵥ r = 1) (hl : l ᵥ* E 0 = l) (hr : E 0 *ᵥ r = r)
    {x : ℂ} (hx : A 0 *ᵥ r = x • r) : l ⬝ᵥ (B 0 *ᵥ r) = c := by
  have h0 : E 0 * A 0 = 0 := by rw [he.self_of_nhds];simp [zero_pow hd.ne']
  have hy : A 0 *ᵥ r = 0 := by
    have he' := congrArg (fun Z => Z *ᵥ r) h0
    simp only [←mulVec_mulVec,hx,mulVec_smul,hr,zero_mulVec] at he'
    exact hx.trans he'
  have hm : Continuous (fun M : Matrix ι ι ℂ => M *ᵥ r) := continuous_id.matrix_mulVec continuous_const
  have ht : ContinuousAt (fun t => (E t * B t) *ᵥ r) 0 :=
    hm.continuousAt.comp (hE.mul hB)
  have hu : ContinuousAt (fun t => c • ((E t * G t) *ᵥ r)) 0 :=
    (hm.continuousAt.comp (hE.mul hG)).const_smul c
  have he' := tendsto_nhds_unique_of_eventuallyEq
    (ht.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ)))
    (hu.tendsto.mono_left nhdsWithin_le_nhds) (by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
      apply smul_right_injective _ (pow_ne_zero d (show t ≠ 0 from hn))
      change t^d • ((E t * B t) *ᵥ r) = t^d • (c • ((E t * G t) *ᵥ r))
      rw [←smul_mulVec,←Matrix.mul_smul,←hb,mul_sub,sub_mulVec,
        ←mulVec_mulVec r (E t) (G t * A 0),←mulVec_mulVec r (G t) (A 0),hy,mulVec_zero,mulVec_zero,
        sub_zero,←Matrix.mul_assoc,ht,Matrix.smul_mul,smul_mulVec,mul_smul])
  rw [hg,mul_one,hr] at he'
  rw [←hl,←dotProduct_mulVec, mulVec_mulVec,he',dotProduct_smul,hlr,smul_eq_mul,mul_one]

end XXZ.Step61.Site.XXX

end

/-! The projected system has a solution of its linearization in
every true site coefficient. The dummy coordinate is handled
separately. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step37

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
  {A : ℂ → κ → Matrix ι ι ℂ} {E U : ℂ → Matrix ι ι ℂ}
  {d : ℕ} {ζ : ℂ} {x : κ → ℂ} {l r : ι → ℂ}

theorem derivative_system (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d)
    (ha : AnalyticAt ℂ U 0) (hu : U 0 = 1)
    (hA : ∀ j, AnalyticAt ℂ (fun t => A t j) 0)
    (hc : ∀ᶠ t : ℂ in 𝓝 0, ∀ i, A (ζ*t) i * U t = U t * A t i)
    (hE : ContinuousAt E 0) (hel : l ᵥ* E 0 = l) (her : E 0 *ᵥ r = r)
    (hlr : l ⬝ᵥ r = 1) (hl : ∀ j, l ᵥ* A 0 j = x j • l) (hr : ∀ j, A 0 j *ᵥ r = x j • r)
    (F : κ → FcExpr κ) (y : κ → ℂ)
    (he : ∀ᶠ t in 𝓝 (0:ℂ), ∀ j, E t * (F j).matrix (A t) = (t^d * y j) • E t) :
    ∃ v, fderiv ℂ (fcValues F) x v = y := by
  obtain ⟨G,H,hG,hg,hH,hf⟩ := Cyclic.frame hζ ha hu d hd le_rfl
  choose B hB using fun j => Cyclic.descend hd hζ ha hu hG hg hH hf (hA j)
    (hc.mono fun _ ht => ht j)
  choose D X hD hX heX hcX using fun j => (F j).coefficient hA hB hl hr
  have hF : HasStrictFDerivAt (fcValues F) (ContinuousLinearMap.pi D) x :=
    hasStrictFDerivAt_pi.mpr hD
  rw [hF.hasFDerivAt.fderiv]
  refine ⟨fun j => l ⬝ᵥ ((B j 0) *ᵥ r),?_⟩
  funext j
  rw [ContinuousLinearMap.pi_apply,←hcX]
  exact derivative_entry hd hE hG.continuousAt hg (hX j) (heX j)
    (he.mono fun _ ht => ht j) hlr hel her ((F j).eigen hl hr).2

omit [Fintype κ] in
theorem center_system (E : Matrix ι ι ℂ) (A : κ → Matrix ι ι ℂ)
    (hr : E *ᵥ r = r) (hn : r ≠ 0) (hA : ∀ j, A j *ᵥ r = x j • r)
    (F : κ → FcExpr κ) (he : ∀ j, E * (F j).matrix A = 0) :
    fcValues F x = 0 := by
  funext j
  have hy := congrArg (fun M => M *ᵥ r) (he j)
  simp only [←mulVec_mulVec,((F j).eigen (l:=0) (by intro;simp) hA).2,mulVec_smul,
    hr,zero_mulVec] at hy
  exact (smul_eq_zero.mp hy).resolve_right hn

end XXZ.Step61.Site.XXX

end

