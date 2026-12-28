import XXZ.BetheReflectionEquation

/-! Matrix entries in the auxiliary spin basis and commutation after taking the trace. -/

noncomputable section
open Complex Filter
open scoped Topology
namespace XXZ.Bethe

variable {I : Type*} [DecidableEq I]

private def localRLinear (i j : I) (η u : ℂ) : Module.End ℂ (SpinAmplitudes I) where
  toFun := localR i j η u
  map_add' w z := by
    funext x
    by_cases h : x i=x j <;> simp [localR,swapSpin,h,mul_add]
    ring
  map_smul' c w := by
    funext x
    by_cases h : x i=x j <;> simp [localR,swapSpin,h] <;> ring

private def rowLinear (a : I) (η : ℂ) (δ : I → ℂ) (u : ℂ) :
    List I → Module.End ℂ (SpinAmplitudes I)
  | [] => 1
  | c::cs => localRLinear a c η (u-δ c) * rowLinear a η δ u cs * localRLinear a c η (u+δ c)

private theorem rowLinear_apply (a : I) (η : ℂ) (δ : I → ℂ) (u : ℂ)
    (cs : List I) (w : SpinAmplitudes I) :
    rowLinear a η δ u cs w = inhomogeneousSpinRow a η δ cs u w := by
  induction cs generalizing w with
  | nil => rfl
  | cons c cs ih =>
    change localR a c η (u-δ c) (rowLinear a η δ u cs _) = _
    rw [ih]; rfl

/-- A physical double-row entry with specified incoming and outgoing auxiliary spin. -/
def rowEntry (η : ℂ) (δ : I → ℂ) (cs : List I) (u : ℂ) (outward inward : Bool) :
    Module.End ℂ (SpinAmplitudes I) where
  toFun w x := rowLinear none η (Option.elim' 0 δ) u (cs.map some)
    (auxKet inward w) (addAux outward x)
  map_add' w z := by
    have h : auxKet inward (w+z) = auxKet inward w + auxKet inward z := by
      funext x; by_cases e : x none=inward <;> simp [auxKet,e]
    simp only [h,map_add]; rfl
  map_smul' c w := by
    have h : auxKet inward (c • w) = c • auxKet inward w := by
      funext x; by_cases e : x none=inward <;> simp [auxKet,e]
    simp only [h,map_smul]; rfl

theorem rowEntry_apply (η : ℂ) (δ : I → ℂ) (cs : List I) (u : ℂ) (s t : Bool)
    (w : SpinAmplitudes I) (x : I → Bool) :
    rowEntry η δ cs u s t w x =
    inhomogeneousSpinRow none η (Option.elim' 0 δ) (cs.map some) u (auxKet t w) (addAux s x) := by
  exact congrFun (rowLinear_apply _ _ _ _ _ _) _

abbrev twoAux (I : Type*) := Bool ⊕ I

def physicalSlice (s t : Bool) (w : SpinAmplitudes (twoAux I)) : SpinAmplitudes I :=
  fun x => w (Sum.elim (fun i => if i then t else s) x)

private def insertAux (i t : Bool) (y : Option I → Bool) : twoAux I → Bool :=
  Sum.elim (fun j => if j=i then y none else t) (fun j => y (some j))

private def spliceAux (i t : Bool) (w : SpinAmplitudes (twoAux I)) : SpinAmplitudes (Option I) :=
  fun y => w (insertAux i t y)

private theorem insert_swap (i t : Bool) (y : Option I → Bool) (j : I) :
    insertAux i t y ∘ Equiv.swap (Sum.inl i) (.inr j) =
      insertAux i t (y ∘ Equiv.swap none (some j)) := by
  funext k
  cases k with
  | inl b => by_cases h : b=i <;> simp [insertAux,Equiv.swap_apply_def,h]
  | inr k => by_cases h : k=j <;> simp [insertAux,Equiv.swap_apply_def,h]

private theorem splice_localR (i t : Bool) (j : I) (η u : ℂ) (w : SpinAmplitudes (twoAux I)) :
    spliceAux i t (localR (Sum.inl i) (.inr j) η u w) =
      localR none (some j) η u (spliceAux i t w) := by
  funext y
  simp only [spliceAux,localR,swapSpin,insert_swap]
  simp [insertAux]

private theorem splice_row (i t : Bool) (cs : List I) (η u : ℂ) (δ : I → ℂ)
    (w : SpinAmplitudes (twoAux I)) :
    spliceAux i t (doubleRowOp (.inl i) η (Sum.elim 0 δ) (cs.map Sum.inr) u w) =
      rowLinear none η (Option.elim' 0 δ) u (cs.map some) (spliceAux i t w) := by
  rw [rowLinear_apply]
  induction cs generalizing w with
  | nil => rfl
  | cons j js ih =>
    change spliceAux i t (localR (Sum.inl i) (.inr j) η (u-δ j)
      (doubleRowOp (.inl i) η (Sum.elim 0 δ) (js.map Sum.inr) u
        (localR (Sum.inl i) (.inr j) η (u+δ j) w))) = _
    rw [splice_localR,ih,splice_localR]
    rfl

omit [DecidableEq I] in
private theorem insert_bits (i t : Bool) (y : Option I → Bool) :
    insertAux i t y = Sum.elim
      (fun j => if j then (if i then y none else t) else (if i then t else y none)) (y ∘ some) := by
  funext z
  cases z with
  | inl j => cases i <;> cases j <;> rfl
  | inr k => rfl

omit [DecidableEq I] in
private theorem splice_expand (i t : Bool) (w : SpinAmplitudes (twoAux I)) :
    spliceAux i t w =
      auxKet false (if i then physicalSlice t false w else physicalSlice false t w) +
      auxKet true (if i then physicalSlice t true w else physicalSlice true t w) := by
  funext y
  simp only [spliceAux,insert_bits,Pi.add_apply,auxKet]
  cases i <;> cases y none <;> simp [physicalSlice]

/-- Tensor-leg expansions use the same entries as the one-auxiliary-spin transfer matrix. -/
theorem physicalSlice_row (i s t : Bool) (cs : List I) (η u : ℂ) (δ : I → ℂ)
    (w : SpinAmplitudes (twoAux I)) :
    physicalSlice s t (doubleRowOp (.inl i) η (Sum.elim 0 δ) (cs.map Sum.inr) u w) =
    if i then rowEntry η δ cs u t false (physicalSlice s false w) +
      rowEntry η δ cs u t true (physicalSlice s true w)
    else rowEntry η δ cs u s false (physicalSlice false t w) +
      rowEntry η δ cs u s true (physicalSlice true t w) := by
  funext x
  have h := congrFun (splice_row i (if i then s else t) cs η u δ w) (addAux (if i then t else s) x)
  rw [splice_expand i (if i then s else t) w,map_add] at h
  cases i <;> simpa only [spliceAux,insert_bits,addAux,physicalSlice,rowEntry,
    LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Bool.false_eq_true,ite_false,ite_true,
    Function.comp_def] using h

theorem physicalSlice_R (s t : Bool) (η u : ℂ) (w : SpinAmplitudes (twoAux I)) :
    physicalSlice s t (spinR (.inl false) (.inl true) η u w) =
      if s=t then (sinh (u+η)/sinh η) • physicalSlice s t w else
      (sinh u/sinh η) • physicalSlice s t w + physicalSlice t s w := by
  funext x
  have swap : (Sum.elim (fun i => if i then t else s) x : twoAux I → Bool) ∘
      Equiv.swap (.inl false) (.inl true) = Sum.elim (fun i => if i then s else t) x := by
    funext j
    cases j with
    | inl j => cases j <;> simp
    | inr j => simp [Equiv.swap_apply_def]
  by_cases h : s=t <;> simp [physicalSlice,spinR,localR,swapSpin,h,swap]

def twoKet (a b : Bool) (v : SpinAmplitudes I) : SpinAmplitudes (twoAux I) :=
  fun z => if z (.inl false)=a ∧ z (.inl true)=b then v (z ∘ Sum.inr) else 0

omit [DecidableEq I] in
theorem slice_twoKet (a b s t : Bool) (w : SpinAmplitudes I) :
    physicalSlice s t (twoKet a b w) = if s=a ∧ t=b then w else 0 := by
  funext x
  by_cases h : s=a ∧ t=b <;> simp [physicalSlice,twoKet,h,Function.comp_def]

private theorem row_continuous (a : I) (η : ℂ) (δ : I → ℂ) (cs : List I) {u : ℂ → ℂ}
    {p : ℂ} (hu : ContinuousAt u p) (w : ℂ → SpinAmplitudes I)
    (hw : ∀ x, ContinuousAt (fun z => w z x) p) (x : I → Bool) :
    ContinuousAt (fun z => inhomogeneousSpinRow a η δ cs (u z) (w z) x) p := by
  have loc (i : I) (g : ℂ → ℂ) (hg : ContinuousAt g p) (f : ℂ → SpinAmplitudes I)
      (hf : ∀ y, ContinuousAt (fun z => f z y) p) (y : I → Bool) :
      ContinuousAt (fun z => localR a i η (g z) (f z) y) p := by
    by_cases h : y a=y i
    · simp only [localR,h,ite_true]
      exact (((continuous_sinh.continuousAt.comp (hg.add (continuousAt_const : ContinuousAt (fun _ : ℂ => η) p))).div_const (sinh η)).mul (hf y))
    · simp only [localR,h,ite_false,swapSpin]
      exact (((continuous_sinh.continuousAt.comp hg).div_const (sinh η)).mul (hf y)).add (hf (y ∘ Equiv.swap a i))
  induction cs generalizing w x with
  | nil => exact hw x
  | cons i cs ih =>
    apply loc i _ (hu.sub continuousAt_const)
    intro y
    exact ih _ (loc i _ (hu.add continuousAt_const) w hw) y

theorem rowEntry_continuousAt (η : ℂ) (δ : I → ℂ) (cs : List I) (i j : Bool)
    {g : ℂ → ℂ} {p : ℂ} (hg : ContinuousAt g p) (w : ℂ → SpinAmplitudes I)
    (hw : ∀ x, ContinuousAt (fun z => w z x) p) (x : I → Bool) :
    ContinuousAt (fun z => rowEntry η δ cs (g z) i j (w z) x) p := by
  simp only [rowEntry_apply]
  apply row_continuous _ _ _ _ hg
  intro y
  by_cases h : y none = j <;> simp [auxKet,h,hw,continuousAt_const]

theorem sinh_add_eventually_ne (u c : ℂ) :
    ∀ᶠ z in 𝓝[≠] u, sinh (z+c) ≠ 0 := by
  have h := ((hasDerivAt_id u).add_const c).csinh
  by_cases nz : sinh (u+c)=0
  · have hc : cosh (u+c)≠0 := by
      intro hh
      simpa only [hh,nz,zero_pow (by decide : 2≠0),sub_zero,zero_ne_one] using cosh_sq_sub_sinh_sq (u+c)
    exact h.eventually_ne (by simpa using hc)
  · exact nhdsWithin_le_nhds (h.continuousAt.eventually_ne nz)

/-- Transfer operator on spin configurations, before restriction to fixed magnetization. -/
def rowTrace (η : ℂ) (δ : I → ℂ) (cs : List I) (u : ℂ) : Module.End ℂ (SpinAmplitudes I) :=
  rowEntry η δ cs u false false + rowEntry η δ cs u true true

theorem rowTrace_apply (η : ℂ) (δ : I → ℂ) (cs : List I) (u : ℂ) (w : SpinAmplitudes I)
    (x : I → Bool) :
    rowTrace η δ cs u w x = partialTrace
      (inhomogeneousSpinRow none η (Option.elim' 0 δ) (cs.map some) u) w x := by
  simp [rowTrace,partialTrace,rowEntry_apply]

set_option maxHeartbeats 1000000 in
private theorem trace_commute_regular (η : ℂ) (hη : sinh η≠0) (δ : I → ℂ) (cs : List I)
    (ds : cs.Nodup) (u v : ℂ) (hm : sinh (u-v+η)≠0) (hp : sinh (u+v)≠0)
    (hl : sinh (u-v-η)≠0) (hr : sinh (u+v+2*η)≠0) :
    Commute (rowTrace η δ cs u) (rowTrace η δ cs v) := by
  have re := physical_reflection_equation (I:=twoAux I) (a:=.inl false) (b:=.inl true)
    (by simp) hη (Sum.elim 0 δ) (cs.map Sum.inr) (ds.map Sum.inr_injective) (by simp) (by simp) u v
  change _ * _ = _ * _
  apply LinearMap.ext
  intro w
  funext x
  let a := sinh (u-v+η)/sinh η
  let p := sinh (u-v)/sinh η
  let b := sinh (u+v+η)/sinh η
  let q := sinh (u+v)/sinh η
  let U := rowEntry η δ cs u
  let V := rowEntry η δ cs v
  let X := U false false (V true true w) x - V true true (U false false w) x +
    U true true (V false false w) x - V false false (U true true w) x
  let Z := U false false (V false false w) x - V false false (U false false w) x +
    U true true (V true true w) x - V true true (U true true w) x
  let W := U false true (V true false w) x - V false true (U true false w) x +
    U true false (V false true w) x - V true false (U false true w) x
  have opapply (g f : Function.End (SpinAmplitudes (twoAux I))) (z : SpinAmplitudes (twoAux I)) :
      (g*f) z = g (f z) := rfl
  let comp (i j k l : Bool) := congrFun (congrArg (physicalSlice i j) (congrFun re (twoKet k l w))) x
  have h00 := comp false false false false
  have h11 := comp false true false true
  have h22 := comp true false true false
  have h33 := comp true true true true
  have h12 := comp false true true false
  have h21 := comp true false false true
  simp only [opapply,physicalSlice_row,physicalSlice_R,slice_twoKet,Bool.false_eq_true,Bool.true_eq_false,
    ite_false,ite_true,and_false,and_true,map_zero,map_smul,map_add,
    add_zero,zero_add,smul_zero,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at h00 h11 h22 h33 h12 h21
  have eq1 : a*(b*Z+W)=0 := by dsimp only [a,b,Z,W,U,V]; linear_combination h00+h33
  have eq2 : Z+p*q*X+b*W=0 := by dsimp only [p,q,b,Z,W,X,U,V]; linear_combination h11+h22
  have eq3 : p*Z+q*X+p*b*W=0 := by dsimp only [p,q,b,Z,W,X,U,V]; linear_combination h12+h21
  have e1 := (mul_eq_zero.mp eq1).resolve_left (div_ne_zero hm hη)
  have nz (t : ℂ) (h₁ : sinh (t+η)≠0) (h₂ : sinh (t-η)≠0) : 1-(sinh t/sinh η)^2≠0 := by
    intro he
    apply mul_ne_zero h₁ h₂
    rw [←BetheFusion.weight_identity]
    field_simp [hη] at he
    linear_combination -he
  have nzp : 1-p^2≠0 := nz (u-v) hm hl
  have nzb : 1-b^2≠0 := nz (u+v+η)
    (by simpa only [show u+v+η+η=u+v+2*η by ring] using hr)
    (by simpa only [add_sub_cancel_right] using hp)
  have e4 : (1-p^2)*(Z+b*W)=0 := by linear_combination eq2 - p*eq3
  have e5 := (mul_eq_zero.mp e4).resolve_left nzp
  have e6 : (1-b^2)*Z=0 := by linear_combination e5-b*e1
  have z0 := (mul_eq_zero.mp e6).resolve_left nzb
  have w0 : W=0 := by linear_combination e1-b*z0
  have qx : q*X=0 := by linear_combination eq3-p*z0-p*b*w0
  have x0 := (mul_eq_zero.mp qx).resolve_left (div_ne_zero hp hη)
  change rowTrace η δ cs u (rowTrace η δ cs v w) x = rowTrace η δ cs v (rowTrace η δ cs u w) x
  simp only [rowTrace,LinearMap.add_apply,map_add,Pi.add_apply]
  dsimp only [X,U,V] at x0
  dsimp only [Z,U,V] at z0
  linear_combination x0+z0

private theorem trace_continuous (η : ℂ) (δ : I → ℂ) (cs : List I)
    (g : ℂ → ℂ) {p : ℂ} (hg : ContinuousAt g p) (w : ℂ → SpinAmplitudes I)
    (hw : ∀ x, ContinuousAt (fun z => w z x) p) (x : I → Bool) :
    ContinuousAt (fun z => rowTrace η δ cs (g z) (w z) x) p :=
  (rowEntry_continuousAt η δ cs false false hg w hw x).add
    (rowEntry_continuousAt η δ cs true true hg w hw x)

/-- Commutation of the inhomogeneous transfer matrices holds for all spectral
parameters even when a six-vertex weight is zero. -/
theorem physical_transfer_commute (η : ℂ) (hη : sinh η≠0) (δ : I → ℂ) (cs : List I)
    (ds : cs.Nodup) (u v : ℂ) : Commute (rowTrace η δ cs u) (rowTrace η δ cs v) := by
  change _ * _ = _ * _
  apply LinearMap.ext
  intro w
  funext x
  let T := rowTrace η δ cs
  have lc : ContinuousAt (fun z => T z (T v w) x) u :=
    trace_continuous η δ cs id continuousAt_id (fun _ => T v w) (fun _ => continuousAt_const) x
  have rc : ContinuousAt (fun z => T v (T z w) x) u :=
    trace_continuous η δ cs (fun _ => v) continuousAt_const (fun z => T z w)
      (trace_continuous η δ cs id continuousAt_id (fun _ => w) (fun _ => continuousAt_const)) x
  have eq : (fun z => T z (T v w) x) =ᶠ[𝓝[≠] u] (fun z => T v (T z w) x) := by
    filter_upwards [sinh_add_eventually_ne u (-v+η),sinh_add_eventually_ne u v,
      sinh_add_eventually_ne u (-v-η),sinh_add_eventually_ne u (v+2*η)] with z hm hp hl hr
    have hc := trace_commute_regular η hη δ cs ds z v (by simpa [sub_eq_add_neg,add_assoc] using hm)
      hp (by simpa [sub_eq_add_neg,add_assoc] using hl) (by simpa only [add_assoc] using hr)
    exact congrFun (DFunLike.congr_fun hc.eq w) x
  exact tendsto_nhds_unique (lc.tendsto.mono_left nhdsWithin_le_nhds)
    ((rc.tendsto.mono_left nhdsWithin_le_nhds).congr' eq.symm)

end XXZ.Bethe
