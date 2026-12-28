import Bridge.AxisPair

/-!
The column of `AxisPair` with pairs of arbitrary dimensions on the expanded sites, for every weight of the model.

A line with a spin m/2 is replaced by m lines with spin 1/2 at the shifts `expand`.  On vectors that are symmetric in each group
the column of `ColumnTrace` with an auxiliary spin 1/2 is the trace `rawF` of the product of the gates times a scalar
(`restrict_column`).  The operators `rawF` at different spectral parameters commute, also where the scalar vanishes
(`raw_commute`).  So a simple eigenvector of the transfer matrix (3.18) at y = 0 is an eigenvector of the column on the expanded
sites for every y (`col_line`), which is the input of the fusion relations of `ColumnTrace`; `eigenvalue` is the second line of
(3.20) before the scalar is evaluated.

`StringsIX.QtmClose.Expansion` proves this for the weight sinh.  Here the weight f enters only through f(0) = 0 and
f(v+a)f(v+b) - f(a)f(b) = f(v+a+b)f(v).
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.ExtraAxis
open StringsIX StringsIX.QtmClose
open Distinct.ColumnTrace
open XXZ.Bethe
open Step61.Site.Fusion (Aux)
open Step61.Site.Fusion.Spin (slot inc Space)
open StringsIX.QtmClose.Expansion
open AxisPair
open Function (update update_self update_of_ne update_idem)

local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

/-! ### Fusion of the auxiliary spin -/

section Symmetric
variable {f : ℂ → ℂ} (h0 : f 0 = 0) (hd : ∀ v a b, f (v+a) * f (v+b) - f a * f b = f (v+(a+b)) * f v)
variable {I : Type} [DecidableEq I] {M l : ℕ} {η v : ℂ}

/-- The gate of one more spin 1/2 for the weight f. -/
def freshF (f : ℂ → ℂ) (η v : ℂ) (i : I) (g : Space I) : Space I := fun b l x =>
  if x i = b then f (v+η) * g b l x else f v * g b l x + f η * g (x i) l (update x i b)

include hd in
theorem diagF (η v : ℂ) (hl : l ≤ M) :
    f (v+l*η) * f (v+(M+1:ℕ)*η) + f ((M-l:ℕ)*η) * f η = f (v+(l+1:ℕ)*η) * f (v+M*η) := by
  have hh := hd (v+l*η) (((M-l:ℕ):ℂ)*η) η
  rw [show v+l*η+((M-l:ℕ):ℂ)*η = v+M*η by rw [Nat.cast_sub hl]; ring,
    show v+l*η+(((M-l:ℕ):ℂ)*η+η) = v+((M+1:ℕ):ℂ)*η by rw [Nat.cast_sub hl]; push_cast; ring,
    show v+l*η+η = v+((l+1:ℕ):ℂ)*η by push_cast; ring] at hh
  linear_combination -hh

include hd in
theorem offF (η v : ℂ) (hl : l ≤ M) :
    f (v+(M-l:ℕ)*η) * f η + f (l*η) * f (v+(M+1:ℕ)*η) = f ((l+1:ℕ)*η) * f (v+M*η) := by
  have hh := hd (l*η) (v+((M-l:ℕ):ℂ)*η) η
  rw [show l*η+(v+((M-l:ℕ):ℂ)*η) = v+M*η by rw [Nat.cast_sub hl]; ring,
    show l*η+(v+((M-l:ℕ):ℂ)*η+η) = v+((M+1:ℕ):ℂ)*η by rw [Nat.cast_sub hl]; push_cast; ring,
    show l*η+η = ((l+1:ℕ):ℂ)*η by push_cast; ring] at hh
  linear_combination -hh

include h0 in
theorem local_up (η v : ℂ) (i : I) (g : Aux I) (hl : l ≤ M) {x : I → Bool} (hx : x i = false) :
    localAction f M η v i g l x = f (v+(M-l:ℕ)*η)*g l x + f (l*η) * g (l-1) (update x i true) := by
  cases l <;> simp [localAction,hx,h0]

include h0 in
theorem local_down (η v : ℂ) (i : I) (g : Aux I) (hl : l ≤ M) {x : I → Bool} (hx : x i = true) :
    localAction f M η v i g l x = f (v+l*η)*g l x + f ((M-l:ℕ)*η) * g (l+1) (update x i false) := by
  rcases hl.eq_or_lt with e|e
  · subst l
    simp [localAction,hx,h0]
  simp [localAction,hx,e]

theorem fresh_eq (η v : ℂ) (M : ℕ) (i : I) (g : Space I) (b : Bool) (l : ℕ) (x : I → Bool) :
    freshF f η (v+M*η) i g b l x = if x i = b then f (v+(M+1:ℕ)*η) * g b l x else
        f (v+M*η) * g b l x + f η * g (x i) l (update x i b) := by
  rw [freshF, show v+M*η+η = v+((M+1:ℕ):ℂ)*η by push_cast; ring]

include h0 hd in
/-- Fusion of one more spin 1/2 on symmetric coefficients, for every weight with the addition law. -/
theorem symmetric (η v : ℂ) (i : I) (g : Aux I) (b : Bool) (hl : l ≤ M) (x : I → Bool) :
    localAction f M η v i (freshF f η (v+M*η) i (inc g) b) l x =
      f (v+M*η) * inc (localAction f (M+1) η v i g) b l x := by
  have hu : M-l ≤ M := by omega
  have he : M-(M-l) = l := by omega
  have h1 := diagF hd η v hu
  have h2 := offF hd η v hu
  rw [he] at h1 h2
  cases b <;> cases hx : x i
  · rw [local_up h0 _ _ _ _ hl hx]
    change _ = _ * localAction f (M+1) η v i g l x
    rw [local_up h0 _ _ _ _ (by omega) hx]
    simp only [fresh_eq,inc,hx,update_self,update_idem,(Function.update_eq_self_iff (f:=x) (a:=i)).mpr hx.symm,
      Bool.true_eq_false,ite_true,ite_false,Bool.toNat_false,
      Bool.toNat_true,Nat.add_zero,show M+1-l=M-l+1 by omega]
    cases l with
    | zero => simp [h0]
    | succ l =>
      simp only [Nat.add_sub_cancel]
      linear_combination g (l+1) x * h1
  · rw [local_down h0 _ _ _ _ hl hx]
    change _ = _ * localAction f (M+1) η v i g l x
    rw [local_down h0 _ _ _ _ (by omega) hx]
    simp only [fresh_eq,inc,hx,update_self,Bool.true_eq_false,ite_true,ite_false,
      Bool.toNat_false,Bool.toNat_true,Nat.add_zero,show M+1-l=M-l+1 by omega]
    linear_combination g (l+1) (update x i false) * h2
  · rw [local_up h0 _ _ _ _ hl hx]
    change _ = _ * localAction f (M+1) η v i g (l+1) x
    rw [local_up h0 _ _ _ _ (by omega) hx]
    simp only [fresh_eq,inc,hx,update_self,Bool.false_eq_true,ite_true,ite_false,
      Bool.toNat_false,Bool.toNat_true,Nat.add_zero,Nat.add_sub_cancel,Nat.add_sub_add_right]
    cases l with
    | zero => simp [h0]
    | succ l =>
      simp only [Nat.add_sub_cancel]
      linear_combination g (l+1) (update x i true) * offF hd η v hl
  · rw [local_down h0 _ _ _ _ hl hx]
    change _ = _ * localAction f (M+1) η v i g (l+1) x
    rw [local_down h0 _ _ _ _ (by omega) hx]
    simp only [fresh_eq,inc,hx,update_self,update_idem,(Function.update_eq_self_iff (f:=x) (a:=i)).mpr hx.symm,
      Bool.false_eq_true,ite_true,ite_false,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,
      Nat.add_sub_add_right]
    linear_combination g (l+1) x * diagF hd η v hl

end Symmetric

/-! ### Restriction from the expanded sites -/

section Fuse
variable {f : ℂ → ℂ} {ι : Type} [DecidableEq ι] {l : List ι} {i : ι}
variable {x : ι → Bool} {e : Aux ι} {g : Aux Unit} {η u : ℂ} {v : ι → ℂ}

theorem fresh_site (f : ℂ → ℂ) (η v : ℂ) (i : ι) (e : Aux ι) (b : Bool) (y : ι → Bool) :
    localAction f 1 η v i e b.toNat y =
      if b = y i then f (v+η)*e b.toNat y else
        f v*e b.toNat y + f η*e (y i).toNat (update y i b) := by
  cases b <;> cases hx : y i <;> simp [localAction,hx]

theorem peel (f : ℂ → ℂ) (h : Expansion.Symmetric (l++[i]) x e g) (hi : i ∉ l) (η v : ℂ) :
    Expansion.Symmetric l x (localAction f 1 η v i e) (freshF f η v () (inc g) (x i)) := by
  intro y hy b
  have hy' : Outside (l++[i]) x y := fun j hj => hy j (by simp at hj; exact hj.1)
  have hu : Outside (l++[i]) x (update y i b) := by
    intro j hj
    simp at hj
    rw [update_of_ne hj.2,hy j hj.1]
  rw [fresh_site f,h y hy' b,h (update y i b) hu (y i),down_append,down_append,
    down_update hi,update_self,hy i hi,freshF,unit_update]
  rfl

theorem singleton (f : ℂ → ℂ) (h : Expansion.Symmetric [i] x e g) (η v : ℂ) (b : Bool) :
    localAction f 1 η v i e b.toNat x = localAction f 1 η v () g (down [i] x) (fun _ => b) := by
  have hh := peel f (l:=[]) h (by simp) η v x (fun _ _ => rfl) b
  rw [hh]
  cases b <;> cases hx : x i <;> simp [freshF,localAction,inc,hx,down,unit_update]

/-- The scalar of the fusion of m spins 1/2. -/
def scalarF (f : ℂ → ℂ) (η u : ℂ) (m : ℕ) : ℂ := ∏ k ∈ Finset.range (m-1), f (u+(k+1:ℕ)*η)

theorem scalarF_next (f : ℂ → ℂ) (η u : ℂ) {m : ℕ} (hm : 0 < m) :
    scalarF f η u (m+1) = scalarF f η u m * f (u+m*η) := by
  cases m with
  | zero => omega
  | succ k => simp only [scalarF,Nat.add_sub_cancel,Finset.prod_range_succ]

theorem ordered_append (f : ℂ → ℂ) (η : ℂ) (v : ι → ℂ) (l a : List ι) (e : Aux ι) :
    ordered f 1 η v (l++a) e = ordered f 1 η v l (ordered f 1 η v a e) := by
  simp only [ordered,List.foldr_append]

/-- A group of m sites with consecutive shifts acts on symmetric vectors as one gate of the spin m/2 times a scalar. -/
theorem fuse (h0 : f 0 = 0) (hd : ∀ v a b, f (v+a) * f (v+b) - f a * f b = f (v+(a+b)) * f v)
    (hn : l.Nodup) (hl : 0 < l.length) (hv : Spaced η u v l) (h : Expansion.Symmetric l x e g) (b : Bool) :
    ordered f 1 η v l e b.toNat x =
      scalarF f η u l.length * localAction f l.length η u () g (down l x) (fun _ => b) := by
  induction l using List.reverseRecOn generalizing g e with
  | nil => simp at hl
  | append_singleton l i ih =>
    have hi := hv l i [] rfl
    by_cases h1 : l = []
    · subst l
      simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero] at hi
      change localAction f 1 η (v i) i e b.toNat x =
        scalarF f η u 1 * localAction f 1 η u () g (down [i] x) (fun _ => b)
      rw [hi,singleton f h]
      simp [scalarF]
    obtain ⟨hn',_,hd'⟩ := List.nodup_append'.mp hn
    have hne : i ∉ l := fun he => hd' he (by simp)
    have hpos := List.length_pos_iff.mpr h1
    have he := ih hn' hpos hv.before (peel f h hne η (u+l.length*η))
    rw [ordered_append,show ordered f 1 η v [i] e = localAction f 1 η (v i) i e from rfl,
      hi,he,List.length_append,List.length_singleton,scalarF_next f η u hpos,down_append,
      symmetric h0 hd η u () g (x i) (down_le l x),mul_assoc]
    rfl

end Fuse

section Sites
variable {f : ℂ → ℂ} (h0 : f 0 = 0) (hd : ∀ v a b, f (v+a) * f (v+b) - f a * f b = f (v+(a+b)) * f v)
variable {J : Type} (m : J → ℕ) [DecidableEq J]

include h0 hd in
theorem restrict_site {e : Aux (Points m)} {g : Joint m} {d : ℂ} (h : Rep m e g d) {η u : ℂ} {v : Points m → ℂ} {j : J}
    (hm : 0 < m j) (hv : Spaced η u v (sites m j)) :
    Rep m (ordered f 1 η v (sites m j) e) (gateF f m η u j g) (scalarF f η u (m j) * d) := by
  intro b x
  rw [fuse h0 hd (sites_nodup m j) (by rwa [sites_length]) hv (symm_slice m h j x) b,sites_length]
  change _ * gateF f m η u j (d • g) b (coords m x) = _
  rw [gateF_smul,mul_assoc]
  rfl

/-- The product of the scalars over the lines a. -/
def coeffF (f : ℂ → ℂ) (η : ℂ) (u : J → ℂ) (a : List J) : ℂ := (a.map fun j => scalarF f η (u j) (m j)).prod

include h0 hd in
theorem restrict_product (hm : ∀ j, 0 < m j) {η : ℂ} {u : J → ℂ} {v : Points m → ℂ}
    (hv : ∀ j, Spaced η (u j) v (sites m j)) (a : List J) (b : Bool) (w : Vector m) :
    Rep m (ordered f 1 η v (blocks m a) (slot b.toNat (lift m w)))
      (productF f m η u a (entry m b w)) (coeffF m f η u a) := by
  induction a with
  | nil =>
    intro r x
    cases b <;> cases r <;> simp [ordered,blocks,productF,slot,coeffF,entry,lift]
  | cons j a ih =>
    rw [blocks_cons,ordered_append]
    exact restrict_site h0 hd m ih (hm j) (hv j)

/-- The scalar between the column on the expanded sites and the product of the gates at the spectral variable y. -/
def divisorF (f : ℂ → ℂ) (η : ℂ) (ξ : J → ℂ) (a : List J) (y : ℂ) : ℂ := coeffF m f η (origin m η ξ y) a

variable {W : Q.Weights}

/-- The column of the expanded sites acts on symmetric vectors as the trace of the ordered product of the gates, times
`divisorF`. -/
theorem restrict_column (hm : ∀ j, 0 < m j) (hW : Physical W) (z : ℝ) (ξ : J → ℂ) (a : List J) (y : ℂ) (w : Vector m) :
    column W z (expand m W.η ξ) (blocks m a) 1 y (lift m w) =
      divisorF m W.s W.η ξ a y • lift m (rawF W.s m W.η z ξ a y w) := by
  funext x
  have hb (b : Bool) := restrict_product W.zero (weight_law hW) m hm (spacing m W ξ y) a b w b x
  have hf := hb false
  have ht := hb true
  simp only [Bool.toNat_false,Bool.toNat_true] at hf ht
  rw [column,action,Finset.sum_range_succ,Finset.sum_range_one,hf,ht]
  simp only [pow_zero,one_mul,pow_one,Pi.smul_apply,smul_eq_mul]
  unfold divisorF lift rawF
  ring

end Sites

/-! ### Commutation and the line on the expanded sites -/

section Commute
variable {J : Type} (m : J → ℕ) {W : Q.Weights}

theorem divisor_away (hw : W.s W.η ≠ 0) (ξ : J → ℂ) (a : List J) :
    ∀ᶠ y in codiscrete ℂ, divisorF m W.s W.η ξ a y ≠ 0 := by
  induction a with
  | nil => exact Eventually.of_forall fun _ => by simp [divisorF,coeffF]
  | cons j a ih =>
    have h : ∀ᶠ y in codiscrete ℂ, ∀ k ∈ Finset.range (m j-1), W.s (origin m W.η ξ y j + (k+1:ℕ)*W.η) ≠ 0 := by
      refine (eventually_all_finset _).mpr fun k _ => ?_
      filter_upwards [Distinct.endpoint_away hw (ξ j-m j*W.η+2*((k+1:ℕ):ℂ)*W.η)] with y hy
      rw [Distinct.phi,show (-y+(ξ j-m j*W.η+2*((k+1:ℕ):ℂ)*W.η))/2 =
        origin m W.η ξ y j + ((k+1:ℕ):ℂ)*W.η by unfold origin;ring] at hy
      exact hy
    filter_upwards [h,ih] with y h hy
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr h) hy

variable [DecidableEq J] [Fintype J] {z : ℝ} {ξ : J → ℂ} {a : List J} {x : Config m} {w : Vector m}

/-- The traces of the products of gates at different spectral parameters commute. -/
theorem raw_commute (hm : ∀ j, 0 < m j) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (z : ℝ) (ξ : J → ℂ) {a : List J} (hn : a.Nodup) (ha : ∀ j, j ∈ a) (y r : ℂ) (w : Vector m) :
    rawF W.s m W.η z ξ a y (rawF W.s m W.η z ξ a r w) = rawF W.s m W.η z ξ a r (rawF W.s m W.η z ξ a y w) := by
  let C := rawF W.s m W.η z ξ a
  have hc (p : ℂ) (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (x : Config m) :
      ContinuousAt (fun t => C (f t) (C (g t) w) x) p :=
    (rawF_analytic W.s m (weight_analytic hW) W.η z (ξ:=fun _ => ξ) a (w:=fun t => C (g t) w)
      (fun _ => analyticAt_const) hf (rawF_analytic W.s m (weight_analytic hW) W.η z (ξ:=fun _ => ξ) a (w:=fun _ => w)
        (fun _ => analyticAt_const) hg (fun _ => analyticAt_const)) x).continuousAt
  exact commute_via_lift C (column W z (expand m W.η ξ) (blocks m a) 1)
    (lift m) (divisorF m W.s W.η ξ a) (lift_injective m) (divisor_away m hw ξ a)
    (restrict_column m hm hW z ξ a) (column_smul z _ _ _)
    (expanded_commute hW z _ (blocks_nodup m hn) (blocks_mem m ha)) w hc y r

/-- A simple eigenvector of the trace at y = 0 is an eigenvector of the column on the expanded sites for every y. -/
theorem simple_line (hm : ∀ j, 0 < m j) (hW : Physical W) (hw : W.s W.η ≠ 0) (hn : a.Nodup) (ha : ∀ j, j ∈ a)
    (h : LocalLine.Simple (rawF W.s m W.η z ξ a) x 0 w) : (frame m W.η ξ a x w).Line W z where
  nodup := blocks_nodup m hn
  normalized := (lift_unpack m w x).trans h.normalized
  fundamental := by
    intro y
    have he : rawF W.s m W.η z ξ a y w = rawF W.s m W.η z ξ a y w x • w := by
      apply h.unique
      rw [raw_commute m hm hW hw z ξ hn ha,h.eigen,rawF_smul,Pi.smul_apply,h.normalized,smul_eq_mul,mul_one]
    change column W z (expand m W.η ξ) (blocks m a) 1 y (lift m w) =
      column W z (expand m W.η ξ) (blocks m a) 1 y (lift m w) (unpack m x) • lift m w
    rw [restrict_column m hm hW,Pi.smul_apply,lift_unpack,smul_eq_mul]
    conv_lhs => rw [he,lift_smul,smul_smul]

/-- The second line of (3.20): 𝒯_2(y) is the trace of the product of the gates times the scalar `divisorF`. -/
theorem eigenvalue (hm : ∀ j, 0 < m j) (hW : Physical W) (z : ℝ) (y : ℂ) (ξ : J → ℂ) (a : List J) (x : Config m)
    (w : Vector m) :
    (frame m W.η ξ a x w).q W z 2 y = divisorF m W.s W.η ξ a y * rawF W.s m W.η z ξ a y w x := by
  change column W z (expand m W.η ξ) (blocks m a) 1 y (lift m w) (unpack m x) = _
  rw [restrict_column m hm hW,Pi.smul_apply,lift_unpack,smul_eq_mul]

end Commute

section Pairs
variable {N : ℕ} {d : Fin N → ℕ} {W : Q.Weights} {z : ℝ} {ζ δ : Variables N} {w : Vector (mult d)}

theorem col_simple (h : LocalLine.Simple (colF W.s d W.η z ζ) (distinguished d) δ w) :
    LocalLine.Simple (fun δ => rawF W.s (mult d) W.η z (centers W.η ζ δ) (pairs N) 0) (distinguished d) δ w := by
  have hne : colF W.s d W.η z ζ δ w (distinguished d) ≠ 0 := h.nonzero
  rw [colF,Pi.smul_apply,smul_eq_mul] at hne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hne
  refine ⟨h.normalized,hb,?_,?_⟩
  · have he := h.eigen
    rw [colF,Pi.smul_apply,smul_eq_mul,← smul_smul] at he
    exact smul_right_injective _ ha he
  intro q hq
  apply h.unique
  simp only [colF,Pi.smul_apply,smul_eq_mul,hq,smul_smul]

/-- A simple eigenvector of the transfer matrix (3.18) at the displacements δ is an eigenvector of the column on the expanded
sites for every spectral variable. -/
theorem col_line (hW : Physical W) (hw : W.s W.η ≠ 0) (hd : ∀ i, 0 < d i)
    (h : LocalLine.Simple (colF W.s d W.η z ζ) (distinguished d) δ w) : (pairFrame d W.η ζ δ w).Line W z := by
  have h1 := col_simple h
  exact simple_line (mult d) (ξ := centers W.η ζ δ) (x := distinguished d) (w := w) (fun i => hd i.1) hW hw
    (pairs_nodup N) mem_pairs ⟨h1.normalized,h1.nonzero,h1.eigen,h1.unique⟩

end Pairs

#print axioms restrict_column
#print axioms raw_commute
#print axioms eigenvalue
#print axioms col_line
end XXZ.AnnalsGibbs.TBA.Bridge.ExtraAxis
end
