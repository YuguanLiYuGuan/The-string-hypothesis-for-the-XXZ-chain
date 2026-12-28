import StringsIX.QtmCloseExtra
import StringsIX.ImpCommon

/-!
The column of 05_column.tex:27-46 with n temperature pairs and one extra pair, for every weight of the model.

The definitions are those of `StringsIX.QtmClose.Expansion` with sinh replaced by a function f: f = sinh, η = it for Δ = cos t;
f = sin, η = it for Δ = cosh t; f = id, η = i for Δ = 1.  For f = sinh they agree by definition (`colF_sinh`, `tensorF_sinh`).
The proofs use of f only f(0) = 0 and f(v+a)f(v+b) - f(a)f(b) = f(v+a+b)f(v), which hold for all these weights
(`Distinct.ColumnTrace.Singlet.difference`).

* `gateF`, `productF`, `rawF`, `colF`: one gate, the ordered product, its trace over the auxiliary spin 1/2 with the twist
  diag(e^{-z/2}, e^{z/2}), and the transfer matrix (3.18) of N pairs with the scalars of (3.17) divided out;
* `tensorF`: the product of the scalar vectors of the pairs, an eigenvector of `colF` at zero displacement with the eigenvalue
  2cosh(z/2) (`colF_zero`);
* `SimplePair`: this eigenvalue is simple for one extra pair of dimension m + 1 at u and any number of temperature pairs;
* `PairLine`: the analytic continuation of the eigenvector to small displacements, `exists_pairLine`.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.AxisPair
open StringsIX
open Distinct.ColumnTrace
open StringsIX.QtmClose.Expansion

local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

section Gates
variable (f : ℂ → ℂ) {J : Type} [DecidableEq J] (m : J → ℕ)

/-- The gate of the auxiliary spin 1/2 with the spin m_j/2 on the line j. -/
def gateF (η u : ℂ) (j : J) (g : Joint m) : Joint m := fun b x =>
  localAction f (m j) η u () (slice m j x g) (x j).val (fun _ => b)

/-- The ordered product of the gates over the lines a. -/
def productF (η : ℂ) (u : J → ℂ) (a : List J) (g : Joint m) : Joint m := a.foldr (fun j => gateF f m η (u j) j) g

/-- The trace over the auxiliary spin 1/2 with the twist diag(e^{-z/2}, e^{z/2}). -/
def rawF (η : ℂ) (z : ℝ) (ξ : J → ℂ) (a : List J) (y : ℂ) (w : Vector m) : Vector m := fun x =>
  twist z 1 * (productF f m η (origin m η ξ y) a (entry m false w) false x +
    Complex.exp z * productF f m η (origin m η ξ y) a (entry m true w) true x)

/-- One gate in terms of the height j of its line. -/
def actF (m : ℕ) (η u : ℂ) (j : ℕ) (b : Bool) (F : ℕ → Bool → ℂ) : ℂ :=
  if b then f (u + j*η) * F j true + f (((m-j:ℕ):ℂ)*η) * F (j+1) false
  else f (u + ((m-j:ℕ):ℂ)*η) * F j false + f (j*η) * F (j-1) true

variable {f}

theorem gateF_act (h0 : f 0 = 0) (η u : ℂ) (i : J) (g : Joint m) (b : Bool) (x : Config m) :
    gateF f m η u i g b x = actF f (m i) η u (x i).val b (fun j r => g r (put m x i j)) := by
  have hs (j : ℕ) (hj : j ≤ m i) (v : Unit → Bool) :
      slice m i x g j v = g (v ()) (put m x i j) := by
    rw [slice,put,dite_eq_left (Nat.lt_succ_of_le hj),dite_eq_left (Nat.lt_succ_of_le hj)]
  have hi := Nat.le_of_lt_succ (x i).isLt
  cases b
  · by_cases hj : 0 < (x i).val
    · simp [gateF,localAction,actF,hj,hs _ hi,hs ((x i).val-1) (by omega)]
    have he : (x i).val = 0 := by omega
    simp [gateF,localAction,actF,he,h0,hs 0 (Nat.zero_le _)]
  by_cases hj : (x i).val < m i
  · simp [gateF,localAction,actF,hj,hs _ hi,hs ((x i).val+1) hj]
  have he : m i-(x i).val = 0 := by omega
  simp [gateF,localAction,actF,hj,hs _ hi,he,h0]

variable (f)

theorem gateF_smul (η u : ℂ) (j : J) (d : ℂ) (g : Joint m) : gateF f m η u j (d • g) = d • gateF f m η u j g := by
  funext b x
  simp only [gateF,localAction,slice,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> ring

theorem gateF_add (η u : ℂ) (j : J) (g h : Joint m) : gateF f m η u j (g+h) = gateF f m η u j g + gateF f m η u j h := by
  funext b x
  simp only [gateF,localAction,slice,Pi.add_apply]
  split_ifs <;> ring

theorem productF_cons (η : ℂ) (u : J → ℂ) (j : J) (a : List J) (g : Joint m) :
    productF f m η u (j :: a) g = gateF f m η (u j) j (productF f m η u a g) := rfl

theorem productF_append (η : ℂ) (u : J → ℂ) (a a' : List J) (g : Joint m) :
    productF f m η u (a ++ a') g = productF f m η u a (productF f m η u a' g) := List.foldr_append

theorem productF_smul (η : ℂ) (u : J → ℂ) (a : List J) (d : ℂ) (g : Joint m) :
    productF f m η u a (d • g) = d • productF f m η u a g := by
  induction a with
  | nil => rfl
  | cons j a ih => rw [productF_cons,ih,gateF_smul,productF_cons]

theorem productF_add (η : ℂ) (u : J → ℂ) (a : List J) (g h : Joint m) :
    productF f m η u a (g+h) = productF f m η u a g + productF f m η u a h := by
  induction a with
  | nil => rfl
  | cons j a ih => rw [productF_cons,ih,gateF_add,productF_cons,productF_cons]

theorem entry_add (b : Bool) (w v : Vector m) : entry m b (w+v) = entry m b w + entry m b v := by
  funext r x
  by_cases he : r = b <;> simp [entry,he]

theorem entry_smul (b : Bool) (d : ℂ) (w : Vector m) : entry m b (d • w) = d • entry m b w := by
  funext r x
  by_cases he : r = b <;> simp [entry,he]

theorem rawF_smul (η : ℂ) (z : ℝ) (ξ : J → ℂ) (a : List J) (y : ℂ) (w : Vector m) (d : ℂ) :
    rawF f m η z ξ a y (d • w) = d • rawF f m η z ξ a y w := by
  funext x
  simp only [rawF,entry_smul,productF_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem rawF_add (η : ℂ) (z : ℝ) (ξ : J → ℂ) (a : List J) (y : ℂ) (w v : Vector m) :
    rawF f m η z ξ a y (w+v) = rawF f m η z ξ a y w + rawF f m η z ξ a y v := by
  funext x
  simp only [rawF,entry_add,productF_add,Pi.add_apply]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E}

/-- The trace is analytic in the shifts, the spectral variable and the vector. -/
theorem rawF_analytic (hf : ∀ u, AnalyticAt ℂ f u) (η : ℂ) (z : ℝ) {ξ : E → J → ℂ} (a : List J) {y : E → ℂ}
    {w : E → Vector m} (hξ : ∀ i, AnalyticAt ℂ (fun t => ξ t i) p)
    (hy : AnalyticAt ℂ y p) (hw : ∀ x, AnalyticAt ℂ (fun t => w t x) p)
    (x : Config m) : AnalyticAt ℂ (fun t => rawF f m η z (ξ t) a (y t) (w t) x) p := by
  have hd (j : J) (c : ℂ) : AnalyticAt ℂ (fun t => f (origin m η (ξ t) (y t) j+c)) p :=
    (hf _).comp (f:=fun t => origin m η (ξ t) (y t) j+c)
      ((((hξ j).sub hy).sub analyticAt_const).div_const (c:=2) |>.add analyticAt_const)
  have ha (b r : Bool) (u : Config m) :
      AnalyticAt ℂ (fun t => productF f m η (origin m η (ξ t) (y t)) a (entry m b (w t)) r u) p := by
    induction a generalizing r u with
    | nil =>
      simp only [productF,List.foldr_nil,entry]
      split_ifs
      · exact hw _
      exact analyticAt_const
    | cons j a ih =>
      let g := fun t => productF f m η (origin m η (ξ t) (y t)) a (entry m b (w t))
      have hs (k : ℕ) (v : Unit → Bool) :
          AnalyticAt ℂ (fun t => slice m j u (g t) k v) p := by
        simp only [slice]
        split_ifs
        · exact ih _ _
        exact analyticAt_const
      change AnalyticAt ℂ (fun t => gateF f m η (origin m η (ξ t) (y t) j) j (g t) r u) p
      simp only [gateF,localAction]
      split_ifs <;> first
        | exact ((hd j _).mul (hs _ _)).add (analyticAt_const.mul (hs _ _))
        | exact ((hd j _).mul (hs _ _)).add analyticAt_const
  exact analyticAt_const.mul ((ha _ _ _).add (analyticAt_const.mul (ha _ _ _)))

end Gates

section Pairs
variable (f : ℂ → ℂ) {N : ℕ} (d : Fin N → ℕ)

/-- The product of the scalars of the pairs. -/
def denF (η : ℂ) (ζ : Variables N) : ℂ :=
  ∏ i, f (parameter d η ζ i) * f (parameter d η ζ i + ((d i + 1 : ℕ) : ℂ) * η)

/-- The transfer matrix (3.18) of N pairs of the dimensions d_i + 1 with the centres ζ_i and the displacements δ_i. -/
def colF (η : ℂ) (z : ℝ) (ζ δ : Variables N) (w : Vector (mult d)) : Vector (mult d) :=
  (denF f d η ζ)⁻¹ • rawF f (mult d) η z (centers η ζ δ) (pairs N) 0 w

/-- The coefficients of the scalar vector of one pair of dimension m + 1. -/
def amplitudeF (m : ℕ) (η : ℂ) (j : ℕ) : ℂ :=
  ∏ l ∈ Finset.range j, -f (((l + 1 : ℕ) : ℂ) * η) / f (((m - l : ℕ) : ℂ) * η)

/-- The scalar vector of one pair. -/
def singF (m : ℕ) (η : ℂ) (j k : ℕ) : ℂ := if j + k = m then amplitudeF f m η j else 0

/-- The product of the scalar vectors of the pairs. -/
def tensorF (η : ℂ) : Vector (mult d) := fun x => ∏ i, singF f (d i) η (x (i,false)).val (x (i,true)).val

theorem colF_sinh : colF Complex.sinh d = StringsIX.QtmClose.Expansion.W d := rfl
theorem tensorF_sinh : tensorF Complex.sinh d = StringsIX.QtmClose.Expansion.tensor d := rfl

theorem singF_zero (m : ℕ) (η : ℂ) : singF f m η 0 m = 1 := by simp [singF,amplitudeF]

theorem tensorF_one (η : ℂ) : tensorF f d η (distinguished d) = 1 :=
  Finset.prod_eq_one fun i _ => singF_zero f (d i) η

theorem colF_affine (η : ℂ) (z : ℝ) (ζ : Variables N) : LocalLine.Affine (colF f d η z ζ) := by
  intro b u h t
  simp only [colF,rawF_add,rawF_smul,smul_add]
  rw [smul_comm _ t]

theorem colF_analytic (hf : ∀ u, AnalyticAt ℂ f u) (η : ℂ) (z : ℝ) (ζ b : Variables N) (w : Vector (mult d)) :
    AnalyticAt ℂ (fun p : Variables N × Vector (mult d) => colF f d η z ζ p.1 p.2) (b,w) := by
  have h : AnalyticAt ℂ (fun p : Variables N × Vector (mult d) =>
      rawF f (mult d) η z (centers η ζ p.1) (pairs N) 0 p.2) (b,w) := by
    refine analyticAt_pi_iff.mpr fun x => ?_
    exact rawF_analytic f (mult d) hf η z (p:=(b,w))
      (ξ:=fun p : Variables N × Vector (mult d) => centers η ζ p.1) (pairs N)
      (y:=fun _ => 0) (w:=Prod.snd)
      (fun i => (centers_analytic η ζ b i).comp (f:=Prod.fst) (x:=(b,w)) analyticAt_fst) analyticAt_const
      (fun u => ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Config (mult d) => ℂ) u
        ).analyticAt w).comp (x:=(b,w)) (f:=Prod.snd) analyticAt_snd) x
  exact (analyticAt_const (v:=(denF f d η ζ)⁻¹)).smul h

end Pairs

/-! ### The scalar vector -/

section Scalar
variable {f : ℂ → ℂ} (h0 : f 0 = 0) (hd : ∀ v a b, f (v+a) * f (v+b) - f a * f b = f (v+(a+b)) * f v)
variable {m j k : ℕ} {η : ℂ}

theorem recursionF (h : f (((m-j:ℕ):ℂ)*η) ≠ 0) :
    f (((m-j:ℕ):ℂ)*η) * amplitudeF f m η (j+1) = -(f (((j+1:ℕ):ℂ)*η) * amplitudeF f m η j) := by
  rw [amplitudeF,Finset.prod_range_succ,amplitudeF]
  field_simp

include hd in
theorem detF (v : ℂ) (a b : ℕ) : f (v+a*η) * f (v+b*η) - f (a*η) * f (b*η) = f (v+((a+b:ℕ):ℂ)*η) * f v := by
  have h := hd v (a*η) (b*η)
  rw [← add_mul] at h
  rw [h]
  push_cast
  rfl

include h0 hd in
theorem firstF (h : ∀ j, j < m → f (((m-j:ℕ):ℂ)*η) ≠ 0) (hj : j ≤ m) (hk : k ≤ m) (v : ℂ) :
    f (v+((m-j+1:ℕ):ℂ)*η) * (f (v+((m-k:ℕ):ℂ)*η) * singF f m η j k) +
      f (j*η) * (f (((m-k:ℕ):ℂ)*η) * singF f m η (j-1) (k+1)) =
    f v * f (v+((m+1:ℕ):ℂ)*η) * singF f m η j k := by
  by_cases he : j+k=m
  · rw [show m-k=j by omega,show m-j=k by omega]
    have det := detF hd (η:=η) v (k+1) j
    rw [show k+1+j=m+1 by omega] at det
    have hr : f (j*η) * (f (j*η) * singF f m η (j-1) (k+1)) = f (j*η) * -(f (((k+1:ℕ):ℂ)*η) * singF f m η j k) := by
      cases j with
      | zero => simp [h0]
      | succ i =>
        congr 1
        rw [singF,singF,ite_eq_left (show i+1-1+(k+1)=m by omega),ite_eq_left he,Nat.add_sub_cancel]
        have e := recursionF (h i (by omega))
        rw [show m-i=k+1 by omega] at e
        push_cast at e ⊢
        rw [e,neg_neg]
    linear_combination hr + singF f m η j k * det
  cases j with
  | zero => simp at he; simp [singF,he,h0]
  | succ i => simp [singF,he,show i+(k+1) ≠ m by omega]

include h0 hd in
theorem lastF (h : ∀ j, j < m → f (((m-j:ℕ):ℂ)*η) ≠ 0) (hj : j ≤ m) (hk : k ≤ m) (v : ℂ) :
    f (v+((j+1:ℕ):ℂ)*η) * (f (v+k*η) * singF f m η j k) +
      f (((m-j:ℕ):ℂ)*η) * (f (k*η) * singF f m η (j+1) (k-1)) =
    f v * f (v+((m+1:ℕ):ℂ)*η) * singF f m η j k := by
  by_cases he : j+k=m
  · have det := detF hd (η:=η) v (j+1) k
    rw [show j+1+k=m+1 by omega] at det
    have hr : f (k*η) * (f (((m-j:ℕ):ℂ)*η) * singF f m η (j+1) (k-1)) =
        f (k*η) * -(f (((j+1:ℕ):ℂ)*η) * singF f m η j k) := by
      by_cases hk0 : k = 0
      · subst hk0; simp [h0]
      congr 1
      rw [singF,singF,ite_eq_left (show j+1+(k-1)=m by omega),ite_eq_left he]
      exact recursionF (h j (by omega))
    linear_combination hr + singF f m η j k * det
  cases k with
  | zero => simp at he; simp [singF,he,h0]
  | succ i => simp [singF,he,show j+1+i ≠ m by omega]

include h0 in
theorem upperF (h : ∀ j, j < m → f (((m-j:ℕ):ℂ)*η) ≠ 0) (hj : j ≤ m) (hk : k ≤ m) (v : ℂ) :
    f (v+((m-j+1:ℕ):ℂ)*η) * (f (k*η) * singF f m η j (k-1)) +
      f (j*η) * (f (v+k*η) * singF f m η (j-1) k) = 0 := by
  cases j with
  | zero =>
    by_cases hk' : k = 0
    · simp [hk',h0]
    simp [singF,h0,show k-1 ≠ m by omega]
  | succ i =>
    cases k with
    | zero => simp [singF,h0,show i ≠ m by omega]
    | succ k =>
      by_cases he : i+k+1 = m
      · have hr := recursionF (h i (by omega))
        rw [show m-i=k+1 by omega] at hr
        simp only [singF,Nat.add_sub_cancel,ite_eq_left (show i+1+k=m by omega),
          ite_eq_left (show i+(k+1)=m by omega),show m-(i+1)=k by omega]
        linear_combination f (v+((k+1:ℕ):ℂ)*η) * hr
      simp [singF,show i+1+k ≠ m by omega,show i+(k+1) ≠ m by omega]

theorem lowerF (h : ∀ j, j < m → f (((m-j:ℕ):ℂ)*η) ≠ 0) (v : ℂ) :
    f (v+((j+1:ℕ):ℂ)*η) * (f (((m-k:ℕ):ℂ)*η) * singF f m η j (k+1)) +
      f (((m-j:ℕ):ℂ)*η) * (f (v+((m-k:ℕ):ℂ)*η) * singF f m η (j+1) k) = 0 := by
  by_cases he : j+k+1 = m
  · have hr := recursionF (h j (by omega))
    simp only [singF,ite_eq_left (show j+1+k=m by omega),
      ite_eq_left (show j+(k+1)=m by omega),show m-k=j+1 by omega]
    linear_combination f (v+((j+1:ℕ):ℂ)*η) * hr
  simp [singF,show j+1+k ≠ m by omega,show j+(k+1) ≠ m by omega]

theorem shiftF (f : ℂ → ℂ) (η v : ℂ) (j : ℕ) : f (v+η+j*η) = f (v+((j+1:ℕ):ℂ)*η) := by
  congr 1; push_cast; ring

include h0 hd in
/-- The two gates of a pair at zero displacement act on the scalar vector of the pair as f(v)f(v+(m+1)η). -/
theorem bothF_sing (h : ∀ j, j < m → f (((m-j:ℕ):ℂ)*η) ≠ 0) (hj : j ≤ m) (hk : k ≤ m) (v : ℂ)
    (e : Bool → ℂ) (b : Bool) :
    actF f m η (v+η) j b (fun i r => actF f m η v k r (fun l r => singF f m η i l * e r)) =
      f v * f (v+((m+1:ℕ):ℂ)*η) * (singF f m η j k * e b) := by
  cases b
  · simp only [actF,Bool.false_eq_true,ite_false,ite_true,shiftF]
    linear_combination e false * firstF h0 hd h hj hk v + e true * upperF h0 h hj hk v
  simp only [actF,Bool.false_eq_true,ite_false,ite_true,shiftF]
  linear_combination e true * lastF h0 hd h hj hk v + e false * lowerF (j:=j) (k:=k) h v

theorem actF_congr (h0 : f 0 = 0) (hj : j ≤ m) (η u : ℂ) (b : Bool) {F G : ℕ → Bool → ℂ}
    (h : ∀ i, i ≤ m → ∀ r, F i r = G i r) : actF f m η u j b F = actF f m η u j b G := by
  cases b
  · simp only [actF,Bool.false_eq_true,ite_false,h j hj,h (j-1) (by omega)]
  by_cases he : j = m
  · subst j
    simp [actF,h m le_rfl,h0]
  simp only [actF,ite_true,h j hj,h (j+1) (by omega)]

variable {N : ℕ} (d : Fin N → ℕ)

def restF (f : ℂ → ℂ) (η : ℂ) (i : Fin N) (x : Config (mult d)) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, singF f (d j) η (x (j,false)).val (x (j,true)).val

theorem tensorF_factor (f : ℂ → ℂ) (η : ℂ) (i : Fin N) (x : Config (mult d)) :
    tensorF f d η x = singF f (d i) η (x (i,false)).val (x (i,true)).val * restF d f η i x :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem tensorF_change (f : ℂ → ℂ) (η : ℂ) (i : Fin N) (x : Config (mult d)) (j k : ℕ) (hj : j ≤ d i) (hk : k ≤ d i) :
    tensorF f d η (changePair d x i j k) = singF f (d i) η j k * restF d f η i x := by
  rw [tensorF_factor d f η i,changePair,put_other _ _ _ _ (show (i,false) ≠ (i,true) by simp),
    put_val (mult d) x (i,false) j hj,put_val (mult d) _ (i,true) k hk]
  refine congrArg (fun c : ℂ => singF f (d i) η j k * c) (Finset.prod_congr rfl fun p hp => ?_)
  have he : p ≠ i := (Finset.mem_erase.mp hp).1
  simp only [put_other (k:=(p,false)) _ _ (i,true) _ (by simp [he]),
    put_other (k:=(p,true)) _ _ (i,true) _ (by simp [he]),
    put_other (k:=(p,false)) _ _ (i,false) _ (by simp [he]),
    put_other (k:=(p,true)) _ _ (i,false) _ (by simp [he])]

include h0 hd in
theorem pairF_sing (i : Fin N) (h : ∀ j, j < d i → f (((d i-j:ℕ):ℂ)*η) ≠ 0)
    (v : ℂ) (e : Bool → ℂ) (b : Bool) (x : Config (mult d)) :
    gateF f (mult d) η (v+η) (i,false)
      (gateF f (mult d) η v (i,true) (fun r y => e r * tensorF f d η y)) b x =
      f v * f (v+((d i+1:ℕ):ℂ)*η) * (e b * tensorF f d η x) := by
  have hj : (x (i,false)).val ≤ d i := Nat.le_of_lt_succ (x (i,false)).isLt
  have hk : (x (i,true)).val ≤ d i := Nat.le_of_lt_succ (x (i,true)).isLt
  rw [gateF_act _ h0]
  simp only [gateF_act _ h0,put_other (k:=(i,true)) _ _ (i,false) _ (by simp)]
  let A := fun r => e r * restF d f η i x
  have he : ∀ j, j ≤ d i → ∀ k, k ≤ d i → ∀ r,
      e r * tensorF f d η (changePair d x i j k) = singF f (d i) η j k * A r := by
    intro j hj k hk r
    unfold A
    rw [tensorF_change d f η i x j k hj hk]
    ring
  change actF f (d i) η (v+η) (x (i,false)).val b (fun j r => actF f (d i) η v (x (i,true)).val r
    (fun k r => e r * tensorF f d η (changePair d x i j k))) = _
  rw [actF_congr h0 hj η (v+η) b fun j hj r => actF_congr h0 hk η v r fun k hk r => he j hj k hk r,
    bothF_sing h0 hd h hj hk,tensorF_factor d f η i x]
  unfold A
  ring

include h0 hd in
/-- At zero displacement the ordered product over all pairs acts on the scalar vector as the product of the scalars. -/
theorem allF_sing (h : ∀ i j, j < d i → f (((d i-j:ℕ):ℂ)*η) ≠ 0) (ζ : Variables N) (l : List (Fin N)) (e : Bool → ℂ) :
    productF f (mult d) η (origin (mult d) η (centers η ζ 0) 0) (l.product [false,true]) (fun r x => e r * tensorF f d η x) =
      fun r x => (l.map fun i => f (parameter d η ζ i) * f (parameter d η ζ i + ((d i+1:ℕ):ℂ)*η)).prod * e r *
        tensorF f d η x := by
  induction l with
  | nil =>
    funext r x
    change e r * tensorF f d η x = 1*e r*tensorF f d η x
    rw [one_mul]
  | cons i l ih =>
    change gateF f (mult d) η (origin (mult d) η (centers η ζ 0) 0 (i,false)) (i,false)
      (gateF f (mult d) η (origin (mult d) η (centers η ζ 0) 0 (i,true)) (i,true)
        (productF f (mult d) η (origin (mult d) η (centers η ζ 0) 0) (l.product [false,true]) _)) = _
    rw [first_argument,second_argument,Pi.zero_apply,zero_div,add_zero,sub_zero,ih]
    funext r x
    rw [pairF_sing h0 hd d i (h i)]
    simp only [List.map_cons,List.prod_cons]
    ring

include h0 hd in
/-- At zero displacement the scalar vector is an eigenvector of the column with the eigenvalue 2cosh(z/2). -/
theorem colF_zero (h : ∀ i j, j < d i → f (((d i-j:ℕ):ℂ)*η) ≠ 0) (z : ℝ) {ζ : Variables N} (hg : denF f d η ζ ≠ 0) :
    colF f d η z ζ 0 (tensorF f d η) = character z • tensorF f d η := by
  have ht : ∀ (b : Bool) x, productF f (mult d) η (origin (mult d) η (centers η ζ 0) 0) (pairs N)
      (entry (mult d) b (tensorF f d η)) b x = denF f d η ζ * tensorF f d η x := by
    intro b x
    let e := fun r => if r=b then (1:ℂ) else 0
    have he : entry (mult d) b (tensorF f d η) = fun r y => e r * tensorF f d η y := by
      funext r y
      by_cases hr : r=b <;> simp [entry,e,hr]
    have hu : (List.finRange N).toFinset = Finset.univ := by ext; simp
    rw [he,pairs,allF_sing h0 hd d h ζ (List.finRange N) e,← List.prod_toFinset _ (List.nodup_finRange N),hu]
    simp [denF,e]
  funext x
  rw [colF,Pi.smul_apply,rawF,ht,ht,Pi.smul_apply,smul_eq_mul,smul_eq_mul,←twist_character]
  field_simp

end Scalar

/-! ### One extra pair -/

section Extra
variable (W : Q.Weights) (n m : ℕ) (z : ℝ) (u : ℂ)

/-- 05_column.tex:37-46: at zero displacement the eigenvalue 2cosh(z/2) of the column with n temperature pairs and one extra pair
of dimension m + 1 at u, on the product of the scalar vectors, is simple, for every n. -/
def SimplePair : Prop := ∀ n : ℕ,
  SimpleAtZero (colF W.s (Extra.size n m) W.η z (Extra.center n u)) (distinguished (Extra.size n m))
    (tensorF W.s (Extra.size n m) W.η)

/-- The simple eigenline of the column near zero displacement, normalized at the distinguished configuration. -/
structure PairLine where
  w : Variables (n+1) → Vector (mult (Extra.size n m))
  init : w 0 = tensorF W.s (Extra.size n m) W.η
  analytic : AnalyticAt ℂ w 0
  simple : ∀ᶠ b in 𝓝 0, LocalLine.Simple (colF W.s (Extra.size n m) W.η z (Extra.center n u))
    (distinguished (Extra.size n m)) b (w b)

/-- The displacements of (3.19): 1 for the extra pair, 2 s(η) for the temperature pairs. -/
def shiftDir (i : Fin (n+1)) : Variables (n+1) :=
  if i = Fin.last n then direction i else (2 * W.s W.η) • direction i

variable {W n m z u}

/-- The leading eigenvalue Λ, 2cosh(z/2) at zero displacement. -/
def PairLine.value (A : PairLine W n m z u) (b : Variables (n+1)) : ℂ :=
  colF W.s (Extra.size n m) W.η z (Extra.center n u) b (A.w b) (distinguished (Extra.size n m))

/-- The spectral parameter v = (u - Dη)/2 of the extra pair of dimension D = m + 1 with centre u. -/
def par (W : Q.Weights) (m : ℕ) (u : ℂ) : ℂ := (u - ((m+1:ℕ):ℂ)*W.η)/2

theorem size_last (n m : ℕ) : Extra.size n m (Fin.last n) = m := by simp [Extra.size]
theorem size_cast (n m : ℕ) (k : Fin n) : Extra.size n m k.castSucc = 1 := by simp [Extra.size,Fin.castSucc_ne_last]
theorem center_last (n : ℕ) (u : ℂ) : Extra.center n u (Fin.last n) = u := by simp [Extra.center]
theorem center_cast (n : ℕ) (u : ℂ) (k : Fin n) : Extra.center n u k.castSucc = 0 := by
  simp [Extra.center,Fin.castSucc_ne_last]

/-- The scalars of the column: -s(η)² for each temperature pair and s(v)s(v+Dη) for the extra pair. -/
theorem denF_extra (W : Q.Weights) (n m : ℕ) (u : ℂ) : denF W.s (Extra.size n m) W.η (Extra.center n u) =
    (-(W.s W.η^2))^n * (W.s (par W m u) * W.s (par W m u + ((m+1:ℕ):ℂ)*W.η)) := by
  have h : ∀ k : Fin n, W.s (parameter (Extra.size n m) W.η (Extra.center n u) k.castSucc) *
      W.s (parameter (Extra.size n m) W.η (Extra.center n u) k.castSucc +
        ((Extra.size n m k.castSucc+1:ℕ):ℂ)*W.η) = -(W.s W.η^2) := by
    intro k
    rw [parameter,size_cast,center_cast,show (0 - ((1+1:ℕ):ℂ)*W.η)/2 = -W.η by push_cast; ring,
      show -W.η + ((1+1:ℕ):ℂ)*W.η = W.η by push_cast; ring,W.symm.odd_s]
    ring
  rw [denF,Fin.prod_univ_castSucc,Finset.prod_congr rfl fun k _ => h k,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    parameter,size_last,center_last]
  rfl

theorem weight_analytic (hW : Physical W) (u : ℂ) : AnalyticAt ℂ W.s u := by
  obtain ⟨a,ha⟩ := hW
  rw [ha]
  exact Q.Generic.ABA.Limit.spectral_s a u

theorem weight_law (hW : Physical W) (v a b : ℂ) : W.s (v+a) * W.s (v+b) - W.s a * W.s b = W.s (v+(a+b)) * W.s v :=
  Singlet.difference hW v a b

theorem size_regular (hw : W.s W.η ≠ 0) (hr : ∀ j, j < m → W.s (((m-j:ℕ):ℂ)*W.η) ≠ 0) (i : Fin (n+1)) (j : ℕ)
    (hj : j < Extra.size n m i) : W.s (((Extra.size n m i-j:ℕ):ℂ)*W.η) ≠ 0 := by
  induction i using Fin.lastCases with
  | last => rw [size_last] at hj ⊢; exact hr j hj
  | cast k =>
    rw [size_cast] at hj ⊢
    obtain rfl : j = 0 := by omega
    simpa using hw

theorem denF_ne (hw : W.s W.η ≠ 0) (hg : W.s (par W m u) * W.s (par W m u + ((m+1:ℕ):ℂ)*W.η) ≠ 0) :
    denF W.s (Extra.size n m) W.η (Extra.center n u) ≠ 0 := by
  rw [denF_extra]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero 2 hw))) hg

/-- (3.17) for all pairs: the scalar vector is an eigenvector of the column at zero displacement, with the eigenvalue
2cosh(z/2). -/
theorem col_zero (hW : Physical W) (hw : W.s W.η ≠ 0) (hr : ∀ j, j < m → W.s (((m-j:ℕ):ℂ)*W.η) ≠ 0)
    (hg : W.s (par W m u) * W.s (par W m u + ((m+1:ℕ):ℂ)*W.η) ≠ 0) :
    colF W.s (Extra.size n m) W.η z (Extra.center n u) 0 (tensorF W.s (Extra.size n m) W.η) =
      character z • tensorF W.s (Extra.size n m) W.η :=
  colF_zero W.zero (weight_law hW) _ (size_regular hw hr) z (denF_ne hw hg)

/-- A simple eigenvalue at zero displacement continues to an analytic simple eigenline. -/
theorem exists_pairLine (hW : Physical W) (hw : W.s W.η ≠ 0) (hr : ∀ j, j < m → W.s (((m-j:ℕ):ℂ)*W.η) ≠ 0)
    (hg : W.s (par W m u) * W.s (par W m u + ((m+1:ℕ):ℂ)*W.η) ≠ 0) (h : SimplePair W m z u) (n : ℕ) :
    Nonempty (PairLine W n m z u) := by
  have h0 := col_zero (n := n) (z := z) hW hw hr hg
  have h1 : colF W.s (Extra.size n m) W.η z (Extra.center n u) 0 (tensorF W.s (Extra.size n m) W.η)
      (distinguished (Extra.size n m)) = character z := by
    rw [h0,Pi.smul_apply,tensorF_one,smul_eq_mul,mul_one]
  obtain ⟨w,hw',ha,he⟩ := germ (colF_affine W.s (Extra.size n m) W.η z (Extra.center n u))
    (colF_analytic W.s (Extra.size n m) (weight_analytic hW) W.η z _ 0 _) (by rw [h1,h0]) (by rw [h1]; exact character_ne z)
    (tensorF_one W.s (Extra.size n m) W.η) (h n)
  exact ⟨⟨w,hw',ha,he⟩⟩

theorem PairLine.value_zero (A : PairLine W n m z u) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hr : ∀ j, j < m → W.s (((m-j:ℕ):ℂ)*W.η) ≠ 0)
    (hg : W.s (par W m u) * W.s (par W m u + ((m+1:ℕ):ℂ)*W.η) ≠ 0) : A.value 0 = character z := by
  rw [PairLine.value,A.init,col_zero hW hw hr hg,Pi.smul_apply,tensorF_one,smul_eq_mul,mul_one]

theorem PairLine.value_analytic (A : PairLine W n m z u) (hW : Physical W) : AnalyticAt ℂ A.value 0 := by
  have h1 : AnalyticAt ℂ (fun b : Variables (n+1) => (b,A.w b)) 0 := analyticAt_id.prod A.analytic
  have h2 := colF_analytic W.s (Extra.size n m) (weight_analytic hW) W.η z (Extra.center n u) 0 (A.w 0)
  exact (analyticAt_pi_iff.1 (AnalyticAt.comp (f:=fun b : Variables (n+1) => (b,A.w b)) (x:=0) h2 h1))
    (distinguished (Extra.size n m))

end Extra

#print axioms colF_zero
#print axioms denF_extra
#print axioms exists_pairLine
#print axioms PairLine.value_zero
#print axioms PairLine.value_analytic
end XXZ.AnnalsGibbs.TBA.Bridge.AxisPair
end
