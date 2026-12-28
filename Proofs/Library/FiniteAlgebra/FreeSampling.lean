import XXZ.PhaseThreeFreePaired
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
section
-- PhaseThreeFreeBack

/-! Step 60, free point §2, equations (F) and (3).
Encode a monic degree-n q and a degree-<n companion in the
actual coordinates of (F) by undoing the affine change of variable.
The two monic site polynomials have degree 2n, so equality on 2n
distinct arguments suffices, as in BetheAnalyticSitePencil. -/
noncomputable section
open Polynomial Matrix Filter Finset Lagrange
open scoped Topology
namespace XXZ.Step60.Free.Lifting
open Step37 Step37.FcWronskian Physical

def undo (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  C (((2:ℂ)^n)⁻¹) * p.comp (X*C 2+1)

def storeAt (n : ℕ) (q r : ℂ[X]) : Index n → ℂ :=
  Sum.elim (fun i => (undo n q).coeff i.val) (fun i => (undo n r).coeff i.val)

theorem undo_eval (n : ℕ) (p : ℂ[X]) (v : ℂ) :
    (undo n p).eval ((v-1)/2) = (2^n)⁻¹ * p.eval v := by
  rw [undo,eval_mul,eval_C,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_one,
    div_mul_cancel₀ _ two_ne_zero,sub_add_cancel]

theorem transformed (n : ℕ) (p : ℂ[X]) : transform n (undo n p) = p := by
  apply Polynomial.funext
  intro v
  rw [transform,eval_mul,eval_C,eval_comp,eval_mul,eval_sub,eval_one,eval_X,eval_C,
    ←div_eq_mul_inv,undo_eval,mul_inv_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

variable {n : ℕ} {q r : ℂ[X]}

theorem undo_degree (n : ℕ) (p : ℂ[X]) : (undo n p).natDegree = p.natDegree := by
  rw [undo,natDegree_C_mul (by simp),natDegree_comp,natDegree_add_one,
    natDegree_mul_C two_ne_zero,natDegree_X,mul_one]

theorem undo_monic (hm : q.Monic) (hd : q.natDegree = n) : (undo n q).Monic := by
  have hx : (X*C 2+1 : ℂ[X]).natDegree ≠ 0 := by
    rw [natDegree_add_one,natDegree_mul_C two_ne_zero,natDegree_X];decide
  have hlt : (1:ℂ[X]).degree < (X*C 2 : ℂ[X]).degree := by
    apply degree_lt_degree
    rw [natDegree_one,natDegree_mul_C two_ne_zero,natDegree_X];decide
  rw [Monic,undo,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp hx,
    add_comm (X*C 2 : ℂ[X]) 1,leadingCoeff_add_of_degree_lt hlt,leadingCoeff_mul,leadingCoeff_X,leadingCoeff_C,
    one_mul,hm.leadingCoeff,one_mul,hd,inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]

theorem store_q (hm : q.Monic) (hd : q.natDegree = n) (r : ℂ[X]) :
    Q n (storeAt n q r) = undo n q := by
  ext k
  unfold Q
  rcases lt_trichotomy k n with hk|hk|hk
  · let j : Fin n := ⟨k,hk⟩
    rw [input_low _ _ _ j]
    rfl
  · subst k
    have h := (undo_monic hm hd).coeff_natDegree
    rw [undo_degree,hd] at h
    exact (input_top _ _ _).trans h.symm
  rw [input_high _ _ _ _ hk,coeff_eq_zero_of_natDegree_lt (by rwa [undo_degree,hd])]

theorem store_r (q : ℂ[X]) (hd : r.degree < n) :
    T n (storeAt n q r) = undo n r := by
  have h : (undo n r).degree < n := by
    by_cases hz : r = 0
    · simp [undo,hz]
    exact degree_le_natDegree.trans_lt (by rw [undo_degree,←degree_eq_natDegree hz];exact hd)
  ext k
  unfold T
  rcases lt_trichotomy k n with hk|hk|hk
  · let j : Fin n := ⟨k,hk⟩
    rw [input_low _ _ _ j]
    rfl
  · subst k
    rw [input_top,coeff_eq_zero_of_degree_lt h]
  rw [input_high _ _ _ _ hk,coeff_eq_zero_of_degree_lt
    (h.trans_le (show (n : WithBot ℕ) ≤ ↑k by exact_mod_cast hk.le))]

def amplitude (t v w : ℂ) (q r : ℂ[X]) :=
  q.eval v * q.eval w + (1+t) *
    ((r.eval v * q.eval w-r.eval w * q.eval v)/(v-w))

theorem scaled_site (hm : q.Monic) (hd : q.natDegree = n) (hr : r.degree < n)
    {t z v w : ℂ} (h₁ : v+w=z*t) (h₂ : v*w=t^2+z^2/4-1) (hne : v ≠ w) :
    2^(2*n) * (site n (z/2) (storeAt n q r)).eval ((t-1)/2) =
      amplitude t v w q r := by
  have hs : (argSum (z/2)).eval ((t-1)/2) = (v-1)/2+(w-1)/2 := by
    rw [argSum,eval_add,eval_mul,eval_C,eval_X,eval_C]
    linear_combination -h₁/2
  have hp : (argProd (z/2)).eval ((t-1)/2) = (v-1)/2*((w-1)/2) := by
    rw [argProd,eval_pow,eval_sub,eval_X,eval_C]
    linear_combination h₁/4-h₂/4
  have hn : (v-1)/2 ≠ (w-1)/2 := by intro h;apply hne;linear_combination 2*h
  rw [site_eval hs hp hn,store_q hm hd,store_r q hr,undo_eval,undo_eval,undo_eval,undo_eval,
    amplitude,show 2*n = n*2 by omega,pow_mul]
  have hv := sub_ne_zero.mpr hne
  rw [show (v-1)/2-(w-1)/2=(v-w)/2 by ring]
  field_simp
  ring

def prescribed (θ : FcSite n) (t : ℂ) :=
  2^(2*n) * (∏ i, (X-C (s (θ i)))).eval ((t-1)/2)

theorem interpolate {ι : Type} [Fintype ι] (hi : Fintype.card ι = 2*n)
    (t : ι → ℂ) (ht : Function.Injective t)
    {z : ℂ} {θ : FcSite n} (hm : q.Monic) (hd : q.natDegree = n) (hr : r.degree < n)
    (h : ∀ i, ∃ v w : ℂ, v+w=z*t i ∧ v*w=(t i)^2+z^2/4-1 ∧ v ≠ w ∧
      amplitude (t i) v w q r = prescribed θ (t i)) :
    mapCoeff n (z/2) (storeAt n q r) = fcSiteCoordinates n θ := by
  classical
  let x (i : ι) := (t i-1)/2
  have hx : Function.Injective x := by
    intro i j e
    unfold x at e
    apply ht
    linear_combination 2*e
  obtain ⟨hs,hdeg⟩ := site_leading n (z/2) (storeAt n q r)
  rw [(fcSiteCoordinates_iff n θ _ _)]
  change _ = nodal univ (fun i => s (θ i))
  refine eq_of_degree_le_of_eval_index_eq univ hx.injOn ?_ ?_ (hs.trans nodal_monic.symm) ?_
  · rw [degree_eq_natDegree hs.ne_zero,hdeg,card_univ,hi,two_mul]
  · rw [degree_nodal,card_univ,Fintype.card_fin,degree_eq_natDegree hs.ne_zero,hdeg,two_mul]
  intro i _
  obtain ⟨v,w,h₁,h₂,hn,he⟩ := h i
  apply mul_left_cancel₀ (pow_ne_zero (2*n) (show (2:ℂ) ≠ 0 by norm_num))
  exact (scaled_site hm hd hr h₁ h₂ hn).trans he

end XXZ.Step60.Free.Lifting
end
end
section
-- PhaseThreeFreePack

/-! Step 60, free point §2. The four unknown polynomials are
D, P, R and U, with a complementary contribution V to T.
Use V = Vlow + D(v) v V1(v²), including the cases a=0 or b=0.
Throughout this section a+2b=n. -/
noncomputable section
open Polynomial Filter Finset Lagrange
open scoped Topology
namespace XXZ.Step60.Free.Lifting
open Step37 Step37.FcWronskian Physical

abbrev Low (a : ℕ) := Fin a → ℂ
abbrev Data (a b : ℕ) := Low a × (Index b → ℂ)
abbrev Extra (a b : ℕ) := Low a × Low b × Low b
abbrev Variables (a b : ℕ) := Data a b × Extra a b

variable {a b n : ℕ}

def head (d : Low a) := input a 1 d
def tail (d : Low a) := input a 0 d

theorem head_monic (d : Low a) : (head d).Monic ∧ (head d).natDegree = a :=
  Q_leading a (Sum.elim d 0)

theorem tail_deg (d : Low a) : (tail d).degree < a :=
  T_degree_lt a (Sum.elim 0 d)

theorem head_coeff {D : ℂ[X]} (hm : D.Monic) (hd : D.natDegree = a) :
    head (fun i : Fin a => D.coeff i.val) = D := by
  ext k
  unfold head
  rcases lt_trichotomy k a with hk|hk|hk
  · let j : Fin a := ⟨k,hk⟩
    rw [input_low _ _ _ j]
  · subst k
    rw [input_top,←hd,coeff_natDegree,hm.leadingCoeff]
  rw [input_high _ _ _ _ hk,coeff_eq_zero_of_natDegree_lt (by rwa [hd])]

def V (d : Low a) (e : Extra a b) :=
  tail e.1 + head d * (X * (tail e.2.1).comp (X^2))

def q (z : ℂ) (w : Variables a b) :=
  head w.1.1 * ((Q b w.1.2).comp (X^2) + C z * (X * (tail w.2.2.2).comp (X^2)))

def r (z : ℂ) (w : Variables a b) :=
  C (z⁻¹) * (head w.1.1 * (T b w.1.2).comp (X^2)) + V w.1.1 w.2

theorem q_zero (w : Variables a b) :
    q 0 w = head w.1.1 * (Q b w.1.2).comp (X^2) := by simp [q]

private theorem parity_deg {p : ℂ[X]} (h : p.degree < b) :
    (p.comp (X^2)).degree < ↑(2*b) ∧ (X * p.comp (X^2)).degree < ↑(2*b) := by
  by_cases hp : p = 0
  · rw [hp,zero_comp,mul_zero,degree_zero]
    exact ⟨WithBot.bot_lt_coe _,WithBot.bot_lt_coe _⟩
  rw [degree_eq_natDegree hp] at h
  have hb : p.natDegree < b := by exact_mod_cast h
  constructor
  · refine degree_le_natDegree.trans_lt ?_
    rw [natDegree_comp,natDegree_X_pow]
    exact_mod_cast (by omega : p.natDegree * 2 < 2*b)
  refine degree_le_natDegree.trans_lt ?_
  apply lt_of_le_of_lt (WithBot.coe_le_coe.mpr natDegree_mul_le)
  rw [natDegree_X,natDegree_comp,natDegree_X_pow]
  exact WithBot.coe_lt_coe.mpr (by omega : 1 + p.natDegree * 2 < 2*b)

private theorem scale_lt {p : ℂ[X]} (h : p.degree < n) (c : ℂ) :
    (C c * p).degree < n := by
  by_cases hc : c = 0
  · simp [hc]
  rwa [degree_C_mul hc]

private theorem head_lt {p : ℂ[X]} (d : Low a) (h : p.degree < ↑(2*b)) :
    (head d * p).degree < ↑(a+2*b) := by
  by_cases hp : p = 0
  · rw [hp,mul_zero,degree_zero]
    exact WithBot.bot_lt_coe _
  rw [degree_eq_natDegree hp] at h
  have hi : p.natDegree < 2*b := by exact_mod_cast h
  refine degree_le_natDegree.trans_lt ?_
  rw [natDegree_mul (head_monic d).1.ne_zero hp,(head_monic d).2]
  exact_mod_cast Nat.add_lt_add_left hi a

theorem q_monic (z : ℂ) (w : Variables a b) :
    (q z w).Monic ∧ (q z w).natDegree = a+2*b := by
  let F := (Q b w.1.2).comp (X^2)
  let G := C z * (X * (tail w.2.2.2).comp (X^2))
  have hf : F.Monic := by
    rw [Monic,leadingCoeff_comp (by simp : (X^2 : ℂ[X]).natDegree ≠ 0),
      (Q_leading _ _).1.leadingCoeff,leadingCoeff_X_pow,one_pow,one_mul]
  have hd : F.natDegree = 2*b := by
    rw [natDegree_comp,natDegree_X_pow,(Q_leading _ _).2,Nat.mul_comm]
  have hg : G.degree < F.degree := by
    rw [degree_eq_natDegree hf.ne_zero,hd]
    exact scale_lt (parity_deg (tail_deg _)).2 _
  refine ⟨(head_monic _).1.mul (hf.add_of_left hg),?_⟩
  change (head w.1.1 * (F+G)).natDegree = _
  rw [natDegree_mul (head_monic _).1.ne_zero (hf.add_of_left hg).ne_zero,
    (head_monic _).2,natDegree_add_eq_left_of_degree_lt hg,hd]

theorem r_degree (z : ℂ) (w : Variables a b) : (r z w).degree < ↑(a+2*b) := by
  refine (degree_add_le _ _).trans_lt ?_
  refine max_lt (scale_lt (head_lt _ (parity_deg (T_degree_lt _ _)).1) _) ?_
  refine (degree_add_le _ _).trans_lt ?_
  exact max_lt ((tail_deg _).trans_le (by exact_mod_cast Nat.le_add_right a (2*b)))
    (head_lt _ (parity_deg (tail_deg _)).2)

end XXZ.Step60.Free.Lifting
end
end
section
-- PhaseThreeFreeHorner

/-! A first divided difference in the variables v²,w² makes
the apparent X⁻¹ term of (3) regular. Compute it by the same
recurrence as the polynomial in FcWronskian.input. -/
noncomputable section
open Polynomial Filter Finset Lagrange
open scoped Topology
namespace XXZ.Step60.Free.Lifting
open Step37 Step37.FcWronskian

def quotient : (m : ℕ) → ℂ → Low m → ℂ → ℂ → ℂ
  | 0, _, _, _, _ => 0
  | m+1, a, d, t, u => (input m a (fun i => d i.succ)).eval t +
    u * quotient m a (fun i => d i.succ) t u

theorem quotient_mul (m : ℕ) (a : ℂ) (d : Low m) (t u : ℂ) :
    quotient m a d t u * (t-u) = (input m a d).eval t - (input m a d).eval u := by
  induction m with
  | zero => simp [input,quotient]
  | succ m ih =>
    simp only [quotient,input,eval_add,eval_mul,eval_C,eval_X]
    linear_combination u*ih (fun i => d i.succ)

theorem quotient_diag (m : ℕ) (a : ℂ) (d : Low m) (t : ℂ) :
    quotient m a d t t = (derivative (input m a d)).eval t := by
  induction m with
  | zero => simp [input,quotient]
  | succ m ih =>
    simp only [quotient,input,map_add,derivative_mul,derivative_X,derivative_C,
      one_mul,add_zero,eval_add,eval_mul,eval_X,ih]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {y : E}

theorem analytic_coord {ι : Type} [Fintype ι] {d : E → ι → ℂ}
    (hd : AnalyticAt ℂ d y) (i : ι) : AnalyticAt ℂ (fun z => d z i) y :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt _).comp hd

theorem analytic_input (m : ℕ) (a : ℂ) {d : E → Low m} {v : E → ℂ}
    (hd : ∀ i, AnalyticAt ℂ (fun z => d z i) y) (hv : AnalyticAt ℂ v y) :
    AnalyticAt ℂ (fun z => (input m a (d z)).eval (v z)) y := by
  induction m with
  | zero => simp only [input,eval_C];exact analyticAt_const
  | succ m ih =>
    simp only [input,eval_add,eval_mul,eval_C,eval_X]
    exact (hv.mul (ih (d := fun z => d z ∘ Fin.succ) (fun i => hd i.succ))).add (hd 0)

theorem analytic_quotient (m : ℕ) (a : ℂ) {d : E → Low m} {v u : E → ℂ}
    (hd : ∀ i, AnalyticAt ℂ (fun z => d z i) y) (hv : AnalyticAt ℂ v y)
    (hu : AnalyticAt ℂ u y) :
    AnalyticAt ℂ (fun z => quotient m a (d z) (v z) (u z)) y := by
  induction m with
  | zero => exact analyticAt_const
  | succ m ih =>
    let e (z) := d z ∘ Fin.succ
    have he (i) : AnalyticAt ℂ (fun z => e z i) y := hd i.succ
    exact (analytic_input m a he hv).add (hu.mul (ih he))

variable {b : ℕ}

def W (x : Index b → ℂ) (t u : ℂ) :=
  quotient b 0 (x ∘ Sum.inr) t u * (Q b x).eval u -
  quotient b 1 (x ∘ Sum.inl) t u * (T b x).eval u

theorem W_mul (x : Index b → ℂ) (t u : ℂ) :
    W x t u * (t-u) =
      (T b x).eval t * (Q b x).eval u - (T b x).eval u * (Q b x).eval t := by
  unfold W Q T
  linear_combination (input b 1 (x ∘ Sum.inl)).eval u * quotient_mul b 0 (x ∘ Sum.inr) t u -
    (input b 0 (x ∘ Sum.inr)).eval u * quotient_mul b 1 (x ∘ Sum.inl) t u

theorem W_diag (x : Index b → ℂ) (t : ℂ) :
    W x t t = (wronskian (Q b x) (T b x)).eval t := by
  rw [W,quotient_diag,quotient_diag,wronskian,eval_sub,eval_mul,eval_mul]
  unfold Q T
  ring

theorem analytic_W {x : E → Index b → ℂ} {v u : E → ℂ}
    (hx : AnalyticAt ℂ x y) (hv : AnalyticAt ℂ v y) (hu : AnalyticAt ℂ u y) :
    AnalyticAt ℂ (fun z => W (x z) (v z) (u z)) y := by
  have hl (i) : AnalyticAt ℂ (fun z => (x z ∘ Sum.inl) i) y := analytic_coord hx _
  have hr (i) : AnalyticAt ℂ (fun z => (x z ∘ Sum.inr) i) y := analytic_coord hx _
  exact ((analytic_quotient b 0 hr hv hu).mul (analytic_input b 1 hl hu)).sub
    ((analytic_quotient b 1 hl hv hu).mul (analytic_input b 0 hr hu))

end XXZ.Step60.Free.Lifting
end
end
section
-- PhaseThreeFreeRegular

/-! Step 60, free point §2. Substitution in (3) after the
cancellation v²−w² = X t (v−w). The denominator v−w stays
nonzero near each prescribed pair. -/
noncomputable section
open Polynomial Filter Finset Lagrange
open scoped Topology
namespace XXZ.Step60.Free.Lifting
open Step37 Step37.FcWronskian
variable {a b : ℕ}

def regular (z t v w : ℂ) (y : Variables a b) :=
  let d := head y.1.1
  let u := tail y.2.2.2
  let r₀ := T b y.1.2
  let m := V y.1.1 y.2
  (q z y).eval v * (q z y).eval w + (1+t) *
    ((d.eval v * d.eval w *
      ((v-w) * t * W y.1.2 (v^2) (w^2) +
        r₀.eval (v^2) * w * u.eval (w^2) - r₀.eval (w^2) * v * u.eval (v^2)) +
      m.eval v * (q z y).eval w - m.eval w * (q z y).eval v) / (v-w))

theorem regular_eq {z t v w : ℂ} (hz : z ≠ 0) (hv : v+w=z*t) (y : Variables a b) :
    regular z t v w y = amplitude t v w (q z y) (r z y) := by
  have h := W_mul y.1.2 (v^2) (w^2)
  rw [show v^2-w^2 = z*t*(v-w) by rw [←hv];ring] at h
  unfold amplitude regular
  dsimp only
  congr 3
  simp only [q,r,eval_add,eval_mul,eval_comp,eval_pow,eval_C,eval_X]
  field_simp
  linear_combination (head y.1.1).eval v * (head y.1.1).eval w * h

def E (d : Low a) (v : ℂ) := (head d).eval v * (head d).eval (-v)

def B (d : Low a) (e : Extra a b) (v : ℂ) :=
  ((V d e).eval v * (head d).eval (-v) - (V d e).eval (-v) * (head d).eval v) / (2*v)

def part (d : Data a b) (e : Extra a b) (v : ℂ) :=
  (Q b d.2).eval (v^2) * B d.1 e v -
    E d.1 v * (T b d.2).eval (v^2) * (tail e.2.2).eval (v^2)

def fixed (t v : ℂ) (y : Variables a b) :=
  E y.1.1 v * (Q b y.1.2).eval (v^2)^2 + (1+t) *
    (E y.1.1 v * t * W y.1.2 (v^2) (v^2) + part y.1 y.2 v)

theorem regular_zero (t v : ℂ) (hv : v ≠ 0) (y : Variables a b) :
    regular 0 t v (-v) y = fixed t v y := by
  simp only [regular,q_zero,fixed,part,E,B,eval_mul,eval_comp,eval_pow,eval_X,neg_sq,
    show v- -v = 2*v by ring]
  field_simp
  ring

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] {s : A}
  {y : A → Variables a b} {v w z : A → ℂ}

section
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] {f : A → F × G}

theorem afst (h : AnalyticAt ℂ f s) : AnalyticAt ℂ (fun p => (f p).1) s :=
  analyticAt_fst.comp h

theorem asnd (h : AnalyticAt ℂ f s) : AnalyticAt ℂ (fun p => (f p).2) s :=
  analyticAt_snd.comp h

end

theorem analytic_V (hy : AnalyticAt ℂ y s) (hv : AnalyticAt ℂ v s) :
    AnalyticAt ℂ (fun p => (V (y p).1.1 (y p).2).eval (v p)) s := by
  simp only [V,head,tail,eval_add,eval_mul,eval_X,eval_comp,eval_pow]
  exact (analytic_input _ _ (analytic_coord (afst (asnd hy))) hv).add
    ((analytic_input _ _ (analytic_coord (afst (afst hy))) hv).mul
      (hv.mul (analytic_input _ _ (analytic_coord (afst (asnd (asnd hy)))) (hv.pow 2))))

theorem analytic_q (hy : AnalyticAt ℂ y s) (hz : AnalyticAt ℂ z s) (hv : AnalyticAt ℂ v s) :
    AnalyticAt ℂ (fun p => (q (z p) (y p)).eval (v p)) s := by
  simp only [q,head,tail,eval_add,eval_mul,eval_X,eval_comp,eval_pow,eval_C,Q]
  exact (analytic_input _ _ (analytic_coord (afst (afst hy))) hv).mul
    ((analytic_input _ _ (d := fun p => (y p).1.2 ∘ Sum.inl)
      (fun i => analytic_coord (asnd (afst hy)) (.inl i)) (hv.pow 2)).add
      (hz.mul (hv.mul (analytic_input _ _ (analytic_coord (asnd (asnd (asnd hy)))) (hv.pow 2)))))

theorem analytic_regular (t : ℂ) (hy : AnalyticAt ℂ y s) (hz : AnalyticAt ℂ z s)
    (hv : AnalyticAt ℂ v s) (hw : AnalyticAt ℂ w s) (hn : v s ≠ w s) :
    AnalyticAt ℂ (fun p => regular (z p) t (v p) (w p) (y p)) s := by
  have hq := analytic_q hy hz hv
  have hr := analytic_q hy hz hw
  have hd := (analytic_input a 1 (analytic_coord (afst (afst hy))) hv).mul
    (analytic_input a 1 (analytic_coord (afst (afst hy))) hw)
  have h₁ := ((hv.sub hw).mul (analyticAt_const (v := t))).mul
    (analytic_W (asnd (afst hy)) (hv.pow 2) (hw.pow 2))
  have hT {u : A → ℂ} (hu : AnalyticAt ℂ u s) :
      AnalyticAt ℂ (fun p => (T b (y p).1.2).eval ((u p)^2)) s :=
    analytic_input _ _ (d := fun p => (y p).1.2 ∘ Sum.inr)
      (fun i => analytic_coord (asnd (afst hy)) (.inr i)) (hu.pow 2)
  have h₂ := ((hT hv).mul hw).mul (analytic_input b 0 (analytic_coord (asnd (asnd (asnd hy)))) (hw.pow 2))
  have h₃ := ((hT hw).mul hv).mul (analytic_input b 0 (analytic_coord (asnd (asnd (asnd hy)))) (hv.pow 2))
  have h₄ := ((hd.mul ((h₁.add h₂).sub h₃)).add ((analytic_V hy hv).mul hr)).sub
    ((analytic_V hy hw).mul hq)
  exact (hq.mul hr).add ((analyticAt_const (v := 1+t)).mul
    (h₄.div (hv.sub hw) (sub_ne_zero.mpr hn)))

end XXZ.Step60.Free.Lifting
end
end
section
-- PhaseThreeFreeArguments

/-! The arguments in (3) solve the quadratic for v₊ and v₋.
At X=0, choose the root w at both t and −t. The implicit
function theorem applies since the derivative is 2w. -/
noncomputable section
open Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step60.Free.Lifting

structure Argument (t w : ℂ) where
  v : ℂ → ℂ
  base : v 0 = w
  analytic : AnalyticAt ℂ v 0
  equation : ∀ᶠ z in 𝓝 0, v z * (z*t-v z) = t^2+z^2/4-1
  nonzero : w ≠ 0

namespace Argument
variable {a b : ℕ} {t w : ℂ}

theorem exists_of_ne (hw : w ≠ 0) (ht : w^2 = 1-t^2) : Nonempty (Argument t w) := by
  let g (p : ℂ × ℂ) := p.2 * (p.1*t-p.2) - (t^2+p.1^2/4-1)
  have ha : AnalyticAt ℂ g (0,w) := (analyticAt_snd.mul
    ((analyticAt_fst.mul analyticAt_const).sub analyticAt_snd)).sub
      ((analyticAt_const.add ((analyticAt_fst.pow 2).div_const)).sub analyticAt_const)
  have hd : HasDerivAt (fun z : ℂ => g (0,z)) (-(2*w)) w := by
    have h := (((hasDerivAt_id' w).pow 2).neg).sub_const (t^2-1)
    convert h using 1
    · funext z;simp only [g,Pi.neg_apply,Pi.pow_apply];ring
    · ring
  have he : fderiv ℂ g (0,w) (0,1) = -(2*w) :=
    (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => ((0:ℂ),z)) w
      ((hasDerivAt_const w (0:ℂ)).prodMk (hasDerivAt_id w))).unique hd
  have hg : g (0,w) = 0 := by unfold g;linear_combination -ht
  obtain ⟨v,hv,h₀,hr,_⟩ := exists_analytic_implicit_simple_root ha hg
    (he ▸ neg_ne_zero.mpr (mul_ne_zero two_ne_zero hw))
  exact ⟨⟨v,h₀,hv,hr.mono (fun _ h => sub_eq_zero.mp h),hw⟩⟩

variable (p : Argument t w)

def other (z : ℂ) := z*t - p.v z

theorem different : p.v 0 ≠ p.other 0 := by
  rw [other,p.base,zero_mul,zero_sub]
  intro he
  apply p.nonzero
  linear_combination he/2

theorem analytic_other : AnalyticAt ℂ p.other 0 :=
  (analyticAt_id.mul analyticAt_const).sub p.analytic

def value (y : ℂ × Variables a b) := regular y.1 t (p.v y.1) (p.other y.1) y.2

theorem analytic_value (y : Variables a b) : AnalyticAt ℂ p.value (0,y) := by
  have hv : AnalyticAt ℂ (fun a : ℂ × Variables _ _ => p.v a.1) (0,y) :=
    AnalyticAt.fun_comp_of_eq (g := p.v) (f := Prod.fst) p.analytic analyticAt_fst rfl
  have hw : AnalyticAt ℂ (fun a : ℂ × Variables _ _ => p.other a.1) (0,y) :=
    AnalyticAt.fun_comp_of_eq (g := p.other) (f := Prod.fst) p.analytic_other analyticAt_fst rfl
  exact analytic_regular t analyticAt_snd analyticAt_fst hv hw p.different

theorem at_zero (y : Variables a b) : p.value (0,y) = fixed t w y := by
  rw [value,other,p.base,zero_mul,zero_sub,regular_zero _ _ p.nonzero]

theorem near :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ y : Variables a b,
      p.v z + p.other z = z*t ∧ p.v z * p.other z = t^2+z^2/4-1 ∧
        p.v z ≠ p.other z ∧ p.value (z,y) = amplitude t (p.v z) (p.other z) (q z y) (r z y) := by
  have hd := (p.analytic.continuousAt.sub p.analytic_other.continuousAt).eventually_ne
    (sub_ne_zero.mpr p.different)
  filter_upwards [self_mem_nhdsWithin,p.equation.filter_mono nhdsWithin_le_nhds,
    hd.filter_mono nhdsWithin_le_nhds] with z hz he hn
  intro y
  have hs : p.v z + p.other z = z*t := by unfold other;ring
  exact ⟨hs,he,sub_ne_zero.mp hn,regular_eq (show z ≠ 0 from hz) hs y⟩

end Argument
end XXZ.Step60.Free.Lifting
end
end
section
-- PhaseThreeFreeSampling

/-! Step 60, free point §2. Apply the linear combinations giving
H and (c(t)−c(−t))/(2t) at n independent squares. The latter
combination is affine in the n remaining coefficients. -/
noncomputable section
open Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step60.Free.Lifting
open Step37 Step37.FcWronskian
variable {a b n : ℕ}

def hpart (t c d : ℂ) := ((1+t)*d-(1-t)*c)/(2*t)
def kpart (t c d : ℂ) := (c-d)/(2*t)

theorem parts {t c d u v : ℂ} (ht : t ≠ 0)
    (h : hpart t c d = hpart t u v) (k : kpart t c d = kpart t u v) :
    c = u ∧ d = v := by
  have hn := mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) ht
  have hh := (div_left_inj₀ hn).mp h
  have hk := (div_left_inj₀ hn).mp k
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination hh+(1+t)*hk
  · apply mul_left_cancel₀ hn
    linear_combination hh+(1-t)*hk

structure Nodes (n : ℕ) where
  w : Fin n → ℂ
  t : Fin n → ℂ
  nw : ∀ i, w i ≠ 0
  nt : ∀ i, t i ≠ 0
  rel : ∀ i, (w i)^2 = 1-(t i)^2
  distinct : Function.Injective (fun i => (w i)^2)

namespace Nodes
variable (g : Nodes n)

def x (i : Fin n) := (g.w i)^2
def plus (i : Fin n) := Classical.choice (Argument.exists_of_ne (g.nw i) (g.rel i))
def minus (i : Fin n) : Argument (-g.t i) (g.w i) :=
  Classical.choice (Argument.exists_of_ne (g.nw i) (by rw [neg_sq,g.rel]))

def point (i : Fin n × Bool) := if i.2 then -g.t i.1 else g.t i.1

theorem point_injective : Function.Injective g.point := by
  have h (i) : (g.point i)^2 = 1-(g.w i.1)^2 := by
    rw [point,g.rel];split <;> ring
  intro i j he
  have hj : i.1 = j.1 := by
    apply g.distinct
    linear_combination (h i)-(h j)-(g.point i+g.point j)*he
  obtain ⟨i,u⟩ := i
  obtain ⟨j,v⟩ := j
  change i = j at hj
  subst j
  cases u <;> cases v <;> try rfl
  · simp only [point,Bool.false_eq_true,ite_false,ite_true] at he
    exact (g.nt i (by linear_combination he/2)).elim
  · simp only [point,Bool.false_eq_true,ite_false,ite_true] at he
    exact (g.nt i (by linear_combination -he/2)).elim

abbrev Values (n : ℕ) := (Fin n → ℂ) × (Fin n → ℂ)

def target (θ : FcSite n) : Values n :=
  (fun i => hpart (g.t i) (prescribed θ (g.t i)) (prescribed θ (-g.t i)),
   fun i => kpart (g.t i) (prescribed θ (g.t i)) (prescribed θ (-g.t i)))

def sample (p : ℂ × Variables a b) : Values n :=
  (fun i => hpart (g.t i) ((g.plus i).value p) ((g.minus i).value p),
   fun i => kpart (g.t i) ((g.plus i).value p) ((g.minus i).value p))

theorem analytic (y : Variables a b) : AnalyticAt ℂ g.sample (0,y) := by
  apply AnalyticAt.prod
  · refine AnalyticAt.pi (f := fun i p =>
      hpart (g.t i) ((g.plus i).value p) ((g.minus i).value p)) (fun i => ?_)
    exact ((analyticAt_const.mul ((g.minus i).analytic_value y)).sub
      (analyticAt_const.mul ((g.plus i).analytic_value y))).div_const
  refine AnalyticAt.pi (f := fun i p =>
      kpart (g.t i) ((g.plus i).value p) ((g.minus i).value p)) (fun i => ?_)
  exact (((g.plus i).analytic_value y).sub ((g.minus i).analytic_value y)).div_const

def H (d : Data a b) (i : Fin n) :=
  E d.1 (g.w i) * ((Q b d.2).eval (g.x i)^2 - g.x i * W d.2 (g.x i) (g.x i))

def K (d : Data a b) (e : Extra a b) (i : Fin n) :=
  E d.1 (g.w i) * W d.2 (g.x i) (g.x i) + part d e (g.w i)

theorem base (y : Variables a b) : g.sample (0,y) = (g.H y.1,g.K y.1 y.2) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [sample,Argument.at_zero,hpart,fixed,H,x]
    have hn := g.nt i
    field_simp
    linear_combination 2*g.t i * E y.1.1 (g.w i) *
      W y.1.2 (g.w i^2) (g.w i^2) * g.rel i
  · simp only [sample,Argument.at_zero,kpart,fixed,K,x]
    have hn := g.nt i
    field_simp
    ring

theorem realizes (hsize : a+2*b = n) (θ : FcSite n) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ y : Variables a b, g.sample (z,y) = g.target θ →
      mapCoeff n (z/2) (storeAt n (q z y) (r z y)) = fcSiteCoordinates n θ := by
  filter_upwards [eventually_all.mpr (fun i => (g.plus i).near (a := a) (b := b)),
    eventually_all.mpr (fun i => (g.minus i).near (a := a) (b := b))]
    with z hp hm
  intro y hy
  refine interpolate (by simp [mul_comm] : Fintype.card (Fin n × Bool) = 2*n)
    g.point g.point_injective (q_monic z y).1 ((q_monic z y).2.trans hsize)
    (by rw [←hsize];exact r_degree z y) ?_
  rintro ⟨i,s⟩
  have hi := parts (g.nt i) (congrFun (congrArg Prod.fst hy) i) (congrFun (congrArg Prod.snd hy) i)
  cases s
  · obtain ⟨h₁,h₂,hn,he⟩ := hp i y
    exact ⟨_,_,h₁,h₂,hn,he.symm.trans hi.1⟩
  obtain ⟨h₁,h₂,hn,he⟩ := hm i y
  exact ⟨_,_,h₁,h₂,hn,he.symm.trans hi.2⟩

end Nodes
end XXZ.Step60.Free.Lifting
end
end
section
-- PhaseThreeFreeImplicit

/-! Apply the implicit function theorem to the sampled equations.
We need a tangent kernel computation only at X=0. Transform
the resulting branch back to FcWronskian coordinates with no
condition on the companion at the origin. -/
noncomputable section
open Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step60.Free.Lifting
open Step37 Step37.FcWronskian Physical

section
variable {A F : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem line (x v : A) : HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
  simpa using! (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x)

theorem implicit_curve [FiniteDimensional ℂ A] [FiniteDimensional ℂ F]
    {f : ℂ × A → F} {x : A} (ha : AnalyticAt ℂ f (0,x))
    (hd : Module.finrank ℂ A = Module.finrank ℂ F)
    (hi : ∀ v : A, HasDerivAt (fun z : ℂ => f (0,x + z • v)) 0 0 → v = 0) :
    ∃ y : ℂ → A, y 0 = x ∧ DifferentiableAt ℂ y 0 ∧
      ∀ᶠ z in 𝓝 0, f (z,y z) = f (0,x) := by
  let D := fderiv ℂ f (0,x) ∘L ContinuousLinearMap.inr ℂ ℂ A
  have ht := ha.hasStrictFDerivAt
  have hj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    have hc := (hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (line x v)
    apply hi
    have h₀ : fderiv ℂ f (0,x) (0,v) = 0 := hv
    have hp := ht.hasFDerivAt
    rw [←show ((0:ℂ),x + (0:ℂ) • v) = (0,x) by simp] at hp
    have hv' := hp.comp_hasDerivAt (f := fun z : ℂ => ((0:ℂ),x + z • v)) 0 hc
    simpa only [zero_smul,add_zero,h₀] using! hv'
  have hbij : Function.Bijective D.toLinearMap :=
    ⟨hj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hj⟩
  have hD : D.IsInvertible :=
    ⟨(LinearEquiv.ofBijective D.toLinearMap hbij).toContinuousLinearEquiv,rfl⟩
  exact ⟨ht.implicitFunctionOfProdDomain hD,
    (ht.eventually_apply_eq_iff_implicitFunctionOfProdDomain hD).self_of_nhds.mp rfl,
    (ht.hasStrictFDerivAt_implicitFunctionOfProdDomain hD).hasFDerivAt.differentiableAt,
    ht.eventually_apply_implicitFunctionOfProdDomain hD⟩

end

theorem coeff_diff {p : ℂ → ℂ[X]} (m : ℕ) (hd : ∀ z, (p z).natDegree ≤ m)
    (he : ∀ t, DifferentiableAt ℂ (fun z => (p z).eval t) 0) (i : ℕ) :
    DifferentiableAt ℂ (fun z => (p z).coeff i) 0 := by
  let a (j : Fin (m+1)) := (j.val : ℂ)
  have ha : Function.Injective a := by
    intro j k h
    exact Fin.ext (Nat.cast_injective (R := ℂ) h)
  have hp (z : ℂ) : p z = Lagrange.interpolate univ a (fun j => (p z).eval (a j)) := by
    apply Lagrange.eq_interpolate ha.injOn
    refine degree_le_natDegree.trans_lt ?_
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le (hd z)
  have hs (z) : (p z).coeff i = ∑ j, (p z).eval (a j) *
      (Lagrange.basis univ a j).coeff i := by
    conv_lhs => rw [hp z]
    simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul]
  simp only [hs]
  exact DifferentiableAt.fun_sum fun j _ => (he (a j)).mul_const _

variable {a b n : ℕ}

theorem store_diff {y : ℂ → Variables a b} (hy : DifferentiableAt ℂ y 0) (i : Fin n) :
    DifferentiableAt ℂ (fun z => storeAt n (q z (y z)) (r z (y z)) (.inl i)) 0 := by
  change DifferentiableAt ℂ (fun z => (undo n (q z (y z))).coeff i.val) 0
  refine coeff_diff (a+2*b) (fun z => by rw [undo_degree,(q_monic z (y z)).2]) ?_ i.val
  intro t
  simp only [undo,eval_mul,eval_C,eval_comp,eval_add,eval_one,eval_X]
  have h : AnalyticAt ℂ (fun u : ℂ × Variables a b => (q u.1 u.2).eval (t*2+1)) (0,y 0) :=
    analytic_q analyticAt_snd analyticAt_fst analyticAt_const
  exact (h.differentiableAt.comp 0 (differentiableAt_id.prodMk hy)).const_mul _

namespace Nodes

theorem dim (h : a+2*b = n) :
    Module.finrank ℂ (Variables a b) = Module.finrank ℂ (Values n) := by
  simp [Variables,Values,Data,Extra,Low,Index,Module.finrank_prod]
  omega

theorem lift_of_kernel (g : Nodes n) (hsize : a+2*b = n) (θ : FcSite n)
    {D P : ℂ[X]} (y : Variables a b) (hc : q 0 y = D * P.comp (X^2))
    (he : g.sample (0,y) = g.target θ)
    (hi : ∀ v : Variables a b, HasDerivAt (fun z : ℂ => g.sample (0,y + z • v)) 0 0 → v = 0) :
    Nonempty (Physical.Lift n θ D P) := by
  obtain ⟨v,hv,hd,hh⟩ := implicit_curve (g.analytic y) (dim hsize) hi
  refine ⟨⟨fun z => storeAt n (q z (v z)) (r z (v z)),?_,store_diff hd,?_⟩⟩
  · filter_upwards [hh.filter_mono nhdsWithin_le_nhds,g.realizes hsize θ] with z hz hg
    exact hg _ (hz.trans he)
  rw [hv,store_q (q_monic 0 y).1 ((q_monic 0 y).2.trans hsize),transformed,hc]

end Nodes
end XXZ.Step60.Free.Lifting
end
end
