import XXZ.PhaseFourDetInterior
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! Step 65 §2, X = 2. Algebraic part of the calculation with
Q = UV and T = PV + RU from step60_isotropic (2). All resultants
with monic first argument are insensitive to loss of degree of
the second argument. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step65.Det.Isotropic
open Step37 Step37.FcWronskian Step61.Chart
variable {n m d : ℕ} {F G H U V P R : ℂ[X]}

def res (A B : ℂ[X]) := resultant A B A.natDegree B.natDegree

theorem res_prod (hf : F.Monic) (G : ℂ[X]) : res F G = (F.roots.map G.eval).prod := by
  rw [res,resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),hf.leadingCoeff,one_pow,one_mul]

theorem res_dim (hf : F.Monic) (hm : F.natDegree = m) (hg : G.natDegree ≤ n) :
    resultant F G m n = res F G := by
  rw [←hm,resultant_eq_prod_eval _ _ _ hg (IsAlgClosed.splits _),
    hf.leadingCoeff,one_pow,one_mul,res_prod hf]

theorem res_eq (hf : F.Monic) (h : ∀ x, F.eval x = 0 → G.eval x = H.eval x) :
    res F G = res F H := by
  rw [res_prod hf,res_prod hf]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun x hx => h x ((mem_roots hf.ne_zero).mp hx))

theorem res_factors (hf : F.Monic) (G H : ℂ[X]) : res F (G*H) = res F G * res F H := by
  rw [←res_dim hf rfl natDegree_mul_le]
  exact resultant_mul_right _ _ _ _ le_rfl

theorem res_split (hu : U.Monic) (hv : V.Monic) (P R : ℂ[X]) :
    res (U*V) (P*V+R*U) = res U P * res U V * (res V R * res V U) := by
  rw [res,natDegree_mul hu.ne_zero hv.ne_zero,resultant_mul_left _ _ _ _ le_rfl,
    ←res_factors hu,←res_factors hv]
  apply congrArg₂ (· * ·)
  · exact res_eq hu fun x hx => by simp [hx]
  exact res_eq hv fun x hx => by simp [hx]

def companion (p : ℂ[X]) (d : ℕ) (e : ℂ) :=
  C (e^(d-p.natDegree)) * p.scaleRoots e

theorem res_scale (hf : F.Monic) (hd : G.natDegree ≤ d) (e : ℂ) :
    res (F.scaleRoots e) (companion G d e) = e^(F.natDegree*d) * res F G := by
  have hh : (F.scaleRoots e).Monic := (monic_scaleRoots_iff _).mpr hf
  rw [companion,←res_dim hh rfl (natDegree_C_mul_le _ _),resultant_C_mul_right]
  have he : (e^(d-G.natDegree))^(F.scaleRoots e).natDegree *
      (e^(F.natDegree*G.natDegree)) = e^(F.natDegree*d) := by
    rw [natDegree_scaleRoots,←pow_mul,←pow_add,Nat.mul_comm (d-G.natDegree),
      ←Nat.mul_add,Nat.sub_add_cancel hd]
  rw [resultant_scaleRoots,←mul_assoc,he]
  rfl

def unitPart (n : ℕ) (u p U V R : ℂ[X]) :=
  (-1:ℂ)^n * (res u p * res U V * (res V R * res V U))

theorem det_scale {u p : ℂ[X]} {w : Index n → ℂ} {e : ℂ}
    (hu : u.Monic) (hv : V.Monic) (hp : p.natDegree ≤ d)
    (hQ : Q n w = u.scaleRoots e * V)
    (hT : T n w = companion p d e * V + R*u.scaleRoots e) :
    (B w).det = e^(u.natDegree*d) * unitPart n u p (u.scaleRoots e) V R := by
  have hg : (T n w).natDegree ≤ n := natDegree_le_of_degree_le (T_degree_lt _ _).le
  have hb : (B w).det = (-1:ℂ)^n * resultant (Q n w) (T n w) n n := by
    have he : -T n w = C (-1:ℂ) * T n w := by rw [C_neg,C_1,neg_one_mul]
    rw [B,he]
    exact resultant_C_mul_right _ _ _ _ _
  rw [hb,res_dim (Q_leading n w).1 (Q_leading n w).2 hg,hQ,hT,
    res_split ((monic_scaleRoots_iff _).mpr hu) hv,res_scale hu hp,unitPart]
  ring

/-- The two limiting equations (3), (5) from step60_isotropic.
Only their evaluations are required for the coprimality test. -/
structure Limit (n m : ℕ) (u p V R : ℂ[X]) : Prop where
  large : V^2+(1+X)*(derivative R*V-R*derivative V) = X^(2*(n-m))
  constant : V.eval 0 ≠ 0
  small : ∃ A : ℂ[X], ∀ v : ℂ,
    let F := A*u+C (V.eval 0 ^ 2)*p
    F.eval ((v+1/2)^2)*u.eval ((v-1/2)^2) -
      F.eval ((v-1/2)^2)*u.eval ((v+1/2)^2) = 2*v*(v^2)^(2*n)

variable {u p : ℂ[X]}

theorem Limit.coprime_large (h : Limit n m u p V R) : IsCoprime V R := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro x
  by_contra! hx
  have hv : V.eval x = 0 := by simpa using hx.1
  have hr : R.eval x = 0 := by simpa using hx.2
  have he := congrArg (fun f : ℂ[X] => f.eval x) h.large
  simp only [eval_add,eval_mul,eval_sub,eval_pow,eval_X,hv,hr,mul_zero,zero_mul,
    sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at he
  exact h.constant ((eq_zero_of_pow_eq_zero he.symm) ▸ hv)

theorem Limit.coprime_small (h : Limit n m u p V R) : IsCoprime u p := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro x
  by_contra! hx
  have hu : u.eval x = 0 := by simpa using hx.1
  have hp : p.eval x = 0 := by simpa using hx.2
  obtain ⟨A,hA⟩ := h.small
  have hv (v : ℂ) (he : (v+1/2)^2 = x) : v = 0 := by
    by_contra hn
    have H := hA v
    simp only [he,eval_add,eval_mul,hu,hp,mul_zero,zero_mul,add_zero,sub_zero] at H
    exact mul_ne_zero (mul_ne_zero two_ne_zero hn) (pow_ne_zero _ (pow_ne_zero _ hn)) H.symm
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  have e₁ := hv (y-1/2) (by rw [sub_add_cancel,hy])
  have e₂ := hv (-y-1/2) (by rw [sub_add_cancel,neg_sq,hy])
  apply (one_ne_zero : (1:ℂ) ≠ 0)
  linear_combination -e₁-e₂

theorem Limit.unit_ne (h : Limit n m u p V R) (hu : u.Monic) :
    unitPart n u p (u.scaleRoots 0) V R ≠ 0 := by
  have he : IsCoprime (u.scaleRoots 0) V := by
    rw [scaleRoots_zero,hu.leadingCoeff,one_smul]
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro x
    by_cases hx : x = 0
    · right;simpa [hx] using h.constant
    left;simpa using pow_ne_zero u.natDegree hx
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero (mul_ne_zero (resultant_ne_zero _ _ h.coprime_small)
      (resultant_ne_zero _ _ he)) (mul_ne_zero (resultant_ne_zero _ _ h.coprime_large)
      (resultant_ne_zero _ _ he.symm)))

end XXZ.Step65.Det.Isotropic

end

/-! Fixed Sylvester sizes near the endpoint. The degree of p or
R need not be locally constant. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology
namespace XXZ.Step65.Det.Isotropic
open Step37 Step37.FcWronskian Step61.Chart
variable {n m : ℕ} {u p V R : ℂ → ℂ[X]} {w : ℂ → Index n → ℂ}

def small (u : ℂ → ℂ[X]) (z : ℂ) := (u z).scaleRoots (z^2)

structure Branch (n m : ℕ) (w : ℂ → Index n → ℂ) (u p V R : ℂ → ℂ[X]) : Prop where
  hu : Family u 0
  hp : Family p 0
  hv : Family V 0
  hr : Family R 0
  range : m ≤ n
  size : ∀ᶠ z in 𝓝 (0:ℂ), (u z).IsMonicOfDegree m ∧ (V z).IsMonicOfDegree (n-m) ∧
    (p z).natDegree ≤ m ∧ (R z).natDegree ≤ n-m
  central : Limit n m (u 0) (p 0) (V 0) (R 0)
  eq : ∀ᶠ z in 𝓝[≠] (0:ℂ), Q n (w z) = small u z * V z ∧
    T n (w z) = companion (p z) (2*n-m+1) (z^2) * V z + R z*small u z

theorem analytic_res (hu : Family u 0) (hp : Family p 0)
    (hm : ∀ᶠ z in 𝓝 (0:ℂ), (u z).IsMonicOfDegree m)
    (hn : ∀ᶠ z in 𝓝 (0:ℂ), (p z).natDegree ≤ n) :
    AnalyticAt ℂ (fun z => res (u z) (p z)) 0 := by
  have h : AnalyticAt ℂ (fun z => (sylvester (u z) (p z) m n).det) 0 := by
    apply Step22.analytic_det
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
      split <;> [exact hp.coeff _; exact analyticAt_const]
    | right j =>
      simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
      split <;> [exact hu.coeff _; exact analyticAt_const]
  apply h.congr
  filter_upwards [hm,hn] with z hz he
  exact res_dim hz.2 hz.1 he

theorem Branch.small_family (h : Branch n m w u p V R) : Family (small u) 0 := by
  obtain ⟨b,hb⟩ := h.hu.bounded
  refine ⟨⟨b,fun z => by rw [small,natDegree_scaleRoots];exact hb z⟩,?_⟩
  intro i
  have he : AnalyticAt ℂ (fun z : ℂ => (z^2)^(m-i)) 0 := by fun_prop
  apply ((h.hu.coeff i).mul he).congr
  filter_upwards [h.size] with z hz
  rw [small,coeff_scaleRoots,hz.1.1,Pi.mul_apply]

theorem Branch.order (h : Branch n m w u p V R) :
    meromorphicOrderAt (fun z => (B (w z)).det) 0 =
      (((2*(m*(2*n-m+1)):ℕ):ℤ) : WithTop ℤ) := by
  let f (z : ℂ) := unitPart n (u z) (p z) (small u z) (V z) (R z)
  have hs : ∀ᶠ z in 𝓝 (0:ℂ), (small u z).IsMonicOfDegree m := by
    filter_upwards [h.size] with z hz
    exact ⟨(natDegree_scaleRoots _ _).trans hz.1.1,(monic_scaleRoots_iff _).mpr hz.1.2⟩
  have hv := h.size.mono fun _ hz => hz.2.1
  have hf : AnalyticAt ℂ f 0 :=
    analyticAt_const.mul (((analytic_res h.hu h.hp (h.size.mono fun _ hz => hz.1)
      (h.size.mono fun _ hz => hz.2.2.1)).mul
      (analytic_res h.small_family h.hv hs (hv.mono fun _ hz => hz.1.le))).mul
      ((analytic_res h.hv h.hr hv (h.size.mono fun _ hz => hz.2.2.2)).mul
      (analytic_res h.hv h.small_family hv (hs.mono fun _ hz => hz.1.le))))
  have hn : f 0 ≠ 0 := by
    simpa only [f,small,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      h.central.unit_ne (mem_of_mem_nhds h.size).1.2
  have he : (fun z => (B (w z)).det) =ᶠ[𝓝[≠] (0:ℂ)]
      (id : ℂ → ℂ)^((2*(m*(2*n-m+1)):ℕ):ℤ) * f := by
    filter_upwards [h.eq,h.size.filter_mono nhdsWithin_le_nhds] with z hz hs'
    have hn := h.range
    have h₁ : (p z).natDegree ≤ 2*n-m+1 := hs'.2.2.1.trans (by omega)
    rw [det_scale hs'.1.2 hs'.2.1.2 h₁ hz.1 hz.2,hs'.1.1,Pi.mul_apply,Pi.pow_apply,
      id_eq,zpow_natCast,pow_mul z 2]
    rfl
  exact (PhaseThreeCount.order_local _ meromorphicOrderAt_id hf hn he).2

end XXZ.Step65.Det.Isotropic
