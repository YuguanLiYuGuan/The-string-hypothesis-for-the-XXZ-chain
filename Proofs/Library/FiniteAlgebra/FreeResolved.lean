import XXZ.PhaseThreeFreeData
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.LinearAlgebra.Lagrange
import XXZ.PhaseThreeGlobalFree
import XXZ.PhaseThreeCenterPolynomial
import XXZ.PhaseThreeFreeReduction
section
-- PhaseThreeFreeODE

/-! Step 60, free point §3, equations (4), (6), (7). Write the
cleared differential equation as L(P) = 0. For the second solution
R - P log l, the equivalent polynomial identity is
L(R) = 2 f P' - f' P. We prove it from the Wronskian and L(P) = 0.
At a simple nonzero zero x of f the differentiated equation only
needs *one* polynomial Y with Y(x) nonzero and L(Y), L(Y)' zero
there. If P(x) vanishes, (6) forces P'(x) = 0. The identity for R
then gives the two required zeros, and simplicity forces R(x) ≠ 0.
Thus no nonvanishing assumption on P at any individual node enters
the derivation of (7). -/
noncomputable section
open Polynomial
namespace XXZ.Step60.Free.ODE

def op (f g Y : ℂ[X]) :=
  X * f * derivative (derivative Y) + (f - X * derivative f) * derivative Y + g * Y

def source (f P : ℂ[X]) := 2 * f * derivative P - derivative f * P

structure Solves (f g P R : ℂ[X]) : Prop where
  monic : P.Monic
  lower : R.degree < P.degree
  wr : f = P^2 - X * wronskian P R
  ode : op f g P = 0

variable {f g P R : ℂ[X]}

theorem Solves.second (h : Solves f g P R) : op f g R = source f P := by
  apply mul_left_cancel₀ h.monic.ne_zero
  have hw : X * wronskian P R = P^2 - f := by rw [h.wr];ring
  rw [sq] at hw
  have hd := congrArg (derivative (R := ℂ)) hw
  simp only [map_sub,derivative_mul,derivative_X,
    wronskian] at hd
  have he := h.ode
  unfold op at he
  unfold op source
  unfold wronskian at hw
  simp only [one_mul] at hd
  linear_combination R * he + f * hd - derivative f * hw

/-- At a simple root, the two polynomials cannot vanish together. -/
theorem Solves.second_ne (h : Solves f g P R) (x : ℂ)
    (hs : (derivative f).eval x ≠ 0) (hp : P.eval x = 0) : R.eval x ≠ 0 := by
  intro hr
  apply hs
  rw [h.wr,wronskian,sq]
  simp only [map_sub,derivative_mul,derivative_X,eval_add,eval_mul,eval_sub,hp,hr,
    zero_mul,mul_zero,sub_self,add_zero,zero_add]

private theorem value_relation (x e : ℂ) (hx : x ≠ 0)
    (hf : f.eval x = 0) (hs : (derivative f).eval x ≠ 0)
    (hg : g.eval x = x*e*(derivative f).eval x)
    (Y : ℂ[X]) (hY : (op f g Y).eval x = 0) :
    (derivative Y).eval x = e*Y.eval x := by
  simp only [op,eval_add,eval_mul,eval_X,eval_sub,hf,hg] at hY
  apply mul_left_cancel₀ (mul_ne_zero hx hs)
  linear_combination -hY

theorem Solves.local_solution (h : Solves f g P R) (x e : ℂ) (hx : x ≠ 0)
    (hf : f.eval x = 0) (hs : (derivative f).eval x ≠ 0)
    (hg : g.eval x = x*e*(derivative f).eval x) :
    ∃ Y : ℂ[X], Y.eval x ≠ 0 ∧ (op f g Y).eval x = 0 ∧
      (derivative (op f g Y)).eval x = 0 := by
  by_cases hp : P.eval x = 0
  · have hd := value_relation x e hx hf hs hg P (by rw [h.ode,eval_zero])
    rw [hp,mul_zero] at hd
    refine ⟨R,h.second_ne x hs hp,?_,?_⟩
    · rw [h.second,source]
      simp only [eval_sub,eval_mul,hp,hd,mul_zero,sub_self]
    rw [h.second,source]
    simp only [map_sub,derivative_mul,eval_sub,eval_add,eval_mul,hp,hf,hd,
      zero_mul,mul_zero,add_zero,sub_self]
  exact ⟨P,hp,by rw [h.ode,eval_zero],by rw [h.ode,map_zero,eval_zero]⟩

/-- The local relation used for (7), before dividing by u(x).
Here u = f/(X-x) and v is the sum of the other interpolation terms
after removing their common factor X-x. -/
theorem Solves.local_equation (h : Solves f g P R) (x e : ℂ) (hx : x ≠ 0)
    (u v : ℂ[X]) (hu : u.eval x ≠ 0)
    (hf : f = (X-C x)*u) (hg : g = C (x*e)*u + (X-C x)*v) :
    x * e^2 * u.eval x = x*e*(derivative u).eval x - v.eval x := by
  have hz : f.eval x = 0 := by simp [hf]
  have hf' : (derivative f).eval x = u.eval x := by
    rw [hf,derivative_mul,derivative_X_sub_C]
    simp
  have hf'' : (derivative (derivative f)).eval x = 2*(derivative u).eval x := by
    rw [hf,derivative_mul,derivative_X_sub_C,one_mul,map_add,derivative_mul,
      derivative_X_sub_C]
    simp [two_mul]
  have hg' : g.eval x = x*e*(derivative f).eval x := by simp [hg,hf']
  have hg'' : (derivative g).eval x = x*e*(derivative u).eval x + v.eval x := by
    rw [hg,map_add,derivative_C_mul,derivative_mul,derivative_X_sub_C]
    simp
  have hs : (derivative f).eval x ≠ 0 := hf'.symm ▸ hu
  obtain ⟨Y,hy,hy₀,hy₁⟩ := h.local_solution x e hx hz hs hg'
  have hey := value_relation x e hx hz hs hg' Y hy₀
  simp only [op,map_add,map_sub,derivative_mul,derivative_X,eval_add,eval_sub,eval_mul,
    eval_X,eval_one,hz,hg',hg'',hf',hf'',hey] at hy₁
  apply mul_right_cancel₀ hy
  linear_combination hy₁

end XXZ.Step60.Free.ODE
end
end
section
-- PhaseThreeFreeInterpolation

/-! Step 60, free point §3. The node polynomial f is Lagrange.nodal.
At distinct nonzero nodes, g(l_j) = l_j * ell_j * f'(l_j) with
degree g < card B is precisely the interpolation formula of (6).
All divisions use the distinctness of the nodes, and l_j ≠ 0.
No restriction is placed on P(l_j), including the case P(l_j)=0. -/
noncomputable section
open Polynomial Finset Lagrange
namespace XXZ.Step60.Free.ODE

variable {ι : Type*} [DecidableEq ι] {B : Finset ι} {x e : ι → ℂ}

def interp (B : Finset ι) (x e : ι → ℂ) :=
  ∑ j ∈ B, C (x j * e j) * nodal (B.erase j) x

theorem interp_split (e : ι → ℂ) {j : ι} (hj : j ∈ B) :
    interp B x e = C (x j * e j) * nodal (B.erase j) x +
      (X - C (x j)) * interp (B.erase j) x e := by
  rw [interp, ← add_sum_erase _ _ hj, interp, mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have he : j ∈ B.erase k := mem_erase.mpr ⟨(mem_erase.mp hk).1.symm,hj⟩
  rw [nodal_eq_mul_nodal_erase he,erase_right_comm]
  ring

theorem simple (hi : Function.Injective x) {j : ι} (hj : j ∈ B) :
    (derivative (nodal B x)).eval (x j) ≠ 0 := by
  rw [eval_nodal_derivative_eval_node_eq hj]
  exact eval_nodal_not_at_node fun k hk => hi.ne (mem_erase.mp hk).1.symm

theorem interp_of_eval (hi : Function.Injective x) {g : ℂ[X]}
    (hd : g.degree < B.card)
    (hg : ∀ j ∈ B, g.eval (x j) = x j * e j * (derivative (nodal B x)).eval (x j)) :
    g = interp B x e := by
  rw [Lagrange.eq_interpolate hi.injOn hd,interpolate_apply,interp]
  refine sum_congr rfl fun j hj => ?_
  rw [basis_eq_prod_sub_inv_mul_nodal_div hj, ← nodal_erase_eq_nodal_div hj,
    ← mul_assoc, ← map_mul, nodalWeight_eq_eval_derivative_nodal hj, hg j hj,
    mul_inv_cancel_right₀ (simple hi hj)]

/-- Equation (7), by the local differential equation at each node. -/
theorem Solves.slope {P R : ℂ[X]} (h : Solves (nodal B x) (interp B x e) P R)
    (hi : Function.Injective x) (j : ι) (hj : j ∈ B) (hx : x j ≠ 0) :
    x j * e j ^ 2 = ∑ k ∈ B.erase j, (x j*e j-x k*e k)/(x j-x k) := by
  have hu := simple hi hj
  rw [eval_nodal_derivative_eval_node_eq hj] at hu
  apply mul_right_cancel₀ hu
  rw [h.local_equation (x j) (e j) hx _ (interp (B.erase j) x e) hu
      (nodal_eq_mul_nodal_erase hj) (interp_split _ hj),
    derivative_nodal,interp,eval_finsetSum,eval_finsetSum,mul_sum,
    ← sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have ne : x j - x k ≠ 0 := sub_ne_zero.mpr (hi.ne (mem_erase.mp hk).1.symm)
  rw [eval_mul,eval_C,nodal_eq_mul_nodal_erase hk,eval_mul,eval_sub,eval_X,eval_C,
    ← mul_assoc,div_mul_cancel₀ _ ne,sub_mul]

end XXZ.Step60.Free.ODE
end
end
section
-- PhaseThreeFreeUnique

/-! Step 60, free point §3, recovery from (6) and (4). Instead of
solving the triangular system explicitly, prove the uniqueness needed
for separating the columns. For two solutions P,Q of (6), the
Wronskian of f and X*W(P,Q) vanishes. Since f(0) ≠ 0 and X*W(P,Q)
vanishes at zero, this forces W(P,Q)=0. Equation (4) gives P(0) ≠ 0.
The monic and degree conditions then fix P and R uniquely. -/
noncomputable section
open Polynomial
namespace XXZ.Step60.Free.ODE
variable {f g P R Q S : ℂ[X]}

private theorem wr_zero (hf : f.eval 0 ≠ 0) (hp : P.eval 0 = 0)
    (hw : wronskian f P = 0) : P = 0 := by
  have hd (n : ℕ) : X^(n+1) ∣ P := by
    induction n with
    | zero => rwa [zero_add,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero]
    | succ n ih =>
      obtain ⟨T,hT⟩ := ih
      have ht : f * C (n+1 : ℂ) * T + X * wronskian f T = 0 := by
        apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (R := ℂ)))
        rw [mul_zero,←hw,hT]
        simp only [wronskian,derivative_mul,derivative_X_pow_succ]
        rw [pow_succ]
        ring
      have hz := congrArg (eval (0:ℂ)) ht
      simp only [eval_add,eval_mul,eval_X,eval_C,zero_mul,add_zero,eval_zero] at hz
      have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      have hdT : X ∣ T := by
        rw [X_dvd_iff,coeff_zero_eq_eval_zero]
        exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hf hn)
      rw [hT,pow_succ _ (n+1)]
      exact mul_dvd_mul_left _ hdT
  apply eq_zero_of_dvd_of_degree_lt (hd P.natDegree)
  rw [degree_X_pow]
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))

private theorem proportional (hf : f.eval 0 ≠ 0) (hw : wronskian f P = 0) :
    ∃ r : ℂ, P = C r * f := by
  let r := P.eval 0 / f.eval 0
  refine ⟨r, sub_eq_zero.mp (wr_zero hf ?_ ?_)⟩
  · rw [eval_sub,eval_mul,eval_C,div_mul_cancel₀ _ hf,sub_self]
  rw [wronskian,map_sub,derivative_C_mul]
  unfold wronskian at hw
  linear_combination hw

theorem Solves.unique (h : Solves f g P R) (k : Solves f g Q S) (hf : f.eval 0 ≠ 0) :
    P = Q ∧ R = S := by
  have hp : P.eval 0 ≠ 0 := by
    intro hz
    apply hf
    simp [h.wr,hz]
  have hw : wronskian f (X * wronskian P Q) = 0 := by
    have he := h.ode
    have he' := k.ode
    unfold op at he he'
    simp only [wronskian,derivative_mul,map_sub,derivative_X]
    linear_combination P * he' - Q * he
  have hzero := wr_zero hf (by simp) hw
  obtain ⟨r,hr⟩ := proportional hp ((mul_eq_zero.mp hzero).resolve_left X_ne_zero)
  have h1 := congrArg leadingCoeff hr
  rw [leadingCoeff_mul,leadingCoeff_C,h.monic.leadingCoeff,k.monic.leadingCoeff,mul_one] at h1
  rw [←h1,map_one,one_mul] at hr
  subst Q
  refine ⟨rfl,sub_eq_zero.mp ?_⟩
  have he : wronskian P (R-S) = 0 := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℂ))
    have h₁ := h.wr
    have h₂ := k.wr
    simp only [wronskian,map_sub] at h₁ h₂ ⊢
    linear_combination h₁ - h₂
  obtain ⟨c,hc⟩ := proportional hp he
  have hl := (degree_sub_le R S).trans_lt (max_lt h.lower k.lower)
  by_cases hz : c = 0
  · simp [hc,hz]
  rw [hc,degree_C_mul hz] at hl
  exact (lt_irrefl _ hl).elim

end XXZ.Step60.Free.ODE
end
end
section
-- PhaseThreeFreeNumerator

/-! Step 60, free point §3. This is the displayed numerator in (6).
It gives a polynomial formula at the homogeneous point, including
when P vanishes at a node. The usual value P'/P is used only under
the additional assumption P(l_j) ≠ 0. The degree bound on g follows
from R.degree < P.degree and the Wronskian relation (4). -/
noncomputable section
open Polynomial Lagrange
namespace XXZ.Step60.Free.ODE

def numerator (P R : ℂ[X]) :=
  -X^2 * wronskian (derivative P) (derivative R) +
    2 * X * derivative P ^ 2 - P * derivative P - X * P * derivative (derivative P)

structure Pair (f P R : ℂ[X]) : Prop where
  monic : P.Monic
  lower : R.degree < P.degree
  wr : f = P^2 - X * wronskian P R

def slopeValue (f P R : ℂ[X]) (t : ℂ) :=
  (numerator P R).eval t / (t * (derivative f).eval t)

variable {f P R : ℂ[X]}

theorem Pair.solves (h : Pair f P R) : Solves f (numerator P R) P R where
  monic := h.monic
  lower := h.lower
  wr := h.wr
  ode := by
    rw [h.wr,sq]
    simp only [op,numerator,wronskian,derivative_mul,derivative_X,map_sub]
    ring

private theorem euler_bound (Q : ℂ[X]) : (X * derivative Q).degree ≤ Q.degree := by
  by_cases hd : derivative Q = 0
  · simp [hd]
  have hq : Q ≠ 0 := fun e => hd (by rw [e,map_zero])
  have h := degree_derivative_lt hq
  rw [degree_eq_natDegree hd,degree_eq_natDegree hq] at h
  have h' : (derivative Q).natDegree < Q.natDegree := by exact_mod_cast h
  rw [mul_comm,degree_mul_X,degree_eq_natDegree hd,degree_eq_natDegree hq]
  exact_mod_cast Nat.succ_le_of_lt h'

private theorem mul_degree {A B : ℂ[X]} (hp : P.Monic)
    (ha : A.degree ≤ P.degree) (hb : B.degree < P.degree) :
    (A*B).degree < P.degree + P.degree := by
  refine (degree_mul_le_of_le ha (le_refl _)).trans_lt ?_
  rw [WithBot.add_lt_add_iff_left (degree_ne_bot.mpr hp.ne_zero)]
  exact hb

private theorem add_degree {A B : ℂ[X]} {d : WithBot ℕ}
    (ha : A.degree < d) (hb : B.degree < d) : (A+B).degree < d :=
  (degree_add_le _ _).trans_lt (max_lt ha hb)

private theorem sub_degree {A B : ℂ[X]} {d : WithBot ℕ}
    (ha : A.degree < d) (hb : B.degree < d) : (A-B).degree < d :=
  (degree_sub_le _ _).trans_lt (max_lt ha hb)

theorem Pair.degree (h : Pair f P R) : f.degree = P.degree + P.degree := by
  have hw : (X * wronskian P R).degree < P.degree + P.degree := by
    rw [show X * wronskian P R = P * (X * derivative R) - (X * derivative P) * R by
          unfold wronskian; ring]
    exact sub_degree (mul_degree h.monic le_rfl ((euler_bound _).trans_lt h.lower))
      (mul_degree h.monic (euler_bound _) h.lower)
  rw [h.wr,sq,degree_sub_eq_left_of_degree_lt (by rw [degree_mul (p := P) (q := P)]; exact hw),degree_mul]

theorem Pair.degree_num (h : Pair f P R) : (numerator P R).degree < f.degree := by
  have d := degree_derivative_lt h.monic.ne_zero
  have ep := euler_bound P
  have er := (euler_bound R).trans h.lower.le
  have ep' := (euler_bound (derivative P)).trans_lt d
  have er' := (euler_bound (derivative R)).trans_lt (degree_derivative_le.trans_lt h.lower)
  have a := mul_degree h.monic ep d
  rw [h.degree,show numerator P R =
      ((X * derivative R) * (X * derivative (derivative P)) -
        (X * derivative P) * (X * derivative (derivative R))) +
      ((X * derivative P) * derivative P + (X * derivative P) * derivative P) -
      P * derivative P - P * (X * derivative (derivative P)) by
        unfold numerator wronskian; ring]
  exact sub_degree (sub_degree (add_degree
    (sub_degree (mul_degree h.monic er ep') (mul_degree h.monic ep er')) (add_degree a a))
    (mul_degree h.monic le_rfl d)) (mul_degree h.monic le_rfl ep')

theorem Pair.slopeValue_eq (h : Pair f P R) {t : ℂ} (ht : t ≠ 0)
    (hf : f.eval t = 0) (hs : (derivative f).eval t ≠ 0)
    (hp : P.eval t ≠ 0) : slopeValue f P R t = (derivative P).eval t / P.eval t := by
  have e := congrArg (eval t) h.solves.ode
  simp only [op,eval_add,eval_mul,eval_X,eval_sub,hf,eval_zero] at e
  rw [slopeValue,div_eq_div_iff (mul_ne_zero ht hs) hp]
  linear_combination e

variable {ι : Type*} [DecidableEq ι] {B : Finset ι} {x : ι → ℂ}

theorem Pair.interp_eq (h : Pair (nodal B x) P R)
    (hi : Function.Injective x) (hx : ∀ i, x i ≠ 0) :
    numerator P R = interp B x (fun j => slopeValue (nodal B x) P R (x j)) := by
  have hd := h.degree_num
  rw [degree_nodal] at hd
  refine interp_of_eval hi hd fun j hj => ?_
  rw [slopeValue,mul_comm (x j),mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (hx j) (simple hi hj))]

theorem Pair.slope (h : Pair (nodal B x) P R)
    (hi : Function.Injective x) (hx : ∀ i, x i ≠ 0) (j : ι) (hj : j ∈ B) :
    x j * slopeValue (nodal B x) P R (x j)^2 =
      ∑ k ∈ B.erase j, (x j * slopeValue (nodal B x) P R (x j) -
        x k * slopeValue (nodal B x) P R (x k)) / (x j - x k) := by
  have hs := h.solves
  rw [h.interp_eq hi hx] at hs
  exact hs.slope hi j hj (hx j)

theorem Pair.ext_of_slope {Q S : ℂ[X]} (h : Pair (nodal B x) P R)
    (k : Pair (nodal B x) Q S) (hi : Function.Injective x) (hx : ∀ i, x i ≠ 0)
    (he : ∀ j ∈ B, slopeValue (nodal B x) P R (x j) = slopeValue (nodal B x) Q S (x j)) :
    P = Q ∧ R = S := by
  have hg : numerator P R = numerator Q S := by
    rw [h.interp_eq hi hx,k.interp_eq hi hx,interp,interp]
    exact Finset.sum_congr rfl fun j hj => by rw [he j hj]
  have hs := h.solves
  rw [hg] at hs
  exact hs.unique k.solves (eval_nodal_not_at_node fun i _ => (hx i).symm)

end XXZ.Step60.Free.ODE
end
end
section
-- PhaseThreeFreeUpper

/-! Step 60, free point §§2–4. The signed groups contain binom(2b,b)
columns. For a fixed node polynomial f there are at most this many
distinct pairs solving (4), even if f is exceptional.

Adapt XXZ/FcGenericUpper.lean, independent_restriction and eval_over,
using a basis from PhaseThreeGlobalFree.finite_free. The basis spans
before localization, so the upper bound now holds for every fibre.
Adapt PhaseThreeFibre.general to exhibit surjectivity when the bound
is attained. -/
noncomputable section
open MvPolynomial
namespace XXZ.Step37.WeightedMap

section

variable {S A : Type} [CommRing S] [CommRing A] [Algebra S A]
  [Algebra ℂ S] [Algebra ℂ A] {ι : Type} {m : ℕ}

/-- Distinct algebra homomorphisms extending a fixed character remain
independent on a family that spans after multiplication by b, provided
the character does not kill b. -/
theorem independent_on_spanning_family (v : ι → A) (b : S)
    (hspan : ∀ p : A, b • p ∈ Submodule.span S (Set.range v))
    (ψ : S →ₐ[ℂ] ℂ) (hb : ψ b ≠ 0)
    (φ : Fin m → A →ₐ[ℂ] ℂ) (hφ : Function.Injective φ)
    (he : ∀ a s, φ a (algebraMap S A s) = ψ s) :
    LinearIndependent ℂ (fun a i => φ a (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let L := ∑ a, c a • (φ a).toLinearMap
  have hL (p : A) : L p = ∑ a, c a * φ a p := by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul]
  have hmul (s : S) (p : A) : L (s • p) = ψ s * L p := by
    rw [hL, hL, Algebra.smul_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, he, mul_left_comm]
  have hzero (p : A) (hp : p ∈ Submodule.span S (Set.range v)) : L p = 0 := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨i,rfl⟩ := hp
      rw [hL]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc i
    | zero => exact map_zero L
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul s p _ hp => rw [hmul, hp, mul_zero]
  have h : L = 0 := by
    apply LinearMap.ext
    intro p
    have hbp := hzero _ (hspan p)
    rw [hmul] at hbp
    exact (mul_eq_zero.mp hbp).resolve_left hb
  exact Fintype.linearIndependent_iff.mp
    ((linearIndependent_algHom_toLinearMap ℂ A ℂ).comp φ hφ) c h

end

variable {σ : Type} [Fintype σ] (f : σ → MvPolynomial σ ℂ)
local notation "A" => MvPolynomial σ ℂ

omit [Fintype σ] in
theorem eval_over_fibre (hi : AlgebraicIndependent ℂ f) {x y : σ → ℂ}
    (h : ∀ i, eval x (f i) = y i) (s : ring f) :
    aeval x (algebraMap (ring f) (A) s) = value f hi y s := by
  have he : (aeval (R := ℂ) x).comp (aeval f) = aeval y := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, aeval_eq_eval, h]
  change _ = aeval y (hi.aevalEquiv.symm s)
  rw [← he, AlgHom.comp_apply, ← hi.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]

attribute [local instance] FractionRing.liftAlgebra


private theorem rank_equals (S T : Type) [CommRing S] [IsDomain S] [CommRing T] [IsDomain T]
    [Algebra S T] [Module.IsTorsionFree S T] :
    genericRank S T = Module.finrank S T :=
  IsFractionRing.finrank_eq S (FractionRing S) T (FractionRing T)

theorem free_upper [Module.Finite (ring f) (A)] [Module.Free (ring f) (A)]
    (y : σ → ℂ) (m : ℕ) (x : Fin m → σ → ℂ) (hx : Function.Injective x)
    (he : ∀ a i, eval (x a) (f i) = y i) : m ≤ genericRank (ring f) (A) := by
  classical
  let b := Module.Free.chooseBasis (ring f) (A)
  have hu (p : A) : (1 : ring f) • p ∈ Submodule.span (ring f) (Set.range b) := by
    rw [b.span_eq]
    exact Submodule.mem_top
  have hi := independent f
  have hφ : Function.Injective (fun a => aeval (R := ℂ) (x a)) := by
    intro a a' h
    apply hx
    funext i
    simpa only [aeval_X] using DFunLike.congr_fun h (X i)
  have hli := independent_on_spanning_family b 1 hu (value f hi y) (by simp) _ hφ
    (fun a s => eval_over_fibre f hi (he a) s)
  rw [rank_equals,
    Module.finrank_eq_card_basis b]
  simpa only [Fintype.card_fin, Module.finrank_pi] using hli.fintype_card_le_finrank

omit [Fintype σ] in
theorem general_unique {m n : ℕ} (hm : General f m) (hn : General f n) : m = n := by
  obtain ⟨a,ha,hm⟩ := hm
  obtain ⟨b,hb,hn⟩ := hn
  have he : ∃ y : σ → ℂ, eval y (a*b) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero ha hb (MvPolynomial.funext fun y => (h y).trans (map_zero _).symm)
  obtain ⟨y,hy⟩ := he
  rw [map_mul,mul_ne_zero_iff] at hy
  obtain ⟨e⟩ := (hm y hy.1).1
  obtain ⟨d⟩ := (hn y hy.2).1
  simpa only [Fintype.card_fin] using Fintype.card_congr (e.trans d.symm)

/-- A list of distinct solutions as long as the generic degree
exhausts the fibre, even outside the open set of simple fibres. -/
theorem free_exhausts [Module.Finite (ring f) (A)] [Module.Free (ring f) (A)]
    {m : ℕ} (hm : General f m) (y : σ → ℂ) (x : Fin m → σ → ℂ)
    (hx : Function.Injective x) (he : ∀ a i, eval (x a) (f i) = y i)
    (z : σ → ℂ) (hz : ∀ i, eval z (f i) = y i) : z ∈ Set.range x := by
  by_contra hn
  have hh : ∀ a i, eval (Fin.cons (α := fun _ => σ → ℂ) z x a) (f i) = y i := by
    intro a
    cases a using Fin.cases with
    | zero => simpa using hz
    | succ i => simpa using he i
  have hu := free_upper f y _ (Fin.cons (α := fun _ => σ → ℂ) z x)
    (Fin.cons_injective_iff.mpr ⟨hn,hx⟩) hh
  rw [general_unique f (general f) hm] at hu
  exact Nat.not_succ_le_self m hu

end XXZ.Step37.WeightedMap

namespace XXZ.Step61.Auxiliary
open Step37.WeightedMap

/-- The centre map used in (4), with p=b. The same proof works for
p ≤ b. We use the homogeneity and isolated top fibre from PhaseThreeCenter. -/
theorem center_free {p b : ℕ} (hpb : p ≤ b) :
    Module.Finite (ring (@center p b)) (MvPolynomial (Idx p b) ℂ) ∧
      Module.Free (ring (@center p b)) (MvPolynomial (Idx p b) ℂ) := by
  refine finite_free wt out wt_pos out_pos _ ?_ ?_
  · intro i k hk
    apply MvPolynomial.funext
    intro x
    rw [center,main,top_component _ _ hpb, ite_eq_right (show p+b-eqIndex i ≠ k from hk.ne),map_zero]
  · intro x hx
    apply top_only (fun _ _ => 1) ordinary hpb (fun _ => rfl) ordinary_skew x
    intro l hl
    let i : Idx p b := finSumFinEquiv.symm ⟨l,hl⟩
    have he : eqIndex i = l := by simp [eqIndex,i]
    have hh := hx i
    rw [center,main,top_component _ _ hpb,ite_eq_left (show p+b-eqIndex i = out i from rfl),he] at hh
    exact hh

end XXZ.Step61.Auxiliary
end
end
section
-- PhaseThreeFreeCoordinates

/-! Step 60, free point §4. The ordinary centre map of Step 61 at
equal degrees is exactly the map in (4). Translate monic pairs
to its 2b coefficients. A family of binom(2b,b) distinct pairs
with one f exhausts the fibre, without a regular-value hypothesis. -/
noncomputable section
open Polynomial
namespace XXZ.Step60.Free.ODE
open Step61.Auxiliary Step37.WeightedMap
variable {f P R Q S : ℂ[X]} {b : ℕ}

def coord (b : ℕ) (P R : ℂ[X]) : Idx b b → ℂ :=
  Sum.elim (fun i => P.coeff i.val) (fun i => R.coeff i.val)

theorem Pair.natDegree (h : Pair f P R) (hf : f.degree = ↑(2*b)) :
    P.natDegree = b := by
  rw [h.degree,degree_eq_natDegree h.monic.ne_zero] at hf
  have he : P.natDegree + P.natDegree = 2*b := by exact_mod_cast hf
  omega

theorem Pair.first (h : Pair f P R) (hf : f.degree = ↑(2*b)) :
    Step61.Auxiliary.first (coord b P R) = P := by
  ext i
  rw [first_coeff]
  by_cases hi : i < b
  · simp [Step61.Auxiliary.P,hi,coord]
  by_cases he : i = b
  · subst i
    have hl : P.coeff b = 1 := by
      rw [← h.natDegree hf,coeff_natDegree,h.monic.leadingCoeff]
    simp [Step61.Auxiliary.P,hl]
  have hz := coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by rw [h.natDegree hf];omega)
  simp [Step61.Auxiliary.P,hi,he,hz]

theorem Pair.second (h : Pair f P R) (hf : f.degree = ↑(2*b)) :
    Step61.Auxiliary.second ordinary (coord b P R) = R := by
  ext i
  rw [second_coeff]
  by_cases hi : i < b
  · simp [Step61.Auxiliary.S,hi,hi.ne,coord]
  have hl := h.lower
  rw [degree_eq_natDegree h.monic.ne_zero,h.natDegree hf] at hl
  have hle : (b : WithBot ℕ) ≤ ↑i := by exact_mod_cast le_of_not_gt hi
  have hz := coeff_eq_zero_of_degree_lt (hl.trans_le hle)
  rw [hz]
  by_cases he : i = b <;> simp [Step61.Auxiliary.S,hi,he]

theorem Pair.coord_inj (h : Pair f P R) (k : Pair f Q S) (hf : f.degree = ↑(2*b))
    (he : coord b P R = coord b Q S) : P = Q ∧ R = S := by
  constructor
  · exact (h.first hf).symm.trans ((congrArg _ he).trans (k.first hf))
  exact (h.second hf).symm.trans ((congrArg _ he).trans (k.second hf))

theorem Pair.eval_coord (h : Pair f P R) (hf : f.degree = ↑(2*b)) (i : Idx b b) :
    MvPolynomial.eval (coord b P R) (center i) = f.coeff (eqIndex i) := by
  have ha : scalar (coord b P R) = 1 := by simp [scalar,Step61.Auxiliary.A]
  rw [←centerPolynomial_low,centerPolynomial,ha,map_one,one_mul,h.first hf,h.second hf,←h.wr]

theorem Pair.exhausts {ι : Type} [Fintype ι] (hd : Fintype.card ι = (2*b).choose b)
    (hf : f.degree = ↑(2*b)) (U V : ι → ℂ[X])
    (hp : ∀ i, Pair f (U i) (V i))
    (hi : ∀ i j, U i = U j → V i = V j → i = j) (h : Pair f P R) :
    ∃ i, U i = P ∧ V i = R := by
  let e := (Fintype.equivFinOfCardEq hd).symm
  let X := fun j => coord b (U (e j)) (V (e j))
  have hx : Function.Injective X := by
    intro i j he
    have k := (hp (e i)).coord_inj (hp (e j)) hf he
    exact e.injective (hi _ _ k.1 k.2)
  have hm : General (@center b b) ((2*b).choose b) := by
    rw [two_mul]
    exact (center_general (p := b) le_rfl).2
  obtain ⟨hfin,hfree⟩ := center_free (p := b) le_rfl
  obtain ⟨j,hj⟩ := free_exhausts (@center b b) hm (fun i => f.coeff (eqIndex i)) X hx
    (fun i => (hp (e i)).eval_coord hf) _ (h.eval_coord hf)
  exact ⟨e j,(hp (e j)).coord_inj h hf hj⟩

end XXZ.Step60.Free.ODE
end
end
section
-- PhaseThreeFreeResolved

/-! Step 60, free point §§3–5. Give one pair from (4) on each
column in the actual compressed frame. Only the differentiated
Baxter identity (5), written with its regular value at each node,
and injectivity within each fixed signed group are still needed.
The quadratic relation (7), equality of the sets of slopes across
signs, and all specializations of the determinant follow. -/
noncomputable section
open Finset Filter Polynomial Lagrange
namespace XXZ.Step60.Free
open Step33 Step34 Step37 XXZ.Step60.Free.ODE
variable {n : ℕ} {p : Pairing n}

theorem squared_eq (p : Pairing n) (j : Fin n) : squared p j = (secSq j : ℂ) := by
  rw [squared,signedNode_sq,mode,pair_pairOf_apply]

theorem squared_ne (p : Pairing n) (j : Fin n) : squared p j ≠ 0 := by
  rw [squared_eq,Complex.ofReal_ne_zero]
  exact (zero_lt_one.trans_le (secSq_bounds j).1).ne'

theorem squared_injective (p : Pairing n) : Function.Injective (squared p) := by
  intro i j he
  rw [squared_eq,squared_eq,Complex.ofReal_inj] at he
  by_contra hn
  have hlt : 0 < (height n ^ 2)⁻¹ := by
    have := height_ge_one n
    positivity
  exact (hlt.trans_le (secSq_sep _ _ hn)).ne (by rw [he,sub_self,abs_zero])

namespace FreeFrame
variable (F : FreeFrame p)

def nodePoly (i : Word n) := nodal (F.freeSet i) (squared p)
def columns (i : Word n) := univ.filter fun j => F.singleSet j = F.singleSet i

theorem nodePoly_eq {i j : Word n} (he : F.singleSet i = F.singleSet j) :
    F.nodePoly i = F.nodePoly j :=
  congrArg (fun B => nodal B (squared p)) (group_data p (w := F.σ i) (w' := F.σ j) he).1

theorem nodePoly_degree (i : Word n) :
    (F.nodePoly i).degree = ↑(2*(doubles p (F.σ i)).card) := by
  rw [nodePoly,degree_nodal,freeSet,card_freePairs]

theorem columns_card (i : Word n) :
    Fintype.card ↥(F.columns i) = (2*(doubles p (F.σ i)).card).choose (doubles p (F.σ i)).card := by
  rw [Fintype.card_coe,←pair_card_group]
  exact card_bij' (fun j _ => F.σ j) (fun j _ => F.σ.symm j)
    (fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩)
    (fun j hj => mem_filter.mpr ⟨mem_univ _,by
      rw [singleSet,F.σ.apply_symm_apply]
      exact (mem_filter.mp hj).2⟩)
    (fun _ _ => F.σ.symm_apply_apply _) (fun _ _ => F.σ.apply_symm_apply _)

structure Resolved where
  U : Word n → ℂ[X]
  V : Word n → ℂ[X]
  pair : ∀ i, ODE.Pair (F.nodePoly i) (U i) (V i)
  distinct : ∀ i k, F.singleSet i = F.singleSet k → U i = U k → V i = V k → i = k
  linear_eq : ∀ i, ∀ j ∈ F.freeSet i, F.linear i (sample p j) =
    F.prefactor i j * (F.shift i j + slopeCoeff (sample p j) *
      slopeValue (F.nodePoly i) (U i) (V i) (squared p j))

namespace Resolved
variable {F} (H : F.Resolved)

theorem recovered_eq (i : Word n) (j : Fin n) (hj : j ∈ F.freeSet i) :
    F.recovered i j = slopeValue (F.nodePoly i) (H.U i) (H.V i) (squared p j) := by
  apply mul_left_cancel₀ (show slopeCoeff (sample p j) ≠ 0 from
    (point_spec p (mode p j)).slopeCoeff_ne)
  apply add_left_cancel (a := F.shift i j)
  apply mul_left_cancel₀ (F.prefactor_ne i j hj)
  exact (F.recover i j hj).symm.trans (H.linear_eq i j hj)

theorem all_pairs (k : Word n) {P R : ℂ[X]} (h : ODE.Pair (F.nodePoly k) P R) :
    ∃ i, F.singleSet i = F.singleSet k ∧ H.U i = P ∧ H.V i = R := by
  have hs (i : ↥(F.columns k)) : F.singleSet i = F.singleSet k := (mem_filter.mp i.property).2
  obtain ⟨i,hU,hV⟩ := ODE.Pair.exhausts (F.columns_card k) (F.nodePoly_degree k)
    (fun i => H.U i) (fun i => H.V i)
    (fun i => by rw [←F.nodePoly_eq (hs i)]; exact H.pair i)
    (fun i j hu hv => Subtype.ext (H.distinct _ _ ((hs i).trans (hs j).symm) hu hv)) h
  exact ⟨i,hs i,hU,hV⟩

include H in
theorem regular : F.Regular where
  equation i j hj := by
    rw [H.recovered_eq i j hj]
    refine ((H.pair i).slope (squared_injective p) (squared_ne p) j hj).trans ?_
    refine sum_congr rfl fun k hk => ?_
    rw [H.recovered_eq i k (mem_erase.mp hk).2,nodePoly]
  separates i k hs he := by
    have hf := (group_data p (w := F.σ i) (w' := F.σ k) hs).1
    change F.freeSet i = F.freeSet k at hf
    have hn := F.nodePoly_eq hs
    have hp := H.pair k
    rw [←hn] at hp
    have hu := (H.pair i).ext_of_slope hp (squared_injective p) (squared_ne p) (by
      intro j hj
      have he' := he j hj
      rw [H.recovered_eq i j hj,H.recovered_eq k j (hf ▸ hj),←hn] at he'
      exact he')
    exact H.distinct i k hs hu.1 hu.2
  signs i k he := by
    have hn : F.nodePoly i = F.nodePoly k := by rw [nodePoly,nodePoly,he]
    have hp := H.pair i
    rw [hn] at hp
    obtain ⟨u,hu,hU,hV⟩ := H.all_pairs k hp
    refine ⟨u,hu,fun j hj => ?_⟩
    have hf : F.freeSet u = F.freeSet k := (group_data p (w := F.σ u) (w' := F.σ k) hu).1
    rw [H.recovered_eq i j hj,H.recovered_eq u j (by rw [hf,←he];exact hj),
      F.nodePoly_eq hu,hn,hU,hV]

end Resolved
end FreeFrame

def ResolvedAt (n : ℕ) := ∃ (p : Pairing n) (F : FreeFrame p), Nonempty F.Resolved

theorem resolved_testProducts (h : ∀ᶠ n in atTop, ResolvedAt n) : TestProducts := by
  apply regular_testProducts
  filter_upwards [h] with n hn
  obtain ⟨p,F,⟨H⟩⟩ := hn
  exact ⟨p,F,H.regular⟩

end XXZ.Step60.Free
end
end
