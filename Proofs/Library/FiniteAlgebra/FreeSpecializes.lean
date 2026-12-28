import XXZ.PhaseThreeFreeResolved
import Mathlib.Analysis.Calculus.Deriv.Polynomial
section
-- PhaseThreeFreeBranch

/-! Step 60, free point §3, equation (5), on a branch at general
sites. Use the anisotropy X itself as the variable z. The input is
the scalar Baxter equation near z=0, in the normalization of A.
The two shifts are z*t-v and (z²-2)*v-(z*t-v), hence their
derivatives differ by 2*t(0). The moving coefficients of q make
exactly the same contribution to both derivatives. Its cancellation
uses a(0)+d(0)=0. In this module the only division by P(w²) takes
place at general sites where nonvanishing is an explicit hypothesis. -/
noncomputable section
open Polynomial Finset Filter
open scoped Topology
namespace XXZ.Step60.Free.Baxter

def variation (m : ℕ) (q : ℂ → ℂ[X]) (w : ℂ) :=
  ∑ j ∈ range m, deriv (fun z => (q z).coeff j) 0 * w^j

theorem moving_eval (m : ℕ) (q : ℂ → ℂ[X])
    (hd : ∀ᶠ z in 𝓝 0, (q z).natDegree < m)
    (hc : ∀ j, DifferentiableAt ℂ (fun z => (q z).coeff j) 0)
    {u : ℂ → ℂ} {u' : ℂ} (hu : HasDerivAt u u' 0) :
    HasDerivAt (fun z => (q z).eval (u z))
      ((derivative (q 0)).eval (u 0) * u' + variation m q (u 0)) 0 := by
  let a (j : ℕ) (z : ℂ) := (q z).coeff j - (q 0).coeff j
  have h (j : ℕ) : HasDerivAt (fun z => a j z * u z ^ j)
      (deriv (fun z => (q z).coeff j) 0 * u 0^j) 0 := by
    have hg := (((hc j).hasDerivAt.sub_const ((q 0).coeff j)).mul (hu.pow j))
    simpa only [sub_self,zero_mul,add_zero] using! hg
  have hh : HasDerivAt (fun z => ∑ j ∈ range m, a j z * u z ^ j)
      (variation m q (u 0)) 0 := HasDerivAt.fun_sum fun j _ => h j
  apply (((q 0).hasDerivAt (u 0)).comp 0 hu |>.add hh).congr_of_eventuallyEq
  filter_upwards [hd] with z hz
  simp only [Pi.add_apply,Function.comp_apply,a,sub_mul,sum_sub_distrib]
  rw [← eval_eq_sum_range' hz, ← eval_eq_sum_range' hd.self_of_nhds, add_sub_cancel]

def leftShift (t v : ℂ → ℂ) (z : ℂ) := z*t z-v z
def rightShift (t v : ℂ → ℂ) (z : ℂ) := (z^2-2)*v z-leftShift t v z

structure Branch (D P : ℂ[X]) (w t₀ a₀ s L : ℂ) where
  m : ℕ
  q : ℂ → ℂ[X]
  t : ℂ → ℂ
  v : ℂ → ℂ
  a : ℂ → ℂ
  d : ℂ → ℂ
  eig : ℂ → ℂ
  degree : ∀ᶠ z in 𝓝 0, (q z).natDegree < m
  coeff : ∀ j, DifferentiableAt ℂ (fun z => (q z).coeff j) 0
  dt : DifferentiableAt ℂ t 0
  dv : DifferentiableAt ℂ v 0
  da : DifferentiableAt ℂ a 0
  initial : q 0 = D * P.comp (X^2)
  vzero : v 0 = w
  tzero : t 0 = t₀
  azero : a 0 = a₀
  cancel : a 0 + d 0 = 0
  total : HasDerivAt (fun z => a z + d z) s 0
  rate : HasDerivAt eig L 0
  equation : ∀ᶠ z in 𝓝 0, eig z * (q z).eval (v z) =
    a z * (q z).eval (leftShift t v z) + d z * (q z).eval (rightShift t v z)

namespace Branch
variable {D P : ℂ[X]} {w t₀ a₀ s L : ℂ} (H : Branch D P w t₀ a₀ s L)

theorem left_zero : leftShift H.t H.v 0 = -w := by simp [leftShift,H.vzero]
theorem right_zero : rightShift H.t H.v 0 = -w := by
  rw [rightShift,H.left_zero,H.vzero]
  ring

theorem left_derivative :
    HasDerivAt (leftShift H.t H.v) (t₀ - deriv H.v 0) 0 := by
  have h := ((hasDerivAt_id' (0:ℂ)).mul H.dt.hasDerivAt).sub H.dv.hasDerivAt
  simpa only [one_mul,zero_mul,add_zero,H.tzero] using! h

theorem right_derivative :
    HasDerivAt (rightShift H.t H.v) (-t₀ - deriv H.v 0) 0 := by
  have h := ((((hasDerivAt_id' (0:ℂ)).pow 2).sub_const 2).mul H.dv.hasDerivAt).sub H.left_derivative
  exact h.congr_deriv (by norm_num;ring)

theorem initial_value (r : ℂ) : (H.q 0).eval r = D.eval r * P.eval (r^2) := by
  rw [H.initial,eval_mul,eval_comp,eval_pow,eval_X]

theorem eigen_zero (hd : D.eval w ≠ 0) (hp : P.eval (w^2) ≠ 0) : H.eig 0 = 0 := by
  have he := H.equation.self_of_nhds
  rw [H.vzero,H.left_zero,H.right_zero,← add_mul,H.cancel,zero_mul,H.initial_value] at he
  exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero hd hp)

theorem differentiated (hd : D.eval w ≠ 0) (hp : P.eval (w^2) ≠ 0) :
    L * (H.q 0).eval w = s * (H.q 0).eval (-w) +
      2*t₀*a₀*(derivative (H.q 0)).eval (-w) := by
  have dd : HasDerivAt H.d (s - deriv H.a 0) 0 := by
    apply (H.total.sub H.da.hasDerivAt).congr_of_eventuallyEq
    exact Eventually.of_forall fun z => (add_sub_cancel_left _ _).symm
  have hl := H.rate.mul (moving_eval H.m H.q H.degree H.coeff H.dv.hasDerivAt)
  have hr := (H.da.hasDerivAt.mul (moving_eval H.m H.q H.degree H.coeff H.left_derivative)).add
    (dd.mul (moving_eval H.m H.q H.degree H.coeff H.right_derivative))
  have hh := hl.unique (hr.congr_of_eventuallyEq H.equation)
  have hdz : H.d 0 = -a₀ := by
    linear_combination H.cancel - H.azero
  simp only [H.eigen_zero hd hp,zero_mul,add_zero,H.vzero,H.left_zero,H.right_zero,
    H.azero,hdz] at hh
  linear_combination hh

include H in
/-- The differentiated Baxter equation, with D denoting D₀ of (5). -/
theorem formula (hd : D.eval w ≠ 0) (hd' : D.eval (-w) ≠ 0)
    (hp : P.eval (w^2) ≠ 0) :
    L = D.eval (-w) / D.eval w *
      (s + 2*t₀*a₀*((derivative D).eval (-w) / D.eval (-w) -
        2*w*((derivative P).eval (w^2) / P.eval (w^2)))) := by
  have hh := H.differentiated hd hp
  rw [H.initial_value,H.initial_value,neg_sq,H.initial,derivative_mul,
    derivative_comp,derivative_X_sq] at hh
  simp only [eval_add,eval_mul,eval_comp,eval_pow,eval_X,eval_C,neg_sq] at hh
  field_simp
  linear_combination hh

end Branch
end XXZ.Step60.Free.Baxter
end
end
section
-- PhaseThreeFreeContinuity

/-! Step 60, free point §§3–4. Specialization of (4) and of the
quantity g(x)/(x*f'(x)) at a simple nonzero node. We work with
coefficientwise limits and a fixed degree bound. This avoids any
topology on the ring of polynomials of unbounded degree. -/
noncomputable section
open Polynomial Finset Lagrange Filter
open scoped Topology
namespace XXZ.Step60.Free
open XXZ.Step60.Free.ODE

def CoeffLimit (p : ℕ → ℂ[X]) (P : ℂ[X]) :=
  ∀ j, Tendsto (fun k => (p k).coeff j) atTop (𝓝 (P.coeff j))

variable {p r : ℕ → ℂ[X]} {P R : ℂ[X]} {b : ℕ} {u : ℕ → ℂ} {z : ℂ}

theorem CoeffLimit.der (h : CoeffLimit p P) :
    CoeffLimit (fun k => derivative (p k)) (derivative P) := by
  intro j
  simp only [coeff_derivative]
  exact (h (j+1)).mul_const _

theorem CoeffLimit.degree_le (h : CoeffLimit p P)
    (hd : ∀ᶠ k in atTop, (p k).natDegree ≤ b) : P.natDegree ≤ b := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  exact tendsto_nhds_unique (h j) (tendsto_const_nhds.congr'
    (hd.mono fun k hk => (coeff_eq_zero_of_natDegree_lt (hk.trans_lt hj)).symm))

theorem CoeffLimit.value (h : CoeffLimit p P)
    (hd : ∀ᶠ k in atTop, (p k).natDegree ≤ b) (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun k => (p k).eval (u k)) atTop (𝓝 (P.eval z)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (h.degree_le hd))]
  have ht : Tendsto (fun k => ∑ j ∈ range (b+1), (p k).coeff j * (u k)^j)
      atTop (𝓝 (∑ j ∈ range (b+1), P.coeff j * z^j)) :=
    tendsto_finsetSum _ fun j _ => (h j).mul (hu.pow j)
  exact ht.congr' (hd.mono fun k hk => (eval_eq_sum_range' (Nat.lt_succ_of_le hk) _).symm)

private theorem der_bound (hd : ∀ᶠ k in atTop, (p k).natDegree ≤ b) :
    ∀ᶠ k in atTop, (derivative (p k)).natDegree ≤ b :=
  hd.mono fun _ hk => (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hk)

theorem CoeffLimit.num (hp : CoeffLimit p P) (hr : CoeffLimit r R)
    (dp : ∀ᶠ k in atTop, (p k).natDegree ≤ b) (dr : ∀ᶠ k in atTop, (r k).natDegree ≤ b)
    (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun k => (numerator (p k) (r k)).eval (u k)) atTop (𝓝 ((numerator P R).eval z)) := by
  have p₀ := hp.value dp hu
  have p₁ := hp.der.value (der_bound dp) hu
  have p₂ := hp.der.der.value (der_bound (der_bound dp)) hu
  have r₁ := hr.der.value (der_bound dr) hu
  have r₂ := hr.der.der.value (der_bound (der_bound dr)) hu
  simp only [numerator,wronskian,eval_add,eval_mul,eval_pow,eval_neg,eval_sub,eval_X,eval_ofNat]
  exact ((((hu.pow 2).neg.mul ((p₁.mul r₂).sub (p₂.mul r₁))).add
    ((hu.const_mul 2).mul (p₁.pow 2))).sub (p₀.mul p₁)).sub ((hu.mul p₀).mul p₂)

variable {ι : Type*} [DecidableEq ι] {y : ℕ → ι → ℂ} {x : ι → ℂ} {B : Finset ι}

omit [DecidableEq ι] in
theorem eval_limit_nodal (B : Finset ι) (hy : ∀ j, Tendsto (fun k => y k j) atTop (𝓝 (x j)))
    (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun k => (nodal B (y k)).eval (u k)) atTop (𝓝 ((nodal B x).eval z)) := by
  simp only [eval_nodal]
  exact tendsto_finsetProd _ fun j _ => hu.sub (hy j)

theorem der_limit_nodal (B : Finset ι) (hy : ∀ j, Tendsto (fun k => y k j) atTop (𝓝 (x j)))
    (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun k => (derivative (nodal B (y k))).eval (u k)) atTop
      (𝓝 ((derivative (nodal B x)).eval z)) := by
  simp only [derivative_nodal,eval_finsetSum]
  exact tendsto_finsetSum _ fun j _ => eval_limit_nodal _ hy hu

namespace CoeffLimit
variable (hp : CoeffLimit p P) (hr : CoeffLimit r R)
  (hy : ∀ j, Tendsto (fun k => y k j) atTop (𝓝 (x j)))
  (hB : B.card = 2*b) (h : ∀ᶠ k in atTop, ODE.Pair (nodal B (y k)) (p k) (r k))

omit [DecidableEq ι] in
include hB h in
theorem bounds : (∀ᶠ k in atTop, (p k).natDegree = b) ∧
    (∀ᶠ k in atTop, (r k).degree < ↑b) := by
  have hd (k : ℕ) : (nodal B (y k)).degree = ↑(2*b) := by rw [degree_nodal,hB]
  refine ⟨h.mono fun k hk => hk.natDegree (hd k), ?_⟩
  filter_upwards [h] with k hk
  have hl := hk.lower
  rw [degree_eq_natDegree hk.monic.ne_zero,hk.natDegree (hd k)] at hl
  exact hl

omit [DecidableEq ι] in
include hp hr hy hB h in
theorem pair : ODE.Pair (nodal B x) P R := by
  obtain ⟨he,hl⟩ := bounds hB h
  have dp := he.mono fun k hk => hk.le
  have dr := hl.mono fun k hk => natDegree_le_of_degree_le hk.le
  have hb : P.coeff b = 1 := by
    apply tendsto_nhds_unique (hp b)
    apply tendsto_const_nhds.congr'
    filter_upwards [h,he] with k hk ek
    rw [←ek,coeff_natDegree,hk.monic.leadingCoeff]
  have hm := monic_of_natDegree_le_of_coeff_eq_one b (hp.degree_le dp) hb
  refine ⟨hm,?_,?_⟩
  · rw [degree_eq_natDegree hm.ne_zero,natDegree_eq_of_le_of_coeff_ne_zero
        (hp.degree_le dp) (hb.trans_ne one_ne_zero),degree_lt_iff_coeff_zero]
    intro i hi
    apply tendsto_nhds_unique (hr i)
    exact tendsto_const_nhds.congr' (hl.mono fun k hk =>
      ((degree_lt_iff_coeff_zero _ _).mp hk i hi).symm)
  apply Polynomial.funext
  intro t
  have ht : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  have hp' := hp.value dp ht
  have hr' := hr.value dr ht
  have hh := (hp'.pow 2).sub (((hp'.mul (hr.der.value (der_bound dr) ht)).sub
    ((hp.der.value (der_bound dp) ht).mul hr')).const_mul t)
  simp only [eval_sub,eval_pow,eval_mul,eval_X,wronskian]
  apply tendsto_nhds_unique (eval_limit_nodal B hy ht)
  apply hh.congr'
  filter_upwards [h] with k hk
  rw [hk.wr]
  simp only [eval_sub,eval_pow,eval_mul,eval_X,wronskian]

include hp hr hy hB h in
theorem slope (j : ι) (hj : j ∈ B) (hi : Function.Injective x) (hx : x j ≠ 0) :
    Tendsto (fun k => slopeValue (nodal B (y k)) (p k) (r k) (y k j)) atTop
      (𝓝 (slopeValue (nodal B x) P R (x j))) := by
  obtain ⟨he,hl⟩ := bounds hB h
  have dp := he.mono fun k hk => hk.le
  have dr := hl.mono fun k hk => natDegree_le_of_degree_le hk.le
  exact (hp.num hr dp dr (hy j)).div ((hy j).mul (der_limit_nodal B hy (hy j)))
    (mul_ne_zero hx (ODE.simple hi hj))

end CoeffLimit
end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreeConstants

/-! Step 60, free point §3, specializing (5) at fixed spectral
parameter p. The free vacuum derivative is -p*∑_{k=0}^{L-1}p^{2k}.
Using p^{2(L+1)}=1 and p²≠1 gives p⁻¹. In the regular term of
(5), t=(1-p²)/(1+p²), a=2/(1-p²), w=-2p/(1+p²). These are identities
at a spectral point; no division by P(w²) is used. -/
noncomputable section
open Polynomial Finset Lagrange
namespace XXZ.Step60.Free
open Step33 Step34 Step37

variable {n : ℕ} {p : Pairing n} {a : Fin (2*n)} {z : ℂ}

def fixedT (z : ℂ) := (1-z^2)/(1+z^2)
def fixedA (z : ℂ) := 2/(1-z^2)
def fixedVac (n : ℕ) (z : ℂ) := -z * ∑ j ∈ range (2*n), (z^2)^j

namespace SpectralPoint

theorem fixed_vac (h : SpectralPoint p a z) : fixedVac n z = z⁻¹ := by
  have he : ∑ j ∈ range (2*n+1), (z^2)^j = 0 := by
    apply mul_right_cancel₀ h.denom_ne
    rw [geom_sum_mul, ← pow_mul,h.root,zero_mul,sub_self]
  rw [sum_range_succ'] at he
  simp only [pow_zero,pow_succ (z^2),←sum_mul] at he
  apply mul_right_cancel₀ h.ne
  rw [fixedVac,inv_mul_cancel₀ h.ne]
  linear_combination -he

theorem fixed_w (h : SpectralPoint p a z) : signedNode p a = -2*z/(1+z^2) := by
  rw [signedNode,h.node_eq,mul_div_mul_right _ _ h.ne]

theorem fixed_formula (h : SpectralPoint p a z) (d e : ℂ) :
    fixedVac n z + 2 * fixedT z * fixedA z * (d - 2 * signedNode p a * e) =
      (z⁻¹ + 4/(1+z^2) * d) + slopeCoeff z * e := by
  have hn := h.numerator_ne
  have hd : 1-z^2 ≠ 0 := sub_ne_zero.mpr h.sq_ne.symm
  rw [fixedT,fixedA,h.fixed_vac,h.fixed_w,slopeCoeff]
  have hne := h.ne
  field_simp
  ring

end SpectralPoint

theorem nodal_ratio (s : Finset (Fin (2*n))) (w : ℂ) :
    (nodal s (signedNode p)).eval (-w) / (nodal s (signedNode p)).eval w =
      ∏ i ∈ s, ratio (signedNode p i) w := by
  rw [eval_nodal,eval_nodal,←prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [ratio,show -w - signedNode p i = -(signedNode p i+w) by ring,
    ← neg_sub (signedNode p i) w,neg_div_neg_eq]

theorem nodal_log {ι : Type*} [DecidableEq ι] {s : Finset ι} {x : ι → ℂ}
    {w : ℂ} (h : (nodal s x).eval w ≠ 0) :
    (derivative (nodal s x)).eval w / (nodal s x).eval w =
      ∑ i ∈ s, (w-x i)⁻¹ := by
  rw [derivative_nodal,eval_finsetSum,sum_div]
  refine sum_congr rfl fun i hi => ?_
  have he : (nodal s x).eval w = (w-x i) * (nodal (s.erase i) x).eval w := by
    rw [nodal_eq_mul_nodal_erase hi,eval_mul,eval_sub,eval_X,eval_C]
  rw [he] at h ⊢
  have hn := right_ne_zero_of_mul h
  simpa only [one_mul,one_div] using (mul_div_mul_right (1:ℂ) (w-x i) hn)

namespace FreeFrame
variable (F : FreeFrame p)

def singlePoly (i : Word n) := nodal (F.singleSet i) (signedNode p)
def root (p : Pairing n) (j : Fin n) := signedNode p (mode p j)

theorem single_ne (i : Word n) (j : Fin n) (hj : j ∈ F.freeSet i) :
    (F.singlePoly i).eval (root p j) ≠ 0 ∧ (F.singlePoly i).eval (-root p j) ≠ 0 := by
  have he := F.prefactor_ne i j hj
  unfold prefactor at he
  rw [← nodal_ratio] at he
  change (F.singlePoly i).eval (-root p j) / (F.singlePoly i).eval (root p j) ≠ 0 at he
  exact ⟨fun h => he (by rw [h,div_zero]),fun h => he (by rw [h,zero_div])⟩

theorem specialize (i : Word n) (j : Fin n) (hj : j ∈ F.freeSet i) (e : ℂ) :
    (F.singlePoly i).eval (-root p j) / (F.singlePoly i).eval (root p j) *
      (fixedVac n (sample p j) + 2 * fixedT (sample p j) * fixedA (sample p j) *
        ((derivative (F.singlePoly i)).eval (-root p j) / (F.singlePoly i).eval (-root p j) -
          2 * root p j * e)) =
      F.prefactor i j * (F.shift i j + slopeCoeff (sample p j) * e) := by
  rw [singlePoly,nodal_log (F.single_ne i j hj).2, nodal_ratio, root,
    show sample p j = point p (mode p j) by rfl, (point_spec p (mode p j)).fixed_formula]
  rfl

end FreeFrame
end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreeSpecializes

/-! Step 60, free point §§3–4. Take the limit from general sites.
The quantity P'/P in (5) is replaced *before the limit* by
g(l_j)/(l_j*f'(l_j)). Nonvanishing of P(l_j) is used only along the
approximating sequence. At its limit the denominator is nonzero
because all l_j are nonzero and distinct. The value obtained is the
one used in Resolved, including at exceptional homogeneous nodes. -/
noncomputable section
open Polynomial Finset Lagrange Filter
open scoped Topology
namespace XXZ.Step60.Free
open XXZ.Step60.Free.ODE
open Step33 Step34 Step37

theorem regular_formula {D P R f : ℂ[X]} {w a t s L : ℂ}
    (hb : Baxter.Branch D P w t a s L)
    (hp : ODE.Pair f P R) (hw : w^2 ≠ 0) (hf : f.eval (w^2) = 0)
    (hs : (derivative f).eval (w^2) ≠ 0) (hz : P.eval (w^2) ≠ 0)
    (hd : D.eval w ≠ 0) (hd' : D.eval (-w) ≠ 0) :
    L = D.eval (-w) / D.eval w *
      (s + 2*t*a*((derivative D).eval (-w) / D.eval (-w) -
        2*w*slopeValue f P R (w^2))) := by
  rw [hp.slopeValue_eq hw hf hs hz]
  exact hb.formula hd hd' hz

variable {n : ℕ} {p : Pairing n}
namespace FreeFrame

def movedRoot (p : Pairing n) (y : ℕ → Fin (2*n) → ℂ) (k : ℕ) (j : Fin n) :=
  y k (mode p j)
def movedSq (p : Pairing n) (y : ℕ → Fin (2*n) → ℂ) (k : ℕ) (j : Fin n) :=
  movedRoot p y k j ^ 2

variable (F : FreeFrame p)

/-- One scalar Baxter branch at a time. The convergence of the
derivative to F.linear is the spectral input from §4. -/
structure BranchLimit (y : ℕ → Fin (2*n) → ℂ) (q : ℕ → ℂ[X]) (i : Word n) (j : Fin n) where
  t : ℕ → ℂ
  a : ℕ → ℂ
  s : ℕ → ℂ
  L : ℕ → ℂ
  tlim : Tendsto t atTop (𝓝 (fixedT (sample p j)))
  alim : Tendsto a atTop (𝓝 (fixedA (sample p j)))
  slim : Tendsto s atTop (𝓝 (fixedVac n (sample p j)))
  Llim : Tendsto L atTop (𝓝 (F.linear i (sample p j)))
  nz : ∀ᶠ k in atTop, (q k).eval (movedSq p y k j) ≠ 0
  branch : ∀ᶠ k in atTop, Nonempty (Baxter.Branch (nodal (F.singleSet i) (y k))
    (q k) (movedRoot p y k j) (t k) (a k) (s k) (L k))

structure Specializes where
  y : ℕ → Fin (2*n) → ℂ
  U : Word n → ℂ[X]
  V : Word n → ℂ[X]
  q : Word n → ℕ → ℂ[X]
  r : Word n → ℕ → ℂ[X]
  ylim : ∀ j, Tendsto (fun k => y k j) atTop (𝓝 (signedNode p j))
  qlim : ∀ i, CoeffLimit (q i) (U i)
  rlim : ∀ i, CoeffLimit (r i) (V i)
  pair : ∀ i, ∀ᶠ k in atTop,
    ODE.Pair (nodal (F.freeSet i) (movedSq p y k)) (q i k) (r i k)
  branch : ∀ i, ∀ j ∈ F.freeSet i, Nonempty (F.BranchLimit y (q i) i j)

namespace Specializes
variable {F} (H : F.Specializes)

theorem root_lim (j : Fin n) :
    Tendsto (fun k => movedRoot p H.y k j) atTop (𝓝 (root p j)) := H.ylim _

theorem sq_lim (j : Fin n) :
    Tendsto (fun k => movedSq p H.y k j) atTop (𝓝 (squared p j)) := (H.root_lim j).pow 2

theorem homogeneous (i : Word n) : ODE.Pair (F.nodePoly i) (H.U i) (H.V i) :=
  (H.qlim i).pair (H.rlim i) H.sq_lim (card_freePairs p (F.σ i)) (H.pair i)

theorem formula (i : Word n) (j : Fin n) (hj : j ∈ F.freeSet i) :
    F.linear i (sample p j) =
      F.prefactor i j * (F.shift i j + slopeCoeff (sample p j) *
        slopeValue (F.nodePoly i) (H.U i) (H.V i) (squared p j)) := by
  obtain ⟨K⟩ := H.branch i j hj
  obtain ⟨hd,hd'⟩ := F.single_ne i j hj
  have hw := H.root_lim j
  have hs := H.sq_lim j
  have hs' := der_limit_nodal (F.freeSet i) H.sq_lim hs
  have hplus₁ := eval_limit_nodal (F.singleSet i) H.ylim hw
  have hminus₁ := eval_limit_nodal (F.singleSet i) H.ylim hw.neg
  have h₁ := der_limit_nodal (F.singleSet i) H.ylim hw.neg
  have he := (H.qlim i).slope (H.rlim i) H.sq_lim (card_freePairs p (F.σ i)) (H.pair i)
    j hj (squared_injective p) (squared_ne p j)
  have hl := (hminus₁.div hplus₁ hd).mul (K.slim.add (((K.tlim.const_mul 2).mul K.alim).mul
      ((h₁.div hminus₁ hd').sub ((hw.const_mul 2).mul he))))
  rw [←F.specialize i j hj]
  refine tendsto_nhds_unique K.Llim (hl.congr' ?_)
  filter_upwards [K.branch,K.nz,H.pair i,hs.eventually_ne (squared_ne p j),
    hs'.eventually_ne (ODE.simple (squared_injective p) hj),
    hplus₁.eventually_ne hd,hminus₁.eventually_ne hd'] with k hk hn hp hsq hder hplus hminus
  exact (regular_formula hk.some hp hsq (eval_nodal_at_node hj) hder hn hplus hminus).symm

def resolved (hi : ∀ i k, F.singleSet i = F.singleSet k →
    H.U i = H.U k → H.V i = H.V k → i = k) : F.Resolved where
  U := H.U
  V := H.V
  pair := H.homogeneous
  distinct := hi
  linear_eq := H.formula

end Specializes
end FreeFrame
end XXZ.Step60.Free
end
end
