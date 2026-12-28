import XXZ.PhaseThreeFreeMotion
import XXZ.FcDirections
section
-- PhaseThreeFreeCycleShifts

/-! Step 60, free point §2 and finite transfer algebra. A
one-parameter deformation of the monic site polynomial with
constant term −u can be lifted after u=t^(2N), where N is
the number of sites. Write sinh θ = t y(t²). After division
by u the equation for y starts with y^(2N)−1 and has a
simple root 1. The ordered shifts therefore obey the same
signed cycle as FcDirectionsCurve. -/
noncomputable section
open Polynomial Filter Lagrange Finset
open scoped Topology
namespace XXZ.Step60.Free.Cycle
open Step37
variable {N : ℕ}

theorem local_branch (hN : 0 < N) {B : ℂ × ℂ → ℂ}
    (ha : AnalyticAt ℂ B (0,0)) (hb : B (0,0) = -1) :
    ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 1 ∧
    ∀ᶠ t in 𝓝 (0:ℂ), ((t*y (t^2))^2)^N+t^(2*N)*B (t^(2*N),(t*y (t^2))^2) = 0 := by
  let G (p : ℂ × ℂ) := p.2^(2*N) + B (p.1^N,p.1*p.2^2)
  have hg : AnalyticAt ℂ G (0,1) := by
    refine (analyticAt_snd.pow _).add ?_
    exact AnalyticAt.fun_comp_of_eq (g := B) (f := fun p : ℂ × ℂ => (p.1^N,p.1*p.2^2)) ha
      ((analyticAt_fst.pow _).prod (analyticAt_fst.mul (analyticAt_snd.pow _)))
      (by simp [zero_pow hN.ne'])
  have h₀ : G (0,1) = 0 := by simp [G,zero_pow hN.ne',hb]
  have hd : HasDerivAt (fun z : ℂ => G (0,z)) ((2*N:ℕ):ℂ) 1 := by
    simpa [G,zero_pow hN.ne',hb] using!
      (((hasDerivAt_id' (1:ℂ)).pow (2*N)).add_const (-1))
  have he := (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun z : ℂ => ((0:ℂ),z)) 1
    ((hasDerivAt_const (1:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' 1))).unique hd
  obtain ⟨y,hy,hy₀,h,_⟩ := exists_analytic_implicit_simple_root hg h₀
    (he.trans_ne (Nat.cast_ne_zero.mpr (by omega)))
  refine ⟨y,hy,hy₀,?_⟩
  have ht : Tendsto (fun t : ℂ => t^2) (𝓝 0) (𝓝 0) := by
    simpa using! (((continuous_id (X := ℂ)).pow 2).tendsto 0)
  filter_upwards [ht.eventually h] with t ht
  simp only [G,←pow_mul] at ht
  rw [mul_pow,mul_pow _ _ N,←pow_mul,←pow_mul]
  rw [←mul_add,ht,mul_zero]

def arg (ζ : ℂ) (j : Fin N) (t : ℂ) := ζ^j.val * t

def shifted (ζ : ℂ) (y : ℂ → ℂ) (t : ℂ) (j : Fin N) :=
  fcDirectionShift (arg ζ j t * y (arg ζ j t ^ 2))

theorem shifted_zero (ζ : ℂ) (y : ℂ → ℂ) : shifted (N := N) ζ y 0 = 0 := by
  funext j
  simp [shifted,arg,fcDirectionShift_zero]

theorem shifted_analytic (ζ : ℂ) (y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0) :
    AnalyticAt ℂ (shifted (N := N) ζ y) 0 := by
  apply AnalyticAt.pi (f := fun j t => shifted ζ y t j)
  intro j
  have ht : AnalyticAt ℂ (arg ζ j) 0 := analyticAt_const.mul analyticAt_id
  exact fcDirectionShift_analytic.comp_of_eq (ht.mul
    (hy.comp_of_eq (ht.pow 2) (by simp [arg]))) (by simp [arg])

theorem shifted_cycle (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2*N))
    (y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0) :
    ∀ᶠ t in 𝓝 (0:ℂ), shifted ζ y (ζ*t) = fcShiftCycle ⟨0,hN⟩ (shifted ζ y t) := by
  have hr : IsPrimitiveRoot (ζ^N) 2 := hζ.pow (by omega) (Nat.mul_comm _ _)
  have ha : AnalyticAt ℂ (fun t : ℂ => t*y (t^2)) 0 :=
    analyticAt_id.mul (hy.comp_of_eq (analyticAt_id.pow 2) (by simp))
  have ht : Tendsto (fun t : ℂ => t*y (t^2)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using ha.continuousAt.tendsto
  filter_upwards [ht.eventually fcDirectionShift_neg] with t ht
  funext j
  have hj : ¬j < (⟨0,hN⟩ : Fin N) := Nat.not_lt_zero _
  rw [fcShiftCycle,ite_eq_right hj,shifted,arg,←mul_assoc,←pow_succ]
  by_cases h : j.val+1 < N
  · rw [dite_eq_left h]
    rfl
  rw [dite_eq_right h,show j.val+1 = N by omega,hr.eq_neg_one_of_two_right,neg_one_mul,
    neg_sq,neg_mul,ht,shifted,arg,pow_zero,one_mul]

theorem shifted_distinct (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2*N))
    (y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0) (hy₀ : y 0 = 1) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), Function.Injective
      (fun j : Fin N => Complex.sinh (shifted ζ y t j)^2) := by
  have hr : IsPrimitiveRoot (ζ^2) N := hζ.pow (by omega) rfl
  let a (t : ℂ) (j : Fin N) := (ζ^2)^j.val * y (arg ζ j t ^ 2)^2
  have hc (j) : ContinuousAt (fun t => a t j) 0 := by
    have ht : AnalyticAt ℂ (arg ζ j) 0 := analyticAt_const.mul analyticAt_id
    exact (analyticAt_const.mul ((hy.comp_of_eq (ht.pow 2)
      (by simp [arg])).pow 2)).continuousAt
  have hi : Function.Injective (a 0) := by
    intro j k he
    apply Fin.ext
    apply hr.pow_inj j.isLt k.isLt
    simpa [a,arg,hy₀] using he
  have hp (j k) : ∀ᶠ t in 𝓝 (0:ℂ), a t j = a t k → j = k := by
    by_cases he : j = k
    · exact Eventually.of_forall fun _ _ => he
    filter_upwards [((hc j).sub (hc k)).eventually_ne
      (sub_ne_zero.mpr (hi.ne he))] with t ht
    exact fun e => (ht (sub_eq_zero.mpr e)).elim
  filter_upwards [(eventually_all.mpr (fun j => eventually_all.mpr (hp j))).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h ht
  change t ≠ (0:ℂ) at ht
  have he (j) : Complex.sinh (shifted ζ y t j)^2 = a t j * t^2 := by
    rw [shifted,fcDirectionShift_sinh,mul_pow,arg,mul_pow,←pow_mul,Nat.mul_comm j.val 2,pow_mul]
    unfold a arg
    ring_nf
  intro j k e
  simp only [he] at e
  exact h _ _ (mul_right_cancel₀ (pow_ne_zero _ ht) e)

end XXZ.Step60.Free.Cycle
end
end
section
-- PhaseThreeFreeCycleProduct

/-! Analytic signed cycle for N shifts, using the coefficient
derivatives at 0 to remove the factor t^(2N). -/
noncomputable section
open Polynomial Filter Lagrange Finset
open scoped Topology
namespace XXZ.Step60.Free.Cycle
open Step37
variable {N : ℕ}

structure Curve (N : ℕ) where
  C : ℂ → ℂ[X]
  monic : ∀ z, (C z).Monic
  degree : ∀ z, (C z).natDegree = N
  zero : C 0 = X^N
  constant : ∀ z, (C z).coeff 0 = -z
  analytic : ∀ j < N, AnalyticAt ℂ (fun z => (C z).coeff j) 0

namespace Curve
variable (C : Curve N)

def rest (p : ℂ × ℂ) :=
  ∑ j ∈ range N, dslope (fun z => (C.C z).coeff j) 0 p.1 * p.2 ^ j

theorem rest_analytic : AnalyticAt ℂ C.rest (0,0) := by
  unfold rest
  apply Sites.sum_at
  intro j hj
  exact (((C.analytic _ (mem_range.mp hj)).dslope 0).comp_of_eq analyticAt_fst rfl).mul
    (analyticAt_snd.pow _)

theorem rest_zero (hn : 0 < N) : C.rest (0,0) = -1 := by
  rw [rest,sum_eq_single 0]
  · simp only [C.constant,pow_zero,mul_one,dslope_same]
    simp
  · intro j _ hj
    simp only [zero_pow hj,mul_zero]
  exact fun h => (h (mem_range.mpr hn)).elim

theorem value (z x : ℂ) : (C.C z).eval x = x^N + z * C.rest (z,x) := by
  have htop := (C.monic z).coeff_natDegree
  rw [C.degree] at htop
  rw [eval_eq_sum_range,C.degree,sum_range_succ,htop,one_mul,add_comm,rest,mul_sum]
  refine congrArg (x^N + ·) (sum_congr rfl ?_)
  intro i hi
  have h := sub_smul_dslope (fun z => (C.C z).coeff i) 0 z
  simp only [smul_eq_mul,sub_zero,C.zero,coeff_X_pow,ite_eq_right (mem_range.mp hi).ne] at h
  rw [←mul_assoc,h]

theorem root_product (z : ℂ) (v : Fin N → ℂ)
    (hi : Function.Injective v) (hr : ∀ i, (C.C z).eval (v i) = 0) :
    (∏ i, (X - Polynomial.C (v i))) = C.C z := by
  symm
  apply sub_eq_zero.mp
  change C.C z - nodal univ v = 0
  have hd : (C.C z).degree = ↑(univ : Finset (Fin N)).card := by
    rw [degree_eq_natDegree (C.monic z).ne_zero,C.degree,card_univ,Fintype.card_fin]
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero (s := univ) hi.injOn ?_ ?_
  · exact (degree_sub_lt_left (hd.trans degree_nodal.symm) (C.monic z).ne_zero
      ((C.monic z).leadingCoeff.trans nodal_monic.leadingCoeff.symm)).trans_eq hd
  intro i hi
  rw [eval_sub,hr,eval_nodal_at_node hi,sub_zero]

theorem shifts (hn : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2*N)) :
    ∃ θ : ℂ → Fin N → ℂ, AnalyticAt ℂ θ 0 ∧ θ 0 = 0 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), θ (ζ*t) = fcShiftCycle ⟨0,hn⟩ (θ t)) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), (∏ i, (X - Polynomial.C (Complex.sinh (θ t i)^2))) = C.C (t^(2*N))) := by
  obtain ⟨y,hy,h₀,hr⟩ := local_branch hn C.rest_analytic (C.rest_zero hn)
  refine ⟨shifted ζ y,shifted_analytic ζ y hy,shifted_zero _ _,shifted_cycle hn hζ _ hy,?_⟩
  have ha (j : Fin N) : Tendsto (arg ζ j) (𝓝 0) (𝓝 0) := by
    simpa [arg] using! ((continuous_const (y := ζ^j.val)).mul continuous_id).tendsto (0:ℂ)
  suffices h : ∀ᶠ t in 𝓝[≠] (0:ℂ),
      (∏ i : Fin N, (X-Polynomial.C (Complex.sinh (shifted ζ y t i)^2))) = C.C (t^(2*N)) by
    filter_upwards [eventually_nhdsWithin_iff.mp h] with t ht
    by_cases hz : t = 0
    · simp [hz,shifted_zero,zero_pow (by omega : 2*N ≠ 0),C.zero]
    exact ht hz
  filter_upwards [shifted_distinct hn hζ y hy h₀,
    (eventually_all.mpr (fun j => (ha j).eventually hr)).filter_mono nhdsWithin_le_nhds]
    with t ht he
  refine C.root_product _ _ ht (fun j => ?_)
  rw [C.value,shifted,fcDirectionShift_sinh]
  have hh := he j
  have hj : arg ζ j t ^ (2*N) = t ^ (2*N) := by
    rw [arg,mul_pow,←pow_mul,Nat.mul_comm j.val,pow_mul,hζ.pow_eq_one,one_pow,one_mul]
  rw [hj] at hh
  exact hh

end Curve
end XXZ.Step60.Free.Cycle
end
end
section
-- PhaseThreeFreeCycleAdjustment

/-! Step 60, free point §2. The kernel of c ↦ H contains the
multiples of 1+t by constants. In s=(t−1)/2 coordinates add
a multiple of X+1 to normalize the constant coefficient. -/
noncomputable section
open Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step60.Free.Cycle
open Step37 Step37.FcWronskian Lifting
variable {n : ℕ}

def adjust (Q : ℂ[X]) (z : ℂ) := Q + C (-z-Q.coeff 0)*(X+1)

theorem adjust_constant (Q : ℂ[X]) (z : ℂ) : (adjust Q z).coeff 0 = -z := by
  rw [adjust,coeff_add,coeff_C_mul]
  simp

theorem adjust_top (hn : 0<n) (y : Index n → ℂ) (z : ℂ) :
    (adjust (fcSitePolynomial n y) z).Monic ∧ (adjust (fcSitePolynomial n y) z).natDegree = 2*n := by
  obtain ⟨hm,hd⟩ := fcSitePolynomial_leading n y
  have hh : (C (-z-(fcSitePolynomial n y).coeff 0) * (X+1)).degree <
      (fcSitePolynomial n y).degree := by
    apply degree_lt_degree
    refine (natDegree_C_mul_le _ _).trans_lt ?_
    rw [natDegree_add_one,natDegree_X,hd]
    omega
  exact ⟨hm.add_of_left hh,(natDegree_add_eq_left_of_degree_lt hh).trans hd⟩

theorem adjust_zero (hn : 0<n) : adjust (fcSitePolynomial n 0) 0 = X^(2*n) := by
  have he := fcSiteShifts_prod n 0
  rw [fcSiteShifts_zero] at he
  have hz : fcSitePolynomial n 0 = X^(2*n) := by simpa using he.symm
  rw [hz,adjust,coeff_X_pow,ite_eq_right (by omega)]
  simp

theorem site_coeff {y : ℂ → Index n → ℂ} (ha : ∀ i, AnalyticAt ℂ (fun z => y z i) 0)
    (k : ℕ) (hk : k < 2*n) :
    AnalyticAt ℂ (fun z => (fcSitePolynomial n (y z)).coeff k) 0 := by
  let j : Fin (n+n) := ⟨k,by omega⟩
  have h (z : ℂ) : (fcSitePolynomial n (y z)).coeff k = y z (finSumFinEquiv.symm j) :=
    input_low (n+n) 1 _ j
  simp only [h]
  exact ha _

def curve (hn : 0 < n) (y : ℂ → Index n → ℂ) (h0 : y 0 = 0)
    (ha : ∀ i, AnalyticAt ℂ (fun z => y z i) 0) : Curve (2*n) where
  C z := adjust (fcSitePolynomial n (y z)) z
  monic z := (adjust_top hn _ _).1
  degree z := (adjust_top hn _ _).2
  zero := by rw [h0,adjust_zero hn]
  constant _ := adjust_constant _ _
  analytic := by
    intro j hj
    simp only [adjust,coeff_add,coeff_C_mul]
    exact (site_coeff ha j hj).add
      ((analyticAt_id.neg.sub (site_coeff ha 0 (by omega))).mul analyticAt_const)

theorem unchanged (θ : FcSite n) (y : Index n → ℂ) (z : ℂ)
    (he : (∏ i, (X-C (Complex.sinh (θ i)^2))) = adjust (fcSitePolynomial n y) z)
    (t : ℂ) :
    hpart t (prescribed θ t) (prescribed θ (-t)) =
      hpart t (prescribed (fcSiteShifts n y) t) (prescribed (fcSiteShifts n y) (-t)) := by
  unfold hpart prescribed s
  rw [he,fcSiteShifts_prod,adjust]
  simp only [eval_add,eval_mul,eval_X,eval_C,eval_one]
  congr 1
  ring

end XXZ.Step60.Free.Cycle
end
end
section
-- PhaseThreeFreeCycleArc

/-! Specialize the analytic signed cycle to any straight line
in the low coefficients of f, with the same fixed single nodes.
The choice made for the (1+t) term preserves the cancellation at
all spectral parameters, and hence at every moving node. -/
noncomputable section
open Polynomial Matrix Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.FreeFrame.Motion
open Step33 Step34 Step37 Step37.FcWronskian Lifting Physical
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  (M : F.Motion i q)

def along (a : F.Params i) (t : ℂ) := F.base i + t^(2*(2*n)) • a

theorem along_zero (hn : 0<n) (a : F.Params i) : along a 0 = F.base i := by
  rw [along,zero_pow (by omega : 2*(2*n) ≠ 0),zero_smul,add_zero]

theorem along_analytic (a : F.Params i) : AnalyticAt ℂ (along a) 0 :=
  analyticAt_const.add ((analyticAt_id.pow _).smul analyticAt_const)

theorem along_limit (hn : 0<n) (a : F.Params i) : Tendsto (along a) (𝓝 0) (𝓝 (F.base i)) :=
  by simpa only [along_zero hn] using (along_analytic a).continuousAt.tendsto

structure Arc (a : F.Params i) (hn : 0 < n) (ζ : ℂ) where
  θ : ℂ → FcSite n
  analytic : AnalyticAt ℂ θ 0
  zero : θ 0 = 0
  cycle : ∀ᶠ t in 𝓝 (0:ℂ), θ (ζ*t) = fcShiftCycle ⟨0,by omega⟩ (θ t)
  total : ∀ᶠ t in 𝓝 (0:ℂ), ∀ j, (M.path (along a t) j).total (θ t) 0 = 0

theorem arc_exists (a : F.Params i) (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2*(2*n))) : Nonempty (M.Arc a hn ζ) := by
  let u : ℂ → F.Params i := fun z => F.base i + z • a
  let y : ℂ → Index n → ℂ := fun z => Sites.coordinates (M.t (u z))
  have hu : u 0 = F.base i := by simp [u]
  have hu' : AnalyticAt ℂ u 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h₀ : y 0 = 0 := by
    have h : Sites.values (M.t (F.base i)) = 0 := by
      funext j
      simp [Sites.values,M.cancel_base]
    funext j
    simp only [y,hu,Sites.coordinates,Sites.changePoly,h,map_zero,coeff_zero,Pi.zero_apply]
  have ha (k) : AnalyticAt ℂ (fun z => y z k) 0 :=
    (Sites.coordinates_analytic (t := M.t) (fun j => (M.analytic_args (mode p j)).1)
      (fun j => (M.path _ j).nonzero_T) M.distinct.self_of_nhds k).comp_of_eq hu' hu
  obtain ⟨θ,ht,ht₀,hc,he⟩ := (Cycle.curve hn y h₀ ha).shifts (by omega) hζ
  refine ⟨⟨θ,ht,ht₀,hc,?_⟩⟩
  filter_upwards [he,(along_limit hn a).eventually M.total] with z hz h
  intro j
  rw [←Physical.Path.zero_total]
  rw [Cycle.unchanged _ (y (z^(2*(2*n)))) _ hz]
  exact ((M.path (along a z) j).zero_total (M.θ (along a z))).mpr (h j)

end XXZ.Step60.Free.FreeFrame.Motion
end
end
