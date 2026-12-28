import XXZ.PhaseThreeFreeSampling
import XXZ.PhaseThreeOrbitLocal
import XXZ.FcEtale
section
-- PhaseThreeFreeLinear

/-! Step 60, free point §2, the last n equations. On single
nodes first read off Vlow. At the remaining 2b nodes the
homogeneous equation becomes P V1 − R U = 0. Both sides have
degree less than 2b. Use the coprime division from
PhaseThreeOrbitLocal to show that the kernel is zero. -/
noncomputable section
open Polynomial Filter Finset Lagrange
open scoped Topology
namespace XXZ.Step60.Free.Lifting
open Step37 Step37.FcWronskian
variable {a b n : ℕ}

theorem tail_zero {d : Low a} (h : tail d = 0) : d = 0 := by
  funext i
  have e := input_low a 0 d i
  change (tail d).coeff i.val = _ at e
  rw [h,coeff_zero] at e
  exact e.symm

theorem input_along (c : ℂ) (x y : Low a) (z v : ℂ) :
    (input a c (x+z • y)).eval v = (input a c x).eval v + z * (tail y).eval v := by
  unfold tail
  induction a with
  | zero => simp [input]
  | succ a ih =>
    have h : (fun i : Fin a => (x+z • y) i.succ) =
        (fun i => x i.succ) + z • (fun i => y i.succ) := rfl
    simp only [input,h,eval_add,eval_mul,eval_C,eval_X,ih]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem tail_add (x y : Low a) : tail (x+y) = tail x + tail y := by
  apply Polynomial.funext
  intro z
  simpa only [one_smul,one_mul,eval_add,tail] using input_along 0 x y 1 z

theorem tail_smul (x : Low a) (c : ℂ) : tail (c • x) = C c * tail x := by
  have hz : tail (0 : Low a) = 0 := by
    have he := tail_add (0 : Low a) 0
    rw [zero_add] at he
    exact add_left_cancel (calc
      tail (0 : Low a) + tail 0 = tail 0 := he.symm
      _ = tail 0 + 0 := (add_zero _).symm)
  apply Polynomial.funext
  intro z
  have h := input_along 0 0 x c z
  change (tail (0 + c • x)).eval z = (tail 0).eval z + _ at h
  rw [zero_add,hz,eval_zero,zero_add] at h
  rw [eval_mul,eval_C,h]

def coeffs (d : Data a b) (w : Fin n → ℂ) : Extra a b →ₗ[ℂ] (Fin n → ℂ) where
  toFun e := fun i => part d e (w i)
  map_add' := by
    intro e u
    funext i
    simp only [part,B,V,Prod.fst_add,Prod.snd_add,tail_add,eval_add,eval_mul,
      eval_comp,eval_X,Pi.add_apply]
    ring
  map_smul' := by
    intro c e
    funext i
    simp only [part,B,V,Prod.smul_fst,Prod.smul_snd,tail_smul,eval_add,eval_mul,
      eval_comp,eval_X,eval_C,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

namespace Nodes

structure AtNodes (g : Nodes n) (J : Finset (Fin n)) (d : Data a b) : Prop where
  size : a+2*b = n
  count : J.card = 2*b
  pair : ODE.Pair (nodal J g.x) (Q b d.2) (T b d.2)
  single : ∀ j ∉ J, (head d.1).eval (g.w j) = 0 ∧
    (head d.1).eval (-g.w j) ≠ 0 ∧ (Q b d.2).eval (g.x j) ≠ 0
  free : ∀ j ∈ J, E d.1 (g.w j) ≠ 0

namespace AtNodes
variable {g : Nodes n} {J : Finset (Fin n)} {d : Data a b} (h : g.AtNodes J d)
include h

theorem coprime : IsCoprime (Q b d.2) (T b d.2) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro z
  by_cases hp : (Q b d.2).eval z = 0
  · right
    by_contra hr
    have ht : (T b d.2).eval z = 0 := by simpa using hr
    have he : (nodal J g.x).eval z = 0 := by
      simp [h.pair.wr,wronskian,hp,ht]
    by_cases hx : ∃ j ∈ J, z = g.x j
    · obtain ⟨j,hj,rfl⟩ := hx
      exact h.pair.solves.second_ne _ (ODE.simple g.distinct hj) hp ht
    exact eval_nodal_not_at_node (fun i hi e => hx ⟨i,hi,e⟩) he
  left
  simpa using hp

theorem single_zero {p : ℂ[X]} (hd : p.degree < a)
    (he : ∀ j ∉ J, p.eval (g.w j) = 0) : p = 0 := by
  have hi : Function.Injective g.w := fun i j e => g.distinct (congrArg (· ^ 2) e)
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero (s := Jᶜ) hi.injOn ?_
    (fun j hj => he j (mem_compl.mp hj))
  rw [card_compl,Fintype.card_fin,h.count,←h.size,Nat.add_sub_cancel]
  exact hd

theorem read_low {e : Extra a b} (he : coeffs d g.w e = 0) : tail e.1 = 0 := by
  apply h.single_zero (tail_deg _)
  intro i hi
  obtain ⟨hz,hn,hp⟩ := h.single i hi
  have ha : part d e (g.w i) = 0 := congrFun he i
  change (Q b d.2).eval (g.w i^2) ≠ 0 at hp
  simp only [part,E,B,V,eval_add,eval_mul,hz,mul_zero,zero_mul,sub_zero,add_zero] at ha
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp ((mul_eq_zero.mp ha).resolve_left hp)).resolve_right
    (mul_ne_zero two_ne_zero (g.nw i)))).resolve_right hn

theorem relation {e : Extra a b} (he : coeffs d g.w e = 0) (i : Fin n) (hi : i ∈ J) :
    (Q b d.2 * tail e.2.1 - T b d.2 * tail e.2.2).eval (g.x i) = 0 := by
  have hn := g.nw i
  have hp : part d e (g.w i) = 0 := congrFun he i
  have hb : B d.1 e (g.w i) = E d.1 (g.w i) * (tail e.2.1).eval (g.x i) := by
    simp only [B,E,V,h.read_low he,zero_add,eval_mul,eval_comp,eval_pow,eval_X,neg_sq,x]
    field_simp
    ring
  rw [part,hb] at hp
  rw [eval_sub,eval_mul,eval_mul]
  apply mul_left_cancel₀ (h.free i hi)
  unfold x at *
  linear_combination hp

end AtNodes
end Nodes
end XXZ.Step60.Free.Lifting
end
end
section
-- PhaseThreeFreeLinearRank

/-! Step 60, free point §2. Unique solvability of the remaining
linear system, at the same general sites as the first system. -/
noncomputable section
open Polynomial Filter Finset Lagrange
open scoped Topology
namespace XXZ.Step60.Free.Lifting.Nodes
open Step37 Step37.FcWronskian
variable {a b n : ℕ}

private theorem low_mul {p u : ℂ[X]} (hp : p.natDegree ≤ b) (hu : u.degree < b) :
    (p*u).degree < ↑(2*b) := by
  by_cases hz : u = 0
  · rw [hz,mul_zero,degree_zero];exact WithBot.bot_lt_coe _
  rw [degree_eq_natDegree hz] at hu
  have h : u.natDegree < b := by exact_mod_cast hu
  apply degree_le_natDegree.trans_lt
  exact_mod_cast (natDegree_mul_le.trans_lt (by omega) : (p*u).natDegree < 2*b)

namespace AtNodes
variable {g : Nodes n} {J : Finset (Fin n)} {d : Data a b} (h : g.AtNodes J d)
include h

theorem inj : Function.Injective (coeffs d g.w) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro e he
  have hq := Q_leading b d.2
  have hT : (T b d.2).natDegree ≤ b := by
    by_cases hz : T b d.2 = 0
    · simp [hz]
    have hh := T_degree_lt b d.2
    rw [degree_eq_natDegree hz] at hh
    exact le_of_lt (by exact_mod_cast hh)
  have hr : Q b d.2 * tail e.2.1 - T b d.2 * tail e.2.2 = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero (s := J) g.distinct.injOn ?_
      (h.relation he)
    rw [h.count]
    exact (degree_sub_le _ _).trans_lt <| max_lt
      (low_mul hq.2.le (tail_deg _)) (low_mul hT (tail_deg _))
  obtain ⟨f,hf,hg⟩ := Step61.Orbit.unique_division h.coprime (sub_eq_zero.mp hr)
  have hu : tail e.2.2 = 0 := eq_zero_of_dvd_of_degree_lt (show Q b d.2 ∣ tail e.2.2 from ⟨f,hf⟩)
    (by rw [degree_eq_natDegree hq.1.ne_zero,hq.2];exact tail_deg _)
  have hf' := (mul_eq_zero.mp (hf.symm.trans hu)).resolve_left hq.1.ne_zero
  rw [hf',mul_zero] at hg
  exact Prod.ext (tail_zero (h.read_low he)) (Prod.ext (tail_zero hg) (tail_zero hu))

theorem solve (y : Fin n → ℂ) : ∃ e : Extra a b, g.K d e = y := by
  have hd : Module.finrank ℂ (Extra a b) = Module.finrank ℂ (Fin n → ℂ) := by
    simp [Extra,Low,Module.finrank_prod]
    have := h.size
    omega
  have hs : Function.Surjective (coeffs d g.w) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp h.inj
  obtain ⟨e,he⟩ := hs (fun i => y i - E d.1 (g.w i) * W d.2 (g.x i) (g.x i))
  refine ⟨e,funext fun i => ?_⟩
  rw [K,←eq_sub_iff_add_eq',show part d e (g.w i) = _
    from congrFun he i]

theorem derivative {e v : Extra a b}
    (hv : HasDerivAt (fun z : ℂ => g.K d (e + z • v)) 0 0) : v = 0 := by
  have ht : HasDerivAt (fun z : ℂ => g.K d (e + z • v)) (coeffs d g.w v) 0 := by
    have he : (fun z : ℂ => g.K d (e + z • v)) =
        (fun z : ℂ => g.K d e + z • coeffs d g.w v) := by
      funext z i
      have hh := congrFun ((coeffs d g.w).map_add e (z • v)) i
      rw [map_smul] at hh
      exact (congrArg (E d.1 (g.w i) * W d.2 (g.x i) (g.x i) + ·) hh).trans
        (add_assoc _ _ _).symm
    rw [he]
    exact line _ _
  exact h.inj ((ht.unique hv).trans (map_zero _).symm)

end AtNodes
end XXZ.Step60.Free.Lifting.Nodes
end
end
section
-- PhaseThreeFreeLinearCenter

/-! Step 60, free point §2. The first n equations depend on
the low coefficients of P²−X Wr(P,R) and the single-site
polynomial. Differentiate them using the existing coefficient
map of PhaseThreeCenter. -/
noncomputable section
open Polynomial Filter Finset Lagrange
open scoped Topology
namespace XXZ.Step60.Free.Lifting
open Step37 Step37.FcWronskian Step37.WeightedMap
open Step61.Auxiliary (center eqIndex)
variable {a b n : ℕ}

def flatten (u : Index b → ℂ) : Low (b+b) := u ∘ finSumFinEquiv.symm
def diagram (x : Index b → ℂ) := Q b x ^ 2 - X * wronskian (Q b x) (T b x)
def output (x : Index b → ℂ) := evaluate (@center b b) x

theorem diagram_pair (x : Index b → ℂ) : ODE.Pair (diagram x) (Q b x) (T b x) := by
  obtain ⟨hm,hd⟩ := Q_leading b x
  refine ⟨hm,?_,rfl⟩
  rw [degree_eq_natDegree hm.ne_zero,hd]
  exact T_degree_lt b x

-- As in PhaseThreeFreeMatching.monic_output, using the strict
-- degree bound for the Wronskian.
private theorem leading {P R : ℂ[X]} (hm : P.Monic) (hl : R.degree < P.degree) :
    (P^2-X*wronskian P R).Monic := by
  apply (hm.pow 2).sub_of_left
  by_cases hw : wronskian P R = 0
  · rw [hw,mul_zero,degree_zero]
    exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (hm.pow 2).ne_zero)
  have hr : R ≠ 0 := by
    intro hr
    exact hw (by rw [hr,wronskian_zero_right])
  have hlt : R.natDegree < P.natDegree := (natDegree_lt_natDegree_iff hr).mpr hl
  have hw' := natDegree_wronskian_lt_add hw
  rw [sq,mul_comm X,degree_mul_X,degree_mul (p := P) (q := P),degree_eq_natDegree hw,
    degree_eq_natDegree hm.ne_zero]
  exact_mod_cast (show (wronskian P R).natDegree + 1 < P.natDegree + P.natDegree by omega)

theorem diagram_head (x : Index b → ℂ) :
    diagram x = head (flatten (output x)) := by
  have he : ODE.coord b (Q b x) (T b x) = x := by
    funext i
    cases i with
    | inl i => exact input_low _ 1 _ i
    | inr i => exact input_low _ 0 _ i
  have hp := diagram_pair x
  have hm : (diagram x).Monic := leading hp.monic hp.lower
  have hd : (diagram x).degree = ↑(2*b) := by
    rw [hp.degree,degree_eq_natDegree hp.monic.ne_zero,(Q_leading b x).2,two_mul,Nat.cast_add]
  have hn : (diagram x).natDegree = b+b := by
    rw [degree_eq_natDegree hm.ne_zero,two_mul] at hd
    exact_mod_cast hd
  convert (head_coeff hm hn).symm using 2
  funext i
  have hh := hp.eval_coord hd (finSumFinEquiv.symm i)
  rw [he,eqIndex,Equiv.apply_symm_apply] at hh
  exact hh

theorem input_deriv {x : ℂ → Low a} {v : Low a}
    (h : ∀ i, HasDerivAt (fun z => x z i) (v i) 0) (t c : ℂ) :
    HasDerivAt (fun z => (input a c (x z)).eval t) ((tail v).eval t) 0 := by
  unfold tail
  induction a with
  | zero => simpa [input] using hasDerivAt_const (0:ℂ) c
  | succ a ih =>
    simp only [input,eval_add,eval_mul,eval_X,eval_C]
    exact ((ih (x := fun z i => x z i.succ) (v := fun i => v i.succ)
      (fun i => h i.succ)).const_mul t).add (h 0)

theorem diagram_deriv (x v : Index b → ℂ) (t : ℂ) :
    HasDerivAt (fun z : ℂ => (diagram (x + z • v)).eval t)
      ((tail (flatten (fderiv ℂ output x v))).eval t) 0 := by
  have hh : Differentiable ℂ (@output b) := differentiable_eval (@center b b)
  have hd : HasDerivAt (fun z : ℂ => output (x + z • v)) (fderiv ℂ output x v) 0 := by
    simpa only [zero_smul,add_zero] using!
      (hh (x + (0:ℂ) • v)).hasFDerivAt.comp_hasDerivAt
        (f := fun z : ℂ => x + z • v) 0 (line x v)
  simp_rw [diagram_head]
  exact input_deriv (x := fun z : ℂ => flatten (output (x + z • v)))
    (fun i => hasDerivAt_pi.mp hd (finSumFinEquiv.symm i)) t 1

namespace Nodes
variable (g : Nodes n)

theorem H_value (d : Data a b) (i : Fin n) :
    g.H d i = E d.1 (g.w i) * (diagram d.2).eval (g.x i) := by
  rw [H,W_diag,diagram,eval_sub,eval_mul,eval_pow,eval_X]

def dE (x v : Low a) (w : ℂ) :=
  (tail v).eval w * (head x).eval (-w) + (head x).eval w * (tail v).eval (-w)

theorem H_deriv (d v : Data a b) (i : Fin n) :
    HasDerivAt (fun z : ℂ => g.H (d + z • v) i)
      (dE d.1 v.1 (g.w i) * (diagram d.2).eval (g.x i) +
        E d.1 (g.w i) * (tail (flatten (fderiv ℂ output d.2 v.2))).eval (g.x i)) 0 := by
  have hd (t : ℂ) : HasDerivAt (fun z : ℂ => (head (d.1 + z • v.1)).eval t)
      ((tail v.1).eval t) 0 :=
    input_deriv (x := fun z : ℂ => d.1 + z • v.1) (hasDerivAt_pi.mp (line _ _)) t 1
  simp only [H_value,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  simpa only [zero_smul,add_zero,Pi.mul_apply,E,dE] using!
    ((hd (g.w i)).mul (hd (-g.w i))).mul (diagram_deriv d.2 v.2 (g.x i))

end Nodes
end XXZ.Step60.Free.Lifting
end
end
section
-- PhaseThreeFreeLinearKernel

/-! Step 60, free point §2. At critical values the following
Jacobian argument is not needed. Those values are excluded in
nearby coefficient space. -/
noncomputable section
open Polynomial Filter Finset Lagrange
open scoped Topology
namespace XXZ.Step60.Free.Lifting.Nodes
open Step37 Step37.FcWronskian
variable {a b n : ℕ}

namespace AtNodes
variable {g : Nodes n} {J : Finset (Fin n)} {d : Data a b} (h : g.AtNodes J d)
include h

theorem H_zero : g.H d = 0 := by
  funext i
  rw [H_value,show diagram d.2 = _ from h.pair.wr.symm]
  by_cases hi : i ∈ J
  · rw [eval_nodal_at_node hi,mul_zero];rfl
  rw [E,(h.single i hi).1,zero_mul,zero_mul];rfl

theorem kernel {v : Data a b} (hf : Function.Injective (fderiv ℂ output d.2))
    (hv : HasDerivAt (fun z : ℂ => g.H (d + z • v)) 0 0) : v = 0 := by
  have he (i : Fin n) := (g.H_deriv d v i).unique (hasDerivAt_pi.mp hv i)
  simp only [Pi.zero_apply, show diagram d.2 = _ from h.pair.wr.symm] at he
  refine Prod.ext (tail_zero <| h.single_zero (tail_deg _) ?_) (hf ?_)
  · intro i hi
    have ha := he i
    simp only [E,dE,(h.single i hi).1,zero_mul,add_zero] at ha
    have hn : (nodal J g.x).eval (g.x i) ≠ 0 :=
      eval_nodal_not_at_node (fun j hj e => hi (g.distinct e ▸ hj))
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hn)).resolve_right (h.single i hi).2.1
  have ht : tail (flatten (fderiv ℂ output d.2 v.2)) = 0 := by
    apply eq_zero_of_degree_lt_of_eval_index_eq_zero (s := J) g.distinct.injOn
    · rw [h.count,two_mul]
      exact tail_deg _
    intro i hi
    have ha := he i
    rw [eval_nodal_at_node hi,mul_zero,zero_add] at ha
    exact (mul_eq_zero.mp ha).resolve_left (h.free i hi)
  change fderiv ℂ output d.2 v.2 = fderiv ℂ output d.2 0
  rw [map_zero]
  funext i
  simpa only [flatten,Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply] using
    congrFun (tail_zero ht) (finSumFinEquiv i)

theorem lift (θ : FcSite n) (ht : (g.target θ).1 = 0)
    (hf : Function.Injective (fderiv ℂ output d.2)) :
    Nonempty (Physical.Lift n θ (head d.1) (Q b d.2)) := by
  obtain ⟨e,he⟩ := h.solve (g.target θ).2
  refine g.lift_of_kernel h.size θ (d,e) (q_zero _) ?_ ?_
  · rw [base]
    exact Prod.ext (h.H_zero.trans ht.symm) he
  rintro ⟨v,u⟩ hv
  simp only [base,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] at hv
  have hh := (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)).hasFDerivAt.comp_hasDerivAt 0 hv
  have hv0 : v = 0 := h.kernel hf hh
  subst v
  simp only [smul_zero,add_zero] at hv
  have hk := (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ)).hasFDerivAt.comp_hasDerivAt 0 hv
  exact Prod.ext rfl (h.derivative (e := e) (v := u) hk)

end AtNodes
end XXZ.Step60.Free.Lifting.Nodes
end
end
section
-- PhaseThreeFreeLinearGeneric

/-! Step 60, free point §2. Keep the single nodes fixed while
varying f. One exceptional polynomial excludes the critical
values and the incidences P(l_j)=0 at these fixed nodes. Neither
condition is imposed on the homogeneous value. -/
noncomputable section
open Polynomial Filter Finset Lagrange
open scoped Topology
namespace XXZ.Step60.Free.Lifting
open Step37 Step37.FcWronskian Step37.FcPairing
open Step61.Auxiliary (center center_free)
variable {a b n : ℕ}

theorem T_coord {f P R : ℂ[X]} (h : ODE.Pair f P R) (hf : f.degree = ↑(2*b)) :
    T b (ODE.coord b P R) = R := by
  have hl := h.lower
  rw [degree_eq_natDegree h.monic.ne_zero,h.natDegree hf] at hl
  rw [degree_lt_iff_coeff_zero] at hl
  ext k
  unfold T
  rcases lt_trichotomy k b with hk | hk | hk
  · let i : Fin b := ⟨k,hk⟩
    rw [input_low _ _ _ i]
    rfl
  · subst k
    rw [input_top,hl _ le_rfl]
  rw [input_high _ _ _ k hk,hl _ hk.le]

structure Conditions (g : Nodes n) (J : Finset (Fin n)) (θ : FcSite n)
    (b : ℕ) (u : Index b → ℂ) (s : Fin n → ℂ) (D f : ℂ[X]) : Prop where
  size : D.natDegree+2*b = n
  count : J.card = 2*b
  monic : D.Monic
  nodes : nodal J g.x = f
  coordinates : ODE.low b f = u
  single : ∀ j ∉ J, D.eval (g.w j) = 0 ∧ D.eval (-g.w j) ≠ 0 ∧ g.x j = s j
  free : ∀ j ∈ J, D.eval (g.w j) ≠ 0 ∧ D.eval (-g.w j) ≠ 0
  target : (g.target θ).1 = 0

def AllLifts (b : ℕ) (s : Fin n → ℂ) (u : Index b → ℂ) : Prop :=
  ∀ (g : Nodes n) J θ D f, Conditions g J θ b u s D f →
    ∀ P R, ODE.Pair f P R → Nonempty (Physical.Lift n θ D P)

theorem generic_lift (b : ℕ) (s : Fin n → ℂ) : imposed (AllLifts b s) := by
  have hfin := (center_free (p := b) le_rfl).1
  have hreg : imposed (fun u : Index b → ℂ => ∀ x, output x = u →
      Function.Bijective (fderiv ℂ output x)) := by
    obtain ⟨p,hp,h⟩ := WeightedMap.generic_fderiv (@center b b)
    exact ⟨p,hp,fun u hu x he => h u x hu (congrFun he)⟩
  refine (hreg.and (imposed_all fun j => ODE.generic_nodes b (s j))).imp ?_
  rintro u ⟨hi,ha⟩ g J θ D f h P R hpr
  have hd : f.degree = ↑(2*b) := by rw [←h.nodes,degree_nodal,h.count]
  let y := ODE.coord b P R
  have hq : Q b y = P := ODE.Q_coord hpr hd
  have ht : T b y = R := T_coord hpr hd
  have he : output y = u := (show output y = ODE.low b f from funext (hpr.eval_coord hd)).trans
    h.coordinates
  let d : Low D.natDegree := fun i => D.coeff i.val
  have hh : head d = D := head_coeff h.monic rfl
  have hs : g.AtNodes J (d,y) := by
    refine ⟨h.size,h.count,?_,?_,?_⟩
    · simpa only [hq,ht,h.nodes] using! hpr
    · intro j hj
      obtain ⟨h₁,h₂,h₃⟩ := h.single j hj
      change (head d).eval _ = _ ∧ (head d).eval _ ≠ _ ∧ (Q b y).eval _ ≠ _
      rw [hh,hq,h₃]
      exact ⟨h₁,h₂,(ha j f P R hd h.coordinates hpr).1⟩
    intro j hj
    obtain ⟨h₁,h₂⟩ := h.free j hj
    change E d _ ≠ 0
    rw [E,hh]
    exact mul_ne_zero h₁ h₂
  simpa only [hh,hq] using! hs.lift θ h.target (hi y he).1

end XXZ.Step60.Free.Lifting
end
end
