import XXZ.PhaseThreeFreeReflection
import Mathlib.RingTheory.Algebraic.Integral
section
-- PhaseThreeFreeMovingExclude

/-! Step 60 free point §§2,4. For general ordered sites the
squared single nodes move with the free nodes. We need to avoid
the zero of P at a moving scalar s, by a polynomial in s and the
target coefficients. The resulting polynomial must remain nonzero
as a polynomial in the target coefficients when s is specialized
to its homogeneous value. Use Polynomial.exists_dvd_map_of_isAlgebraic
and strip any common factor s−s₀ on the target side. -/
noncomputable section
open Polynomial
namespace XXZ.Step60.Free.Exclude
open Step37 Step37.WeightedMap

theorem strip {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (φ : R →+* S) (c : R) {P : S[X]} (hp : P.eval (φ c) ≠ 0)
    (h : ∃ q : R[X], q ≠ 0 ∧ P ∣ q.map φ) :
    ∃ q : R[X], q.eval c ≠ 0 ∧ P ∣ q.map φ := by
  classical
  have hs : ∃ d : ℕ, ∃ q : R[X], q.natDegree = d ∧ q ≠ 0 ∧ P ∣ q.map φ := by
    obtain ⟨q,hq,h⟩ := h
    exact ⟨_,q,rfl,hq,h⟩
  obtain ⟨q,hd,hq,hdiv⟩ := Nat.find_spec hs
  refine ⟨q,?_,hdiv⟩
  intro he
  obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr (show q.IsRoot c from he)
  obtain ⟨v,hv⟩ := hdiv
  have he' : (q.map φ).eval (φ c) = 0 := by
    rw [eval_map,eval₂_at_apply,he,map_zero]
  rw [hv,eval_mul] at he'
  obtain ⟨w,hw⟩ := dvd_iff_isRoot.mpr (show v.IsRoot (φ c) from (mul_eq_zero.mp he').resolve_left hp)
  have hu' : P ∣ u.map φ := by
    refine ⟨w,?_⟩
    apply mul_left_cancel₀ (X_sub_C_ne_zero (φ c))
    rw [hu,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,hw,mul_left_comm P] at hv
    exact hv
  have hn : u ≠ 0 := by intro hz; exact hq (by rw [hu,hz,mul_zero])
  have hm := Nat.find_min' hs (m:=u.natDegree) ⟨u,rfl,hn,hu'⟩
  rw [hu,natDegree_mul (X_sub_C_ne_zero c) hn,natDegree_X_sub_C] at hd
  omega

variable {β : Type} [Fintype β]
local notation "A" => MvPolynomial β ℂ

theorem moving (f : β → A) [Module.Finite (ring f) (A)]
    (s₀ : ℂ) (p : A[X]) (hp : p.eval (MvPolynomial.C s₀) ≠ 0) :
    ∃ q : A[X], q.eval (MvPolynomial.C s₀) ≠ 0 ∧
      ∀ (y x : β → ℂ), evaluate f x = y → ∀ s,
        (q.map (MvPolynomial.eval y)).eval s ≠ 0 →
        (p.map (MvPolynomial.eval x)).eval s ≠ 0 := by
  let φ := (MvPolynomial.aeval (R:=ℂ) f).toRingHom
  have hc : φ (MvPolynomial.C s₀) = MvPolynomial.C s₀ := MvPolynomial.aeval_C _ _
  have hfinite : Algebra.IsIntegral (ring f) (A) := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsAlgebraic (ring f) (A) := Algebra.IsIntegral.isAlgebraic
  have h₀ : p ≠ 0 := by intro h; exact hp (by rw [h,eval_zero])
  obtain ⟨g,hg,hg'⟩ := Polynomial.exists_dvd_map_of_isAlgebraic (R:=ring f) h₀
  let e := (independent f).aevalEquiv
  let ψ := e.symm.toRingEquiv.toRingHom
  have he : φ.comp ψ = algebraMap (ring f) (A) := by
    apply RingHom.ext
    intro x
    change MvPolynomial.aeval (R:=ℂ) f (e.symm x) = _
    rw [← (independent f).algebraMap_aevalEquiv]
    exact congrArg (algebraMap (ring f) (A)) (e.apply_symm_apply x)
  have hn : g.map ψ ≠ 0 :=
    (Polynomial.map_ne_zero_iff (show Function.Injective ψ from e.symm.injective)).mpr hg
  have hdiv : p ∣ (g.map ψ).map φ := by rw [Polynomial.map_map,he]; exact hg'
  obtain ⟨q,hq,hq'⟩ := strip φ (MvPolynomial.C s₀) (P:=p) (by rwa [hc])
    ⟨_,hn,hdiv⟩
  refine ⟨q,hq,fun y x hx s hs h => ?_⟩
  have hm : (MvPolynomial.eval x).comp φ = MvPolynomial.eval y := by
    have h : (MvPolynomial.aeval (R:=ℂ) x).comp (MvPolynomial.aeval f) =
        MvPolynomial.aeval y := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_eq_eval]
      exact congrFun hx j
    apply RingHom.ext
    intro v
    exact DFunLike.congr_fun h v
  obtain ⟨u,hu⟩ := hq'
  have hv := congrArg (fun P : A[X] => P.map (MvPolynomial.eval x)) hu
  simp only [Polynomial.map_map,hm,Polynomial.map_mul] at hv
  exact hs (by rw [hv,eval_mul,h,zero_mul])

end XXZ.Step60.Free.Exclude
end
end
section
-- PhaseThreeFreeMovingFirst

/-! Put the polynomial Q defining the first coordinate of (4)
over the polynomial ring in its coordinates. Its value at any
fixed point is nonzero as a polynomial in the coordinates. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step60.Free.Exclude
open Step37 Step37.FcWronskian Step37.FcPairing Step37.WeightedMap
open Step61.Auxiliary (center center_free)

variable {b : ℕ}
abbrev Base (b : ℕ) := MvPolynomial (Index b) ℂ

def horner {A : Type} [CommRing A] : (n : ℕ) → (Fin n → A) → A[X]
  | 0, _ => 1
  | n+1, u => X * horner n (fun i => u i.succ) + C (u 0)

theorem horner_map {A : Type} [CommRing A] (φ : A →+* ℂ)
    (n : ℕ) (u : Fin n → A) : (horner n u).map φ = input n 1 (fun i => φ (u i)) := by
  induction n with
  | zero => simp [horner,input]
  | succ n ih => rw [horner,Polynomial.map_add,Polynomial.map_mul,map_X,map_C,ih,input]

def first (b : ℕ) : (Base b)[X] := horner b (fun i => MvPolynomial.X (Sum.inl i))

theorem first_map (y : Index b → ℂ) :
    (first b).map (MvPolynomial.eval y) = Q b y := by
  simp [first,horner_map,Q,Function.comp_def]

theorem first_ne (s : ℂ) : (first b).eval (MvPolynomial.C s) ≠ 0 := by
  obtain ⟨p,hp,hg⟩ := ODE.generic_P b s
  obtain ⟨y,hy⟩ := (fc_dense_nonzero hp).nonempty
  intro h
  apply (hg y hy).1
  have he := congrArg (MvPolynomial.eval y) h
  rw [← Polynomial.eval_map_apply,MvPolynomial.eval_C,first_map,map_zero] at he
  exact he

theorem point (b : ℕ) (s₀ : ℂ) :
    ∃ g : (Base b)[X], g.eval (MvPolynomial.C s₀) ≠ 0 ∧
      ∀ (u x : Index b → ℂ), Lifting.output x = u → ∀ s : ℂ,
        (g.map (MvPolynomial.eval u)).eval s ≠ 0 → (Q b x).eval s ≠ 0 := by
  have hfin := (center_free (p:=b) le_rfl).1
  obtain ⟨g,hg,he⟩ := moving (@center b b) s₀ (first b) (first_ne s₀)
  exact ⟨g,hg,fun u x hu s hs => by simpa only [first_map] using he u x hu s hs⟩

end XXZ.Step60.Free.Exclude
end
end
section
-- PhaseThreeFreeMovingTest

/-! The polynomial conditions over moving single points specialize
to a principal open set of low coefficients when all singles are
fixed. This is the specialization available on the ordered curves. -/
noncomputable section
open Polynomial Filter Finset Lagrange
open scoped Topology
namespace XXZ.Step60.Free.Exclude
open Step37 Step37.FcWronskian Step37.FcPairing Step37.WeightedMap Lifting
open Step61.Auxiliary (center center_free)
variable {n b : ℕ}

def Regular (s : Fin n → ℂ) (c : ℂ) (u : Index b → ℂ) :=
  Compression.Full b u ∧ AllLifts b s u ∧
    ∀ f P R : ℂ[X], f.degree = ↑(2*b) → ODE.low b f = u →
      ODE.Pair f P R → ODE.Admissible c P

structure Test (b : ℕ) (s₀ : Fin n → ℂ) (c : ℂ) where
  p : Base b
  g : Fin n → (Base b)[X]
  nonzero : p ≠ 0
  first : ∀ j, (g j).eval (MvPolynomial.C (s₀ j)) ≠ 0
  good : ∀ (s : Fin n → ℂ) (u : Index b → ℂ), MvPolynomial.eval u p ≠ 0 →
    (∀ j, ((g j).map (MvPolynomial.eval u)).eval (s j) ≠ 0) → Regular s c u

theorem test_exists (b : ℕ) (s₀ : Fin n → ℂ) (c : ℂ) : Nonempty (Test b s₀ c) := by
  have hfin := (center_free (p := b) le_rfl).1
  have hreg : imposed (fun u : Index b → ℂ => ∀ x, output x = u →
      Function.Bijective (fderiv ℂ output x)) := by
    obtain ⟨p,hp,h⟩ := WeightedMap.generic_fderiv (@center b b)
    exact ⟨p,hp,fun u hu x he => h u x hu (congrFun he)⟩
  obtain ⟨p,hp,hg⟩ := (Compression.full_generic b).and (hreg.and (ODE.generic_nodes b c))
  choose g h₀ he using fun j => point b (s₀ j)
  refine ⟨⟨p,g,hp,h₀,?_⟩⟩
  intro s u hu hv
  obtain ⟨hf,hi,ha⟩ := hg u hu
  refine ⟨hf,?_,ha⟩
  intro G J θ D f h P R hpr
  have hd : f.degree = ↑(2*b) := by rw [←h.nodes,degree_nodal,h.count]
  let y := ODE.coord b P R
  have hq : Q b y = P := ODE.Q_coord hpr hd
  have ht : T b y = R := T_coord hpr hd
  have hout : output y = u := (show output y = ODE.low b f from funext (hpr.eval_coord hd)).trans
    h.coordinates
  let d : Low D.natDegree := fun i => D.coeff i.val
  have hh : head d = D := head_coeff h.monic rfl
  have hs : G.AtNodes J (d,y) := by
    refine ⟨h.size,h.count,?_,?_,?_⟩
    · simpa only [hq,ht,h.nodes] using! hpr
    · intro j hj
      obtain ⟨h₁,h₂,h₃⟩ := h.single j hj
      change (head d).eval _ = _ ∧ (head d).eval _ ≠ _ ∧ (Q b y).eval _ ≠ _
      rw [hh,h₃]
      exact ⟨h₁,h₂,he j u y hout (s j) (hv j)⟩
    intro j hj
    obtain ⟨h₁,h₂⟩ := h.free j hj
    change E d _ ≠ 0
    rw [E,hh]
    exact mul_ne_zero h₁ h₂
  simpa only [hh,hq] using! hs.lift θ h.target (hi y hout).1

namespace Test
variable {s₀ : Fin n → ℂ} {c : ℂ} (H : Test b s₀ c)

def value (s : Fin n → ℂ) (u : Index b → ℂ) := MvPolynomial.eval u H.p *
    ∏ j, ((H.g j).map (MvPolynomial.eval u)).eval (s j)

def base : Base b := H.p * ∏ j, (H.g j).eval (MvPolynomial.C (s₀ j))

theorem base_ne : H.base ≠ 0 := mul_ne_zero H.nonzero (prod_ne_zero_iff.mpr fun j _ => H.first j)

theorem base_value (u : Index b → ℂ) : MvPolynomial.eval u H.base = H.value s₀ u := by
  rw [base,value,map_mul,map_prod]
  congr 1
  exact prod_congr rfl fun j _ => by rw [←Polynomial.eval_map_apply,MvPolynomial.eval_C]

theorem ok (s : Fin n → ℂ) (u : Index b → ℂ) (h : H.value s u ≠ 0) : Regular s c u := by
  rw [value,mul_ne_zero_iff,prod_ne_zero_iff] at h
  exact H.good s u h.1 (fun j => h.2 j (mem_univ _))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {x : V} {u : V → Index b → ℂ} {s : V → Fin n → ℂ}

theorem analytic (hs : ∀ j, AnalyticAt ℂ (fun t => s t j) x)
    (hu : ∀ j, AnalyticAt ℂ (fun t => u t j) x) :
    AnalyticAt ℂ (fun t => H.value (s t) (u t)) x := by
  have hp (p : Base b) : AnalyticAt ℂ (fun t => MvPolynomial.eval (u t) p) x := by
    exact AnalyticAt.aeval_mvPolynomial (f:=u) hu p
  refine (hp _).mul (Finset.univ.analyticAt_fun_prod fun j _ => ?_)
  generalize H.g j = g
  induction g using Polynomial.induction_on with
  | C a => simp only [map_C,eval_C];exact hp _
  | add p q h k => simp only [Polynomial.map_add,eval_add];exact h.add k
  | monomial k a _ =>
    simp only [Polynomial.map_mul,map_X,Polynomial.map_pow,map_C,eval_mul,eval_pow,eval_X,eval_C]
    exact (hp _).mul ((hs j).pow _)

end Test
end XXZ.Step60.Free.Exclude
end
end
section
-- PhaseThreeFreeMovingIdentity

/-! Step 60 free point §4. An analytic identity valid near zero
on purely imaginary shifts extends one coordinate at a time.
A single scalar analytic exceptional condition is allowed. -/
noncomputable section
open Metric Filter Complex
open scoped Topology ComplexConjugate Matrix.Norms.Operator
namespace XXZ.Step60.Free.Reflection

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem one_variable {f : ℂ → V} {r : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ f (ball 0 r))
    (hz : ∀ z ∈ ball 0 r, conj z = -z → f z = 0) :
    ∀ z ∈ ball 0 r, f z = 0 := by
  have h0 := mem_ball_self (x:=(0:ℂ)) hr
  have he : f =ᶠ[𝓝 0] (fun _ => 0) := by
    rcases (ha 0 h0).eventually_eq_zero_or_eventually_ne_zero with h|h
    · exact h
    have h' := (eventually_nhdsWithin_iff.mp h).and (eventually_mem_set.mpr (ball_mem_nhds 0 hr))
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp h'
    let z : ℂ := (ε/2 : ℝ) * I
    have hn : ‖z‖ = ε/2 := by
      unfold z
      rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg (by positivity)]
    have hne : z ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne (by positivity))
    obtain ⟨h₁,h₂⟩ := hsub (show z ∈ ball 0 ε by rw [mem_ball,dist_zero_right,hn];linarith)
    exact False.elim (h₁ hne (hz z h₂ (by simp [z,map_ofNat])))
  exact fun _ h => ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0:ℂ) r).isPreconnected h0 he h

variable {L : ℕ}

def Imaginary (θ : Shifts L) := ∀ j, conj (θ j) = -θ j

theorem from_imaginary {f : Shifts L → V} (ha : AnalyticAt ℂ f 0)
    (hz : ∀ᶠ θ in 𝓝 (0:Shifts L), Imaginary θ → f θ = 0) :
    ∀ᶠ θ in 𝓝 (0:Shifts L), f θ = 0 := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hz)
  have h (s : Finset (Fin L)) : ∀ θ ∈ ball (0:Shifts L) r, (∀ j ∉ s,
      conj (θ j) = -θ j) → f θ = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun θ hθ h => (hsub hθ).2 (fun j => h j (by simp))
    | @insert i s hi ih =>
      intro θ hθ hp
      have hθ' := hθ
      rw [ball_pi 0 hr] at hθ'
      let w : ℂ → Shifts L := Function.update θ i
      have hw (t) (ht : t ∈ ball 0 r) : w t ∈ ball (0:Shifts L) r := by
        rw [ball_pi 0 hr]
        intro j hj
        by_cases he : j = i
        · subst j
          simpa only [w,Function.update_self,Pi.zero_apply] using ht
        rw [show w t j = θ j from Function.update_of_ne he _ _]
        exact hθ' j hj
      have hg : AnalyticOnNhd ℂ (fun t => f (w t)) (ball 0 r) := by
        intro t ht
        apply (hsub (hw t ht)).1.comp (f:=w)
        apply analyticAt_pi_iff.mpr
        intro j
        by_cases he : j = i
        · simp only [he,Function.update_self];exact analyticAt_id
        simp only [Function.update_of_ne he];exact analyticAt_const
      have he (t) (ht : t ∈ ball 0 r) (hu : conj t = -t) : f (w t) = 0 := by
        apply ih _ (hw t ht)
        intro j hj
        by_cases he : j = i
        · simpa only [he,w,Function.update_self] using hu
        simp only [w,Function.update_of_ne he]
        exact hp j (by simp [he,hj])
      have hh := one_variable hr hg he (θ i) (hθ' i (Set.mem_univ i))
      simpa [w] using hh
  filter_upwards [ball_mem_nhds (0 : Shifts L) hr] with θ hθ
  exact h Finset.univ θ hθ (by simp)

theorem outside_zero {f : Shifts L → V} {p : Shifts L → ℂ}
    (hf : AnalyticAt ℂ f 0) (hp : AnalyticAt ℂ p 0)
    (hn : ∃ᶠ θ in 𝓝 (0:Shifts L), p θ ≠ 0)
    (hz : ∀ᶠ θ in 𝓝 (0:Shifts L), Imaginary θ → p θ ≠ 0 → f θ = 0) :
    ∀ᶠ θ in 𝓝 (0:Shifts L), f θ = 0 := by
  have h : ∀ᶠ θ in 𝓝 (0:Shifts L), p θ • f θ = 0 := by
    apply from_imaginary (f:=fun θ => p θ • f θ) (hp.smul hf)
    filter_upwards [hz] with θ hθ he
    by_cases h : p θ = 0
    · rw [h,zero_smul]
    rw [hθ he h,smul_zero]
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and (hp.eventually_continuousAt.and h))
  obtain ⟨θ,hθ,he⟩ := (hn.and_eventually (eventually_mem_set.mpr (ball_mem_nhds 0 hr))).exists
  have ha : AnalyticOnNhd ℂ f (ball 0 r) := fun _ hy => (hsub hy).1
  have hv : f =ᶠ[𝓝 θ] (fun _ => 0) := by
    filter_upwards [(hsub he).2.1.eventually_ne hθ,isOpen_ball.mem_nhds he] with y hy hy'
    exact (smul_eq_zero.mp (hsub hy').2.2).resolve_left hy
  filter_upwards [ball_mem_nhds (0:Shifts L) hr] with y hy
  exact ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0:Shifts L) r).isPreconnected he hv hy

end XXZ.Step60.Free.Reflection
end
end
