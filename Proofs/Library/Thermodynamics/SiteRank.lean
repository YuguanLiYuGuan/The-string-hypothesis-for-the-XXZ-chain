import XXZ.PhaseFourSiteCommon
import XXZ.PhaseFourSiteJet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Step 61 resolve §5. Distinct residual polynomials R index exactly
the distinct transfer eigenvalues at the centre. Multiplicities of
the complete solutions are not used in this statement. -/
noncomputable section
open Polynomial Matrix Complex Filter Finset
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Direct Step60.Fusion Step60.Free Orbit
  Chart Fixed Fixed.Comparison

variable {n m d : ℕ} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    {α : ℂ} {a b R S : ℂ[X]}

structure Residual (m d : ℕ) (a R : ℂ[X]) : Prop where
  monic : R.Monic
  nodiv : NoOrbit (orbitLambda m d) R
  poly : ∃ P : ℂ[X], P.Monic ∧ a = R * P.comp (orbitLambda m d)

theorem RegularPair.residual {p q : ℂ → ℂ[X]} (h : RegularPair n m d p q)
    (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ R, Residual m d (p (angle d m)) R ∧
      ∃ P V : ℂ[X], IsCoprime P V ∧ p (angle d m) = R * P.comp (orbitLambda m d) ∧
        q (angle d m) = R * V.comp (orbitLambda m d) := by
  obtain ⟨R,P,V,hR,hP,hno,ha,hb,-⟩ := h.center.factorization hm hd
  exact ⟨R,⟨hR,hno,P,hP,ha⟩,P,V,h.coprime hm hd ha hb,ha,hb⟩

theorem Residual.shifts (ha : Residual m d a R) (hb : Residual m d b R)
    (hm : 0 < m) : EqualShifts a b (angle d m) := by
  obtain ⟨P,_,rfl⟩ := ha.poly
  obtain ⟨V,_,rfl⟩ := hb.poly
  intro v
  obtain ⟨h1,h2⟩ := orbit_values (angle_eq hm d) v
  simp only [eval_mul,eval_comp,h1,h2]
  ring

theorem Residual.unique (ha : Residual m d a R) (hb : Residual m d b S)
    (hm : 0 < m) (hd : d.Coprime m) (ha' : a.Monic) (hb' : b.Monic)
    (he : EqualShifts a b (angle d m)) : R = S := by
  obtain ⟨T,P,V,hT,hP,hno,hb0,ha0,-⟩ :=
    complete_orbits hm hd he hb' ((-1:ℂ)^d * (orbitZ m).eval (-1))
  obtain ⟨p,hp,hb1⟩ := hb.poly
  obtain ⟨v,hv,ha1⟩ := ha.poly
  have hz : 0 < (orbitLambda m d).natDegree := by rw [(lambda_lead hm d).2];exact hm
  have hn : V ≠ 0 := by
    intro h
    rw [h,zero_comp,mul_zero] at ha0
    exact ha'.ne_zero ha0
  have h1 := NoOrbit.unique hz ha.nodiv hno ha.monic hT hv.ne_zero hn (ha1.symm.trans ha0)
  have h2 := NoOrbit.unique hz hb.nodiv hno hb.monic hT hp.ne_zero hP.ne_zero (hb1.symm.trans hb0)
  exact h1.1.trans h2.1.symm

theorem same_shifts (hn : 0 < n) (hs : sinh α ≠ 0)
    {f : ℂ → ℂ} (ha : a.IsMonicOfDegree n) (hb : b.IsMonicOfDegree n)
    (h₁ : solves n α f a) (h₂ : solves n α f b) : EqualShifts a b α := by
  have h0 := shift_zero hs (FirstOrder.low hn ha hb hs) (solves.shift_relation hs h₁ h₂)
  exact w_shift h0

theorem same_transfer (hs : sinh α ≠ 0) {f g : ℂ → ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hf : AnalyticOnNhd ℂ f Set.univ)
    (hg : AnalyticOnNhd ℂ g Set.univ) (h₁ : solves n α f a) (h₂ : solves n α g b)
    (he : EqualShifts a b α) : f = g := by
  have hz := (dense_eval α a ha).inter_of_isOpen_left (dense_eval α b hb) (open_eval _ _)
  have hu : IsOpen {u : ℂ | sinh (2*u+α) ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  obtain ⟨v,hv,ha',hb'⟩ := dense_iff_inter_open.mp hz _ hu ⟨0,by simpa using hs⟩
  apply hf.eq_of_eventuallyEq hg (z₀:=v)
  filter_upwards [hu.mem_nhds hv,(open_eval _ _).mem_nhds ha',
    (open_eval _ _).mem_nhds hb'] with u hu' hau hbu
  have eq : numeratorD (n:=n) 0 α u*detShift α a b (u+α) -
      numeratorA (n:=n) 0 α u*detShift α a b u =
      (f u-g u)*normDen n α u*a.eval (s (u+α/2))*b.eval (s (u+α/2)) := by
    rw [detShift,detShift,show u+α+α/2=u+3*α/2 by ring,show u+α-α/2=u+α/2 by ring]
    linear_combination a.eval (s (u+α/2)) * h₂ u - b.eval (s (u+α/2)) * h₁ u
  have hs' (w : ℂ) : detShift α a b w = 0 := sub_eq_zero.mpr (he w)
  rw [hs',hs',mul_zero,mul_zero,sub_zero] at eq
  have hn : normDen n α u ≠ 0 := mul_ne_zero hu' (pow_ne_zero _ hs)
  by_contra hne
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) hn) hau) hbu eq.symm

theorem Homogeneous.analytic (h : Homogeneous n m d U H A B τ)
    (hs : sinh (angle d m) ≠ 0) (i : Word n) :
    AnalyticOnNhd ℂ (τ i (angle d m)) Set.univ := by
  have he (u : ℂ) := (h.expanded hs i u).eq_of_nhds
  rw [show τ i (angle d m) = _ from funext he]
  intro u _
  apply Finset.analyticAt_fun_sum
  intro j _
  unfold factor
  fun_prop

theorem Homogeneous.transfer_iff (h : Homogeneous n m d U H A B τ)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m)
    {i k : Word n} (ha : Residual m d (A i (angle d m)) R)
    (hb : Residual m d (A k (angle d m)) S) :
    τ i (angle d m) = τ k (angle d m) ↔ R = S := by
  have hs : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  have hi := (h.branch i).monic.self_of_nhds
  have hk := (h.branch k).monic.self_of_nhds
  have hp := (h.branch i).baxter.self_of_nhds
  have hq := (h.branch k).baxter.self_of_nhds
  constructor
  · intro he
    exact ha.unique hb (by omega) hd hi.monic hk.monic
      (same_shifts hn hs hi hk hp (he.symm ▸ hq))
  rintro rfl
  exact same_transfer hs hi.monic.ne_zero hk.monic.ne_zero (h.analytic hs i) (h.analytic hs k)
    hp hq (ha.shifts hb (by omega))

end XXZ.Step61.Site

end

/-! Recover the polynomial transfer coefficients from a neighbourhood
of the spectral point u=0. The derivative of sinh(u)/sinh(u+η) there
is nonzero. -/
noncomputable section
open Polynomial Matrix Complex Filter Finset
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step34 Step37 Step60.Direct Step60.Fusion Step60.Free Orbit
  Chart Fixed Fixed.Comparison

variable {n m d : ℕ} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    {α : ℂ}

def spectral (z u : ℂ) := sinh u / sinh (u+z)

theorem spectral_open (hs : sinh α ≠ 0) :
    Filter.map (spectral α) (𝓝 0) = 𝓝 0 := by
  have h : sinh (0+α) ≠ 0 := by simpa using hs
  have ha : AnalyticAt ℂ (spectral α) 0 := by
    unfold spectral
    fun_prop (disch := exact h)
  have he := (hasDerivAt_sinh 0).div ((hasDerivAt_id' (0:ℂ)).add_const α).csinh h
  have hn : deriv (spectral α) 0 ≠ 0 := by
    change deriv (sinh / fun x => sinh (x + α)) 0 ≠ 0
    rw [he.deriv]
    simp [hs]
  simpa only [spectral,sinh_zero,zero_div] using ha.hasStrictDerivAt.map_nhds_eq hn

def eigenPoly (U : Mat n) (x : ℝ) (i : Word n) : ℂ[X] :=
  ∑ j ∈ range (2*(2*n)+1), C (values U x i j : ℂ) * X^j

theorem eigenPoly_coeff (U : Mat n) (x : ℝ) (i : Word n) (k : ℕ) :
    (eigenPoly U x i).coeff k = (values U x i k : ℂ) := by
  rw [eigenPoly,finsetSum_coeff]
  by_cases hk : k ≤ 2*(2*n)
  · rw [sum_eq_single k]
    · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
    · intro j _ hj
      rw [coeff_C_mul_X_pow,ite_eq_right (Ne.symm hj)]
    exact fun h => (h (mem_range.mpr (Nat.lt_succ_iff.mpr hk))).elim
  have he : opCoeff n x k = 0 := by
    ext a b
    have hz := coeff_eq_zero_of_natDegree_lt ((transfer_degree a b).trans_lt (lt_of_not_ge hk))
    simp [opCoeff,transferCoeff,hz]
  rw [values,he,mul_zero,zero_mul,Matrix.zero_apply,ofReal_zero]
  refine sum_eq_zero fun j hj => ?_
  rw [coeff_C_mul_X_pow]
  split
  · have := mem_range.mp hj
    omega
  rfl

theorem scale_factor {u : ℂ} (hs : sinh α ≠ 0) (hp : sinh (u+α) ≠ 0)
    {j : ℕ} (h : j ≤ 2*(2*n)) :
    (sinh α / sinh (u+α))^(2*(2*n)) * factor n j α u = spectral α u ^ j := by
  symm
  rw [spectral,factor,div_pow,div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel h,pow_add]
  rw [Nat.add_sub_cancel]
  field_simp
  rw [pow_add]
  ring

theorem Homogeneous.evaluation (h : Homogeneous n m d U H A B τ)
    (hs : sinh (angle d m) ≠ 0) (i : Word n) {u : ℂ}
    (hp : sinh (u+angle d m) ≠ 0) :
    (eigenPoly U (center d m) i).eval (spectral (angle d m) u) =
      (sinh (angle d m)/sinh (u+angle d m))^(2*(2*n)) * τ i (angle d m) u := by
  have he : τ i (angle d m) u = ∑ j ∈ range (2*(2*n)+1),
      factor n j (angle d m) u * coeffValue U H i j (angle d m) :=
    (h.expanded hs i u).eq_of_nhds
  simp only [eigenPoly,he,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [←mul_assoc,scale_factor hs hp (Nat.le_of_lt_succ (mem_range.mp hj)),
    (h.frame.coefficient i j).1,mul_comm]

theorem Homogeneous.values_iff (h : Homogeneous n m d U H A B τ)
    (hs : sinh (angle d m) ≠ 0) (i k : Word n) :
    values U (center d m) i = values U (center d m) k ↔
      τ i (angle d m) = τ k (angle d m) := by
  constructor
  · intro he
    funext u
    exact (h.expanded hs i u).eq_of_nhds.trans ((Eq.trans
      (sum_congr rfl (fun j _ => by
        rw [(h.frame.coefficient i j).1,(h.frame.coefficient k j).1,he]))
      (h.expanded hs k u).eq_of_nhds.symm))
  intro he
  have hp : eigenPoly U (center d m) i = eigenPoly U (center d m) k := by
    apply eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0:ℂ)
    rw [←spectral_open hs,Filter.mem_map]
    have hn : ∀ᶠ u in 𝓝 (0:ℂ), sinh (u+angle d m) ≠ 0 :=
      (show ContinuousAt (fun u => sinh (u+angle d m)) (0:ℂ) by fun_prop).eventually_ne
        (by simpa using hs)
    apply Filter.mem_of_superset hn
    intro u hu
    exact (h.evaluation hs i hu).trans (by rw [he,←h.evaluation hs k hu])
  funext j
  exact ofReal_injective (by rw [←eigenPoly_coeff,←eigenPoly_coeff,hp])

end XXZ.Step61.Site

end

/-! Step 61 resolve §5. Rank of the direct specialization over ℝ and
ℂ by finite interpolation on the residual polynomials in the actual
homogeneous spectrum. No generic-site count enters this rank formula. -/
noncomputable section
open Polynomial Matrix Complex Filter Finset
open scoped Topology Classical
namespace XXZ.Step61.Site
open Step33 Step34 Step37 Step60.Direct Step60.Fusion Step60.Free Orbit
  Chart Fixed Fixed.Comparison

variable {n m d : ℕ} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    {R : Word n → ℂ[X]}

theorem PhysicalFrame.op {x : ℝ} (h : PhysicalFrame x U H) (j : ℕ) :
    opCoeff n x j * U = U * diagonal (fun i => values U x i j) := by
  obtain ⟨b,c,_,hb,-⟩ := h.slopes
  simp only [values,Matrix.mul_assoc Uᵀ (opCoeff n x j),hb,← Matrix.mul_assoc Uᵀ U,h.ortho,
    one_mul,diagonal_apply_eq]

theorem Homogeneous.residuals (h : Homogeneous n m d U H A B τ)
    (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ R : Word n → ℂ[X], ∀ i, Residual m d (A i (angle d m)) (R i) := by
  choose R hr using fun i => (h.solution i).residual hm hd
  exact ⟨R,fun i => (hr i).1⟩

theorem Homogeneous.characters (h : Homogeneous n m d U H A B τ)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (hr : ∀ i, Residual m d (A i (angle d m)) (R i)) (i k : Word n) :
    values U (center d m) i = values U (center d m) k ↔ R i = R k := by
  have hs : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  exact (h.values_iff hs i k).trans (h.transfer_iff hn hm hd (hr i) (hr k))

theorem Homogeneous.rank {K : Type} [Field K] (φ : ℝ →+* K)
    (h : Homogeneous n m d U H A B τ)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (hr : ∀ i, Residual m d (A i (angle d m)) (R i)) :
    Module.finrank K (Algebra.adjoin K (Set.range fun j =>
      (opCoeff n (center d m) j).map φ)) = Fintype.card (Set.range R) := by
  let p : Word n → Set.range R := Set.rangeFactorization R
  have hp : Function.Surjective p := Set.rangeFactorization_surjective
  choose q hq using hp
  let f : ℕ → Set.range R → K := fun j a => φ (values U (center d m) (q a) j)
  have hu : Uᵀ.map φ * U.map φ = 1 := by
    rw [← Matrix.map_mul,h.frame.ortho,Matrix.map_one φ (map_zero φ) (map_one φ)]
  apply diagonal_rank _ _ hu _ p Set.rangeFactorization_surjective f
  · intro j
    rw [←Matrix.map_mul,h.frame.op,Matrix.map_mul]
    congr 1
    ext i k
    have he := (h.characters hn hm hd hr (q (p i)) i).mpr (congrArg Subtype.val (hq (p i)))
    simp [Matrix.map_apply,diagonal_apply,f,he,apply_ite φ]
  intro a b hab
  by_contra! he
  have hv : values U (center d m) (q a) = values U (center d m) (q b) :=
    funext fun j => φ.injective (he j)
  have hh : p (q a) = p (q b) := Subtype.ext ((h.characters hn hm hd hr _ _).mp hv)
  exact hab (by rwa [hq,hq] at hh)

theorem Homogeneous.direct (h : Homogeneous n m d U H A B τ)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (hr : ∀ i, Residual m d (A i (angle d m)) (R i)) :
    Module.finrank ℝ (directAt n (center d m)) = Fintype.card (Set.range R) ∧
    Module.finrank ℂ (fcAlgebra n (2*cosh (angle d m))) = Fintype.card (Set.range R) := by
  refine ⟨h.rank (RingHom.id ℝ) hn hm hd hr,?_⟩
  have hc := h.rank Complex.ofRealHom hn hm hd hr
  have he (j : ℕ) : (opCoeff n (center d m) j).map Complex.ofRealHom =
      RealPoint.value (transferCoeff n j) (2*cosh (angle d m)) := by
    rw [←center_eq,RealPoint.value_real];rfl
  rw [funext he] at hc
  exact hc

theorem direct_all (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ (U : Mat n) (H : ℂ → Sq n ℂ) (A B : Word n → ℂ → ℂ[X])
      (τ : Word n → ℂ → ℂ → ℂ) (R : Word n → ℂ[X]),
      Homogeneous n m d U H A B τ ∧ (∀ i, Residual m d (A i (angle d m)) (R i)) ∧
      (∀ i k, τ i (angle d m) = τ k (angle d m) ↔ R i = R k) ∧
      Module.finrank ℝ (directAt n (center d m)) = Fintype.card (Set.range R) ∧
      Module.finrank ℂ (fcAlgebra n (2*cosh (angle d m))) = Fintype.card (Set.range R) := by
  obtain ⟨U,H,A,B,τ,h⟩ := homogeneous_all n hm hd
  obtain ⟨R,hr⟩ := h.residuals hm hd
  exact ⟨U,H,A,B,τ,R,h,hr,fun i k => h.transfer_iff hn hm hd (hr i) (hr k),
    h.direct hn hm hd hr⟩

end XXZ.Step61.Site

end


