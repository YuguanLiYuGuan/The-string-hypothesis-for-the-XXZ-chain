import XXZ.PhaseFourRay

/-! Comparing two rational functions via orders after the exponential
substitution. Equal orders at all finite η leave only a monomial in q.
On the unit circle the absolute value of this monomial is constant. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Ray
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}
open Det
variable {f g : ℂ → ℂ}

theorem exp_order (a : ℂ[X]) (ha : a ≠ 0) (z : ℂ) :
    meromorphicOrderAt (fun w => a.eval (exp (-w))) z =
      ((a.rootMultiplicity (exp (-z)) : ℤ) : WithTop ℤ) := by
  have hd : deriv (fun w : ℂ => exp (-w)) z ≠ 0 := by
    have hh : HasDerivAt (fun w : ℂ => exp (-w)) (exp (-z)*(-1)) z :=
      (hasDerivAt_id' z).neg.cexp
    rw [hh.deriv]
    exact mul_ne_zero (exp_ne_zero _) (by norm_num)
  have h : AnalyticAt ℂ (fun w : ℂ => exp (-w)) z := by fun_prop
  change meromorphicOrderAt ((fun w => a.eval w) ∘ fun w : ℂ => exp (-w)) z = _
  rw [meromorphicOrderAt_comp_of_deriv_ne_zero h hd]
  obtain ⟨b,hb,he⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd a ha (exp (-z))
  apply (meromorphicOrderAt_eq_int_iff (eval_analytic a _).meromorphicAt).mpr
  refine ⟨fun x => b.eval x,eval_analytic _ _,fun e => he (dvd_iff_isRoot.mpr e),
    .of_forall fun x => ?_⟩
  conv_lhs => rw [hb]
  simp [smul_eq_mul]

theorem exp_analytic (a : ℂ[X]) (z : ℂ) :
    AnalyticAt ℂ (fun w => a.eval (exp (-w))) z :=
  (eval_analytic a _).comp (f:=fun w : ℂ => exp (-w)) (by fun_prop)

/-- Clear the denominator before evaluating at possible poles. -/
theorem continuation (hf : frac f) (hm : Meromorphic f)
    (hz : ∀ z, meromorphicOrderAt f z ≠ ⊤) :
    ∃ a b : ℂ[X], a ≠ 0 ∧ b ≠ 0 ∧
      (∀ z, meromorphicOrderAt f z +
        ((b.rootMultiplicity (exp (-z)) : ℤ) : WithTop ℤ) =
        ((a.rootMultiplicity (exp (-z)) : ℤ) : WithTop ℤ)) ∧
      ∀ z, ∀ᶠ w in 𝓝[≠] z, f w*b.eval (exp (-w)) = a.eval (exp (-w)) := by
  obtain ⟨a,b,h⟩ := hf
  have hb : b ≠ 0 := fun he => (h 1 one_pos).1 (by rw [he,eval_zero])
  have hr : Meromorphic (fun w => f w*b.eval (exp (-w))-a.eval (exp (-w))) := by
    exact fun z => ((hm z).mul (exp_analytic b z).meromorphicAt).sub (exp_analytic a z).meromorphicAt
  have hh (z : ℂ) : f * (fun w => b.eval (exp (-w))) =ᶠ[𝓝[≠] z]
      (fun w => a.eval (exp (-w))) :=
    (Step61.Site.ray hr (fun t ht => sub_eq_zero.mpr ((eq_div_iff (h t ht).1).mp (h t ht).2)) z).mono
      fun _ hw => sub_eq_zero.mp hw
  have ho (z : ℂ) : meromorphicOrderAt f z + ((b.rootMultiplicity (exp (-z)) : ℤ) : WithTop ℤ) =
      meromorphicOrderAt (fun w => a.eval (exp (-w))) z := by
    rw [←meromorphicOrderAt_congr (hh z),meromorphicOrderAt_mul (hm z)
      (exp_analytic b z).meromorphicAt,exp_order b hb]
  have ha : a ≠ 0 := by
    intro h0
    have ho' := ho 0
    rw [h0] at ho'
    simp only [eval_zero,meromorphicOrderAt_const,if_true] at ho'
    exact (WithTop.add_ne_top.mpr ⟨hz _, WithTop.coe_ne_top⟩) ho'
  exact ⟨a,b,ha,hb,fun z => (ho z).trans (exp_order a ha z),hh⟩

theorem compare {a b : ℂ[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : ∀ x : ℂ, x ≠ 0 → a.rootMultiplicity x = b.rootMultiplicity x) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ k l : ℕ, a * X^k = C c * (b * X^l) := by
  classical
  let p := a * X^(b.rootMultiplicity 0)
  let q := b * X^(a.rootMultiplicity 0)
  have hp : p ≠ 0 := mul_ne_zero ha (pow_ne_zero _ X_ne_zero)
  have hq : q ≠ 0 := mul_ne_zero hb (pow_ne_zero _ X_ne_zero)
  have hh : p.roots = q.roots := by
    apply Multiset.ext.mpr
    intro x
    rw [count_roots,count_roots]
    unfold p q
    rw [rootMultiplicity_mul hp,rootMultiplicity_mul hq]
    by_cases hx : x = 0
    · subst x
      have ht (k : ℕ) : (X^k : ℂ[X]).rootMultiplicity 0 = k := by
        simpa using rootMultiplicity_X_sub_C_pow (0 : ℂ) k
      rw [ht,ht,add_comm]
    rw [hm x hx, rootMultiplicity_eq_zero
      (show ¬(X^b.rootMultiplicity 0 : ℂ[X]).IsRoot x by simp [IsRoot,hx]),
      rootMultiplicity_eq_zero (show ¬(X^a.rootMultiplicity 0 : ℂ[X]).IsRoot x by simp [IsRoot,hx])]
  have h1 := leadingCoeff_ne_zero.mpr hp
  have h2 := leadingCoeff_ne_zero.mpr hq
  refine ⟨_,div_ne_zero h1 h2,b.rootMultiplicity 0,a.rootMultiplicity 0,?_⟩
  change p = _ * q
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots,hh]
  conv_rhs => rhs;rw [(IsAlgClosed.splits q).eq_prod_roots]
  rw [←mul_assoc,←map_mul,div_mul_cancel₀ _ h2]

end XXZ.Step65.Ray
end

/-! Proportionality on the unit circle, including at points
where a rational presentation may have a removable singularity. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Ray
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}
open Det
variable {f g : ℂ → ℂ}

theorem exp_nz (p : ℂ[X]) (hp : p ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, p.eval (exp (-w)) ≠ 0 := by
  refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (exp_analytic p z).meromorphicAt).mp ?_
  rw [exp_order p hp]
  exact WithTop.coe_ne_top

theorem proportional (hf : frac f) (hg : frac g) (mf : Meromorphic f) (mg : Meromorphic g)
    (eq : ∀ z, meromorphicOrderAt f z = meromorphicOrderAt g z)
    (hn : ∀ z, meromorphicOrderAt g z ≠ ⊤) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ k l : ℕ, ∀ z, ∀ᶠ w in 𝓝[≠] z,
      f w * exp (-w)^k = c * (g w * exp (-w)^l) := by
  obtain ⟨a,b,ha,hb,hf₁,hf₂⟩ := continuation hf mf (fun z => by rw [eq];exact hn z)
  obtain ⟨p,r,hp,hr,hg₁,hg₂⟩ := continuation hg mg hn
  have h (x : ℂ) (hx : x ≠ 0) :
      (a*r).rootMultiplicity x = (p*b).rootMultiplicity x := by
    rw [rootMultiplicity_mul (mul_ne_zero ha hr),rootMultiplicity_mul (mul_ne_zero hp hb)]
    have e : exp (-(-log x)) = x := by rw [neg_neg,exp_log hx]
    have h1 := hf₁ (-log x)
    have h2 := hg₁ (-log x)
    rw [e,eq] at h1
    rw [e] at h2
    apply Int.ofNat_inj.mp
    apply WithTop.coe_injective (α:=ℤ)
    simp only [Nat.cast_add, WithTop.coe_add]
    rw [←h1,←h2,add_assoc,add_assoc,add_comm
      (((b.rootMultiplicity x : ℕ):ℤ):WithTop ℤ)]
  obtain ⟨c,hc,k,l,hh⟩ := compare (mul_ne_zero ha hr) (mul_ne_zero hp hb) h
  refine ⟨c,hc,k,l,fun z => ?_⟩
  filter_upwards [hf₂ z,hg₂ z,exp_nz b hb z,exp_nz r hr z] with w he hd hb' hr'
  have hm := congrArg (fun u : ℂ[X] => u.eval (exp (-w))) hh
  simp only [eval_mul,eval_pow,eval_X,eval_C,←he,←hd] at hm
  apply mul_right_cancel₀ (mul_ne_zero hb' hr')
  linear_combination hm

theorem unit_norm (hf : frac f) (hg : frac g) (mf : Meromorphic f) (mg : Meromorphic g)
    (eq : ∀ z, meromorphicOrderAt f z = meromorphicOrderAt g z)
    (hn : ∀ z, meromorphicOrderAt g z ≠ ⊤) :
    ∃ b : ℝ, 0 < b ∧ ∀ z : ℂ, z.re = 0 → ContinuousAt g z →
      ∀ a : ℂ, Tendsto f (𝓝[≠] z) (𝓝 a) → ‖a‖ = b*‖g z‖ := by
  obtain ⟨c,hc,k,l,h⟩ := proportional hf hg mf mg eq hn
  refine ⟨‖c‖,norm_pos_iff.mpr hc,fun z hz hg' a ha => ?_⟩
  have ht := (show ContinuousAt (fun t : ℂ => exp (-t)) z by fun_prop).continuousWithinAt
    (s:={z}ᶜ)
  have ha' := ha.mul (ht.tendsto.pow k)
  have hb' := (hg'.continuousWithinAt (s:={z}ᶜ)).tendsto
  have he := tendsto_nhds_unique_of_eventuallyEq ha'
    ((hb'.mul (ht.tendsto.pow l)).const_mul c) (h z)
  simpa only [norm_mul,norm_pow,norm_exp,neg_re,hz,neg_zero,Real.exp_zero,one_pow,mul_one] using
    congrArg norm he

end XXZ.Step65.Ray
end
