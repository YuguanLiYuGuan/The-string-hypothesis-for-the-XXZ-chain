import XXZ.PhaseFourIntLeading

/-! Normalize the comparison by tracking the first coefficient in the
rational representatives used in PhaseFourRayRoots. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Integral
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}

open Ray
variable {f g : ℂ → ℂ} {u v : ℂ}

theorem first.continue (hf : first f u) (hm : Meromorphic f)
    (hz : ∀ z, meromorphicOrderAt f z ≠ ⊤) :
    ∃ a b : ℂ[X], a ≠ 0 ∧ b ≠ 0 ∧ a.trailingCoeff = u ∧ b.trailingCoeff = 1 ∧
      (∀ z, meromorphicOrderAt f z +
        ((b.rootMultiplicity (exp (-z)) : ℤ) : WithTop ℤ) =
        ((a.rootMultiplicity (exp (-z)) : ℤ) : WithTop ℤ)) ∧
      ∀ z, ∀ᶠ w in 𝓝[≠] z, f w*b.eval (exp (-w)) = a.eval (exp (-w)) := by
  obtain ⟨a,b,lc,one,h⟩ := hf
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
  exact ⟨a,b,ha,hb,lc,one,fun z => (ho z).trans (exp_order a ha z),hh⟩

theorem first.proportional (hf : first f u) (hg : first g v) (mf : Meromorphic f) (mg : Meromorphic g)
    (eq : ∀ z, meromorphicOrderAt f z = meromorphicOrderAt g z)
    (hn : ∀ z, meromorphicOrderAt g z ≠ ⊤) :
    ∃ c : ℂ, c ≠ 0 ∧ u = c*v ∧ ∃ k l : ℕ, ∀ z, ∀ᶠ w in 𝓝[≠] z,
      f w * exp (-w)^k = c * (g w * exp (-w)^l) := by
  obtain ⟨a,b,ha,hb,hu,hb₀,hf₁,hf₂⟩ := hf.continue mf (fun z => by rw [eq];exact hn z)
  obtain ⟨p,r,hp,hr,hv,hr₀,hg₁,hg₂⟩ := hg.continue mg hn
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
  have he := congrArg trailingCoeff hh
  have ht : (C c).trailingCoeff = c := by rw [trailingCoeff_eq_coeff_zero (by simpa using hc)];simp
  simp only [trailingCoeff_mul,hu,hv,ht,hb₀,hr₀,trailingCoeff_X_pow,mul_one] at he
  refine ⟨c,hc,he,k,l,fun z => ?_⟩
  filter_upwards [hf₂ z,hg₂ z,exp_nz b hb z,exp_nz r hr z] with w he hd hb' hr'
  have hm := congrArg (fun u : ℂ[X] => u.eval (exp (-w))) hh
  simp only [eval_mul,eval_pow,eval_X,eval_C,←he,←hd] at hm
  apply mul_right_cancel₀ (mul_ne_zero hb' hr')
  linear_combination hm

theorem first.unit_norm (hf : first f u) (hg : first g v) (mf : Meromorphic f) (mg : Meromorphic g)
    (eq : ∀ z, meromorphicOrderAt f z = meromorphicOrderAt g z)
    (hn : ∀ z, meromorphicOrderAt g z ≠ ⊤) :
    ∃ b : ℝ, 0 < b ∧ ‖u‖ = b*‖v‖ ∧ ∀ z : ℂ, z.re = 0 → ContinuousAt g z →
      ∀ a : ℂ, Tendsto f (𝓝[≠] z) (𝓝 a) → ‖a‖ = b*‖g z‖ := by
  obtain ⟨c,hc,hu,k,l,h⟩ := hf.proportional hg mf mg eq hn
  refine ⟨‖c‖,norm_pos_iff.mpr hc,by rw [hu,norm_mul],fun z hz hg' a ha => ?_⟩
  have ht := (show ContinuousAt (fun t : ℂ => exp (-t)) z by fun_prop).continuousWithinAt
    (s:={z}ᶜ)
  have ha' := ha.mul (ht.tendsto.pow k)
  have hb' := (hg'.continuousWithinAt (s:={z}ᶜ)).tendsto
  have he := tendsto_nhds_unique_of_eventuallyEq ha'
    ((hb'.mul (ht.tendsto.pow l)).const_mul c) (h z)
  simpa only [norm_mul,norm_pow,norm_exp,neg_re,hz,neg_zero,Real.exp_zero,one_pow,mul_one] using
    congrArg norm he

end XXZ.Step65.Integral
end
