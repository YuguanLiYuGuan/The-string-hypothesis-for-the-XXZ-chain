import AnnalsGibbs.GenericChain

/-! The two Bethe equations in Lemma 2.1. For the periodic chain
a=1 and d is the twist. For open ends take a(u)=B(u) and d(u)=B(-u).
The site i is omitted only from the first product. Reflection includes
the factor with +θᵢ even at that site. -/
noncomputable section
open Complex
namespace XXZ.AnnalsGibbs.Q.Generic.Chain
variable {L M : ℕ} {X J : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (P : Chain X L)

def v (s : Sector L M) (i : s.val) (p : Params X s) := P.θ p.1 i.val + p.2 i

def products (s : Sector L M) (i : s.val) (r : ℂ) (p : Params X s) :=
  let w := P.v s i p + r * P.η p.1 / 2
  let u := P.v s i p - r * P.η p.1
  (∏ j ∈ Finset.univ.erase i.val, sinh (w - P.θ p.1 j)) *
  (∏ j ∈ Finset.univ.erase i, sinh (u - P.v s j p)) *
    (if P.reflected then
      (∏ j, sinh (w + P.θ p.1 j)) * (∏ j ∈ Finset.univ.erase i, sinh (u + P.v s j p))
    else 1)

def coeff (s : Sector L M) (b : X × ℂ → ℂ) (r : ℂ) (i : s.val) (p : Params X s) :=
  b (p.1,P.v s i p - r * P.η p.1 / 2) * P.products s i r p

def equations (a d : X × ℂ → ℂ) (s : Sector L M) : System X s.val :=
  ⟨P.η,P.coeff s a 1,P.coeff s d (-1)⟩

variable {P} {x : X}

theorem products_ne (h : P.Conditions x) (s : Sector L M) (i : s.val) :
    P.products s i 0 (x,0) ≠ 0 := by
  simp only [products,v,Pi.zero_apply,zero_mul,zero_div,add_zero,sub_zero]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact Finset.prod_ne_zero_iff.mpr fun j hj => h.diff i.val j (Finset.mem_erase.mp hj).1
  · exact Finset.prod_ne_zero_iff.mpr fun j hj => h.diff i.val j.val
      (fun he => (Finset.mem_erase.mp hj).1 (Subtype.ext he))
  split
  · rename_i hr
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => h.sum hr i.val j)
      (Finset.prod_ne_zero_iff.mpr fun j _ => h.sum hr i.val j.val)
  · exact one_ne_zero

theorem coeff_zero (h : P.Conditions x) (s : Sector L M) (b : X × ℂ → ℂ) (r : ℂ) (i : s.val) :
    P.coeff s b r i (x,0) = b (x,P.θ x i.val) * P.products s i 0 (x,0) := by
  simp [coeff,products,v,h.zero]

theorem coeff_analytic (h : P.Conditions x) (s : Sector L M)
    {b : X × ℂ → ℂ} (r : ℂ) (i : s.val) (hb : AnalyticAt ℂ b (x,P.θ x i.val)) :
    AnalyticAt ℂ (P.coeff s b r i) (x,0) := by
  have ht (j) : AnalyticAt ℂ (fun p : Params X s => P.θ p.1 j) (x,0) :=
    (h.shifts j).comp (f := fun p : Params X s => p.1) (x := (x,0)) analyticAt_fst
  have hv (j : s.val) : AnalyticAt ℂ (P.v s j) (x,0) := (ht j.val).add
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : s.val => ℂ) j).analyticAt _).comp
      analyticAt_snd)
  have he : AnalyticAt ℂ (fun p : Params X s => r * P.η p.1) (x,0) :=
    analyticAt_const.mul (h.analytic.comp analyticAt_fst)
  have hf : AnalyticAt ℂ (fun p : Params X s => r * P.η p.1 / 2) (x,0) :=
    he.div analyticAt_const two_ne_zero
  have hw := (hv i).add hf
  have hu := (hv i).sub he
  unfold coeff products
  apply AnalyticAt.mul
  · exact hb.comp_of_eq (analyticAt_fst.prod ((hv i).sub hf)) (by simp [v,h.zero])
  apply AnalyticAt.mul
  · apply AnalyticAt.mul
    · exact Finset.analyticAt_fun_prod _ fun j _ => analyticAt_sinh.comp (hw.sub (ht j))
    · exact Finset.analyticAt_fun_prod _ fun j _ => analyticAt_sinh.comp (hu.sub (hv j))
  by_cases hr : P.reflected = true
  · simp only [hr,ite_true]
    apply AnalyticAt.mul
    · exact Finset.analyticAt_fun_prod _ fun j _ => analyticAt_sinh.comp (hw.add (ht j))
    · exact Finset.analyticAt_fun_prod _ fun j _ => analyticAt_sinh.comp (hu.add (hv j))
  · simp only [hr]
    exact analyticAt_const

structure Boundary (P : Chain X L) (x : X) (a d : X × ℂ → ℂ) : Prop where
  left : ∀ i, AnalyticAt ℂ a (x,P.θ x i)
  right : ∀ i, AnalyticAt ℂ d (x,P.θ x i)
  first : ∀ i, a (x,P.θ x i) ≠ 0
  second : ∀ i, d (x,P.θ x i) ≠ 0
  distinct : ∀ i, a (x,P.θ x i) ≠ d (x,P.θ x i)

variable {a d : X × ℂ → ℂ}

theorem regular (h : P.Conditions x) (k : Boundary P x a d) (s : Sector L M) :
    Regular (P.equations a d s) x := by
  refine ⟨h.zero,h.analytic,fun i => coeff_analytic h s 1 i (k.left _),
    fun i => coeff_analytic h s (-1) i (k.right _),?_,?_,?_⟩
  · intro i
    simp only [equations,coeff_zero h]
    exact mul_ne_zero (k.first _) (products_ne h s i)
  · intro i
    simp only [equations,coeff_zero h]
    exact mul_ne_zero (k.second _) (products_ne h s i)
  · intro i
    simp only [equations,coeff_zero h]
    exact fun he => k.distinct _ (mul_right_cancel₀ (products_ne h s i) he)

def betheData [Fintype J] {E : X → Equation J}
    {H : X → ℂ → Matrix (Sector L M) (Sector L M) ℂ}
    (h : P.Conditions x) (k : Boundary P x a d)
    (act : ∀ s, OnShell E H s (P.equations a d s) (P.B s) x) : Data E H x :=
  h.data (P.equations a d) (fun _ => rfl) (regular h k) act

#print axioms products_ne
#print axioms coeff_zero
#print axioms coeff_analytic
#print axioms regular
end XXZ.AnnalsGibbs.Q.Generic.Chain
